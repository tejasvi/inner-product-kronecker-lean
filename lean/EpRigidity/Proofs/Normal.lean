import EpRigidity.Statements.PaperI

/-!
# I.7: layered normal form of depth-`d` circuits

Construction (on the node set `ν` itself; every layer of the layered model is a copy of `ν`):
the level `L v` of a node is `d` for outputs and the length of the longest (nonzero-weight)
path ending at `v` otherwise.  Layer `j` carries the wires `u → v` with `L v = j` and an
identity relay `u → u` whenever `L u < j < L v'` for some out-neighbour `v'` of `u`.
Each layer has at most `nnz w` wires (injection into the wires), so the total is `≤ d · s`.
-/

open Matrix

namespace EpRigidity

namespace NormalForm

variable {R : Type*} [CommRing R]

/-! ### Products of layer lists -/

lemma chainProd_append_single {ν : Type*} [Fintype ν] [DecidableEq ν]
    (l : List (Matrix ν ν R)) (W : Matrix ν ν R) :
    chainProd (l ++ [W]) = W * chainProd l := by
  induction l with
  | nil => simp [chainProd]
  | cons a l ih => simp [chainProd, ih, Matrix.mul_assoc]

/-- `prodUpTo W j = W j * ⋯ * W 1`. -/
def prodUpTo {ν : Type*} [Fintype ν] [DecidableEq ν] (W : ℕ → Matrix ν ν R) :
    ℕ → Matrix ν ν R
  | 0 => 1
  | j + 1 => W (j + 1) * prodUpTo W j

lemma chainProd_range {ν : Type*} [Fintype ν] [DecidableEq ν] (W : ℕ → Matrix ν ν R)
    (d : ℕ) : chainProd ((List.range d).map (fun j => W (j + 1))) = prodUpTo W d := by
  induction d with
  | zero => simp [chainProd, prodUpTo]
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, chainProd_append_single, ih]
    rfl

/-! ### Transfer of layered circuits to `Fin m'` -/

lemma chainProd_reindex {ν ν' : Type*} [Fintype ν] [DecidableEq ν] [Fintype ν']
    [DecidableEq ν'] (e : ν ≃ ν') :
    ∀ l : List (Matrix ν ν R),
      chainProd (l.map (Matrix.reindex e e)) = Matrix.reindex e e (chainProd l)
  | [] => by
    simp only [List.map_nil, chainProd, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  | W :: l => by
    simp only [List.map_cons, chainProd, chainProd_reindex e l, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv]

lemma nnz_reindex {ν ν' : Type*} [Fintype ν] [Fintype ν'] (e : ν ≃ ν') (M : Matrix ν ν R) :
    nnz (Matrix.reindex e e M) = nnz M := by
  classical
  unfold nnz
  refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simpa [Matrix.reindex_apply] using hp
  · intro p _ q _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  · intro q hq
    refine ⟨(e q.1, e q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    simpa [Matrix.reindex_apply] using hq

lemma layered_transfer {α β ν : Type*} [Fintype ν] [DecidableEq ν] (C : Layered R α β ν) :
    ∃ (m' : ℕ) (C' : Layered R α β (Fin m')),
      (Function.Injective C.inp → Function.Injective C'.inp) ∧
      (Function.Injective C.out → Function.Injective C'.out) ∧
      C'.depth = C.depth ∧ C'.matrix = C.matrix ∧ C'.wires = C.wires := by
  let e := Fintype.equivFin ν
  refine ⟨Fintype.card ν, ⟨C.layers.map (Matrix.reindex e e), e ∘ C.inp, e ∘ C.out⟩,
    fun h => e.injective.comp h, fun h => e.injective.comp h, ?_, ?_, ?_⟩
  · simp [Layered.depth]
  · ext x y
    simp only [Layered.matrix, Matrix.of_apply, chainProd_reindex, Matrix.reindex_apply,
      Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
  · simp only [Layered.wires, List.map_map]
    congr 1
    apply List.map_congr_left
    intro W _
    exact nnz_reindex e W

/-! ### Levels -/

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- A path with `k` nonzero-weight wires ending at `v`. -/
def PathTo (w : Matrix ν ν R) : ℕ → ν → Prop
  | 0, _ => True
  | k + 1, v => ∃ u, w v u ≠ 0 ∧ PathTo w k u

lemma pathTo_fun (w : Matrix ν ν R) : ∀ (k : ℕ) (v : ν), PathTo w k v →
    ∃ p : Fin (k + 1) → ν, p (Fin.last k) = v ∧ ∀ i : Fin k, w (p i.succ) (p i.castSucc) ≠ 0
  | 0, v, _ => ⟨fun _ => v, rfl, fun i => i.elim0⟩
  | k + 1, v, ⟨u, hvu, hu⟩ => by
    obtain ⟨p, hp, hpw⟩ := pathTo_fun w k u hu
    refine ⟨(Fin.snoc p v : Fin (k + 2) → ν), by simp, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hp]
      exact hvu
    | cast j =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hpw j

open Classical in
/-- Length of the longest path (at most `d` wires) ending at `v`. -/
noncomputable def height (w : Matrix ν ν R) (d : ℕ) (v : ν) : ℕ :=
  Nat.findGreatest (fun k => PathTo w k v) d

open Classical in
/-- The level of a node: `d` for outputs, the height otherwise. -/
noncomputable def lev {α β : Type*} (C : DagCircuit R α β ν) (d : ℕ) (v : ν) : ℕ :=
  if ∃ x, C.out x = v then d else height C.w d v

section lev

variable {α β : Type*} (C : DagCircuit R α β ν) {d : ℕ}

lemma pathTo_height (v : ν) : PathTo C.w (height C.w d v) v := by
  classical
  unfold height
  exact Nat.findGreatest_spec (P := fun k => PathTo C.w k v) (Nat.zero_le d) trivial

lemma height_le (v : ν) : height C.w d v ≤ d := by
  classical
  unfold height
  exact Nat.findGreatest_le d

lemma lev_le (v : ν) : lev C d v ≤ d := by
  unfold lev
  split_ifs
  · exact le_rfl
  · exact height_le C v

lemma lev_out (x : α) : lev C d (C.out x) = d := by
  unfold lev
  rw [if_pos ⟨x, rfl⟩]

lemma lev_lt (hC : C.DepthLE d) (hO : C.OutputsOK) {v u : ν} (h : C.w v u ≠ 0) :
    lev C d u < lev C d v := by
  classical
  have hu : ¬ ∃ x, C.out x = u := by
    rintro ⟨x, rfl⟩
    exact h (hO.1 x v)
  have hpath : PathTo C.w (height C.w d u + 1) v := ⟨u, h, pathTo_height C u⟩
  have hlt : height C.w d u < d := by
    rcases (height_le C (d := d) u).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at hpath
      obtain ⟨p, -, hp⟩ := pathTo_fun C.w (d + 1) v hpath
      exact hC p hp
  have hlu : lev C d u = height C.w d u := by
    unfold lev
    rw [if_neg hu]
  rw [hlu]
  unfold lev
  split_ifs with hv
  · exact hlt
  · unfold height
    exact Nat.le_findGreatest (P := fun k => PathTo C.w k v) hlt hpath

lemma lev_inp (hI : C.InputsOK) (hO : C.OutputsOK) (y : β) : lev C d (C.inp y) = 0 := by
  have hu : ¬ ∃ x, C.out x = C.inp y := by
    rintro ⟨x, hx⟩
    exact hO.2 x y hx
  unfold lev
  rw [if_neg hu]
  have hp := pathTo_height C (d := d) (C.inp y)
  rcases Nat.eq_zero_or_pos (height C.w d (C.inp y)) with h | h
  · exact h
  · exfalso
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hk] at hp
    obtain ⟨u, hu, -⟩ := hp
    exact hu (hI.2 y u)

end lev

/-! ### Nilpotency along a level function -/

lemma pow_ne_zero_lev (w : Matrix ν ν R) (L : ν → ℕ) (hL : ∀ v u, w v u ≠ 0 → L u < L v) :
    ∀ (a : ℕ) (v t : ν), (w ^ a) v t ≠ 0 → L t + a ≤ L v
  | 0, v, t, h => by
    simp only [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hvt
    · subst hvt; simp
    · exact absurd rfl h
  | a + 1, v, t, h => by
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : w v u ≠ 0 := left_ne_zero_of_mul hu
    have h2 : (w ^ a) u t ≠ 0 := right_ne_zero_of_mul hu
    have := pow_ne_zero_lev w L hL a u t h2
    have := hL v u h1
    omega

/-! ### The layer matrices -/

open Classical in
/-- Layer `j`: wires into level-`j` nodes, plus identity relays. -/
noncomputable def layerMat (w : Matrix ν ν R) (L : ν → ℕ) (j : ℕ) : Matrix ν ν R :=
  fun v u => (if L v = j then w v u else 0) +
    (if v = u ∧ L u < j ∧ ∃ v', w v' u ≠ 0 ∧ j < L v' then 1 else 0)

lemma layerMat_ne_zero {w : Matrix ν ν R} {L : ν → ℕ} {j : ℕ} {v u : ν}
    (h : layerMat w L j v u ≠ 0) :
    (L v = j ∧ w v u ≠ 0) ∨ (L v ≠ j ∧ v = u ∧ L u < j ∧ ∃ v', w v' u ≠ 0 ∧ j < L v') := by
  simp only [layerMat] at h
  by_cases h1 : L v = j
  · left
    refine ⟨h1, fun hw => h ?_⟩
    rw [if_pos h1, hw, zero_add, if_neg]
    rintro ⟨rfl, h2, -⟩
    omega
  · right
    rw [if_neg h1, zero_add] at h
    by_cases h2 : v = u ∧ L u < j ∧ ∃ v', w v' u ≠ 0 ∧ j < L v'
    · exact ⟨h1, h2⟩
    · exact absurd (if_neg h2) h

lemma layerMat_row_wire {w : Matrix ν ν R} {L : ν → ℕ} {j : ℕ} {v : ν} (hv : L v = j)
    (u : ν) : layerMat w L j v u = w v u := by
  simp only [layerMat]
  rw [if_pos hv, if_neg, add_zero]
  rintro ⟨rfl, h2, -⟩
  omega

lemma layerMat_row_relay {w : Matrix ν ν R} {L : ν → ℕ} {j : ℕ} {v : ν} (hv : L v ≠ j)
    (hlt : L v < j) (hex : ∃ v', w v' v ≠ 0 ∧ j < L v') (u : ν) :
    layerMat w L j v u = if v = u then 1 else 0 := by
  simp only [layerMat]
  rw [if_neg hv, zero_add]
  by_cases hvu : v = u
  · subst hvu
    rw [if_pos ⟨rfl, hlt, hex⟩, if_pos rfl]
  · rw [if_neg (fun h => hvu h.1), if_neg hvu]

lemma nnz_layerMat_le (w : Matrix ν ν R) (L : ν → ℕ) (j : ℕ) :
    nnz (layerMat w L j) ≤ nnz w := by
  classical
  unfold nnz
  let σ : ν → ν := fun u => if h : ∃ v', w v' u ≠ 0 ∧ j < L v' then h.choose else u
  have hσ : ∀ u, (∃ v', w v' u ≠ 0 ∧ j < L v') → w (σ u) u ≠ 0 ∧ j < L (σ u) := by
    intro u hu
    simp only [σ, dif_pos hu]
    exact hu.choose_spec
  let g : ν × ν → ν × ν := fun p => if L p.1 = j then p else (σ p.2, p.2)
  apply Finset.card_le_card_of_injOn g
  · intro p hp
    have hp' : layerMat w L j p.1 p.2 ≠ 0 := by simpa using hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rcases layerMat_ne_zero hp' with ⟨h1, h2⟩ | ⟨h1, -, -, h4⟩
    · simp only [g, if_pos h1]
      exact h2
    · simp only [g, if_neg h1]
      exact (hσ _ h4).1
  · intro p hp q hq hpq
    have hp' : layerMat w L j p.1 p.2 ≠ 0 := by simpa using hp
    have hq' : layerMat w L j q.1 q.2 ≠ 0 := by simpa using hq
    rcases layerMat_ne_zero hp' with ⟨hp1, -⟩ | ⟨hp1, hp2, -, hp4⟩ <;>
      rcases layerMat_ne_zero hq' with ⟨hq1, -⟩ | ⟨hq1, hq2, -, hq4⟩
    · simpa [g, if_pos hp1, if_pos hq1] using hpq
    · simp only [g, if_pos hp1, if_neg hq1] at hpq
      have := (hσ _ hq4).2
      have h' : p.1 = σ q.2 := by rw [hpq]
      rw [← h'] at this
      omega
    · simp only [g, if_neg hp1, if_pos hq1] at hpq
      have := (hσ _ hp4).2
      have h' : σ p.2 = q.1 := by rw [← hpq]
      rw [h'] at this
      omega
    · simp only [g, if_neg hp1, if_neg hq1, Prod.mk.injEq] at hpq
      exact Prod.ext (by rw [hp2, hq2, hpq.2]) hpq.2

/-! ### Correctness -/

lemma invariant (w : Matrix ν ν R) (L : ν → ℕ) (d : ℕ) (hL : ∀ v u, w v u ≠ 0 → L u < L v)
    (hLd : ∀ v, L v ≤ d) (t : ν) (ht : L t = 0) :
    ∀ j : ℕ, ∀ u, L u ≤ j → (L u = j ∨ ∃ v', w v' u ≠ 0 ∧ j < L v') →
      prodUpTo (layerMat w L) j u t = ∑ a ∈ Finset.range (d + 1), (w ^ a) u t := by
  intro j
  induction j with
  | zero =>
    intro u hu _
    have hu0 : L u = 0 := by omega
    rw [Finset.sum_eq_single 0]
    · simp [prodUpTo]
    · intro b _ hb
      by_contra hne
      have := pow_ne_zero_lev w L hL b u t hne
      omega
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos d)) h
  | succ j ih =>
    intro u hu halive
    simp only [prodUpTo]
    rw [Matrix.mul_apply]
    by_cases hj : L u = j + 1
    · -- wire row
      simp only [layerMat_row_wire hj]
      have hterm : ∀ x, w u x * prodUpTo (layerMat w L) j x t =
          w u x * ∑ a ∈ Finset.range (d + 1), (w ^ a) x t := by
        intro x
        by_cases hx : w u x = 0
        · simp [hx]
        · have hlt := hL u x hx
          rw [ih x (by omega) (by
            by_cases hxj : L x = j
            · exact Or.inl hxj
            · exact Or.inr ⟨u, hx, by omega⟩)]
      simp only [hterm, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hpow : ∀ a, ∑ x, w u x * (w ^ a) x t = (w ^ (a + 1)) u t := by
        intro a
        rw [pow_succ', Matrix.mul_apply]
      simp only [hpow]
      rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun a => (w ^ a) u t)]
      have h0 : (w ^ 0) u t = 0 := by
        rw [pow_zero, Matrix.one_apply, if_neg]
        rintro rfl
        omega
      have hd1 : (w ^ (d + 1)) u t = 0 := by
        by_contra hne
        have := pow_ne_zero_lev w L hL (d + 1) u t hne
        have := hLd u
        omega
      rw [h0, hd1]
    · -- relay row
      have hlt : L u < j + 1 := by omega
      have hex : ∃ v', w v' u ≠ 0 ∧ j + 1 < L v' := by
        rcases halive with h | h
        · exact absurd h hj
        · exact h
      simp only [layerMat_row_relay hj hlt hex, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      obtain ⟨v', hv'1, hv'2⟩ := hex
      exact ih u (by omega) (Or.inr ⟨v', hv'1, by omega⟩)

/-! ### I.7 -/

theorem _root_.EpRigidity.I_7_holds : I_7 := by
  intro R _ α β ν _ _ _ _ d _ C hC hI hO hout
  classical
  let L : ν → ℕ := lev C d
  have hL : ∀ v u, C.w v u ≠ 0 → L u < L v := fun v u h => lev_lt C hC hO h
  have hLd : ∀ v, L v ≤ d := fun v => lev_le C v
  let C0 : Layered R α β ν :=
    ⟨(List.range d).map (fun j => layerMat C.w L (j + 1)), C.inp, C.out⟩
  obtain ⟨m', C', h1, h2, h3, h4, h5⟩ := layered_transfer C0
  refine ⟨m', C', h1 hI.1, h2 hout, ?_, ?_, ?_⟩
  · rw [h3]
    simp [Layered.depth, C0]
  · rw [h4]
    ext x y
    simp only [Layered.matrix, C0, Matrix.of_apply, DagCircuit.matrix]
    rw [chainProd_range (fun j => layerMat C.w L j) d]
    exact invariant C.w L d hL hLd (C.inp y) (lev_inp C hI hO y) d (C.out x)
      (le_of_eq (lev_out C x)) (Or.inl (lev_out C x))
  · rw [h5]
    simp only [Layered.wires, C0, List.map_map]
    have := List.sum_le_length_nsmul
      ((List.range d).map (nnz ∘ fun j => layerMat C.w L (j + 1))) (nnz C.w) (by
        intro n hn
        simp only [List.mem_map, List.mem_range, Function.comp_apply] at hn
        obtain ⟨j, -, rfl⟩ := hn
        exact nnz_layerMat_le C.w L (j + 1))
    simpa [DagCircuit.wires] using this

/-! ### I.7, depth-2 part -/

section depth2

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Indicator of a nonzero entry. -/
noncomputable def ind (r : R) : ℕ := by classical exact if r = 0 then 0 else 1

lemma ind_zero : ind (0 : R) = 0 := by
  unfold ind
  simp

lemma ind_le_one (r : R) : ind r ≤ 1 := by
  unfold ind
  split_ifs <;> simp

lemma ind_of_ne {r : R} (h : r ≠ 0) : ind r = 1 := by
  unfold ind
  rw [if_neg h]

lemma nnz_eq_sum' {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n R) :
    nnz M = ∑ a, ∑ b, ind (M a b) := by
  classical
  unfold nnz ind
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all

lemma nnzV_eq_sum' {m : Type*} [Fintype m] (u : m → R) :
    nnzV u = ∑ a, ind (u a) := by
  classical
  unfold nnzV ind
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp_all

open Classical in
/-- Layer 1: inputs → middle gates, and identity relays of the inputs feeding `Z`. -/
noncomputable def d2W1 (D : Depth2 R α β) :
    Matrix (β ⊕ (Fin D.r ⊕ α)) (β ⊕ (Fin D.r ⊕ α)) R :=
  fun a b => match a, b with
  | Sum.inr (Sum.inl i), Sum.inl y => D.V i y
  | Sum.inl y', Sum.inl y => if y' = y ∧ ∃ x, D.Z x y ≠ 0 then 1 else 0
  | _, _ => 0

/-- Layer 2: middle gates and relayed inputs → outputs. -/
noncomputable def d2W2 (D : Depth2 R α β) :
    Matrix (β ⊕ (Fin D.r ⊕ α)) (β ⊕ (Fin D.r ⊕ α)) R :=
  fun a b => match a, b with
  | Sum.inr (Sum.inr x), Sum.inr (Sum.inl i) => D.U i x
  | Sum.inr (Sum.inr x), Sum.inl y => D.Z x y
  | _, _ => 0

variable (D : Depth2 R α β)

lemma d2W1_mid_inp (i : Fin D.r) (y : β) :
    d2W1 D (Sum.inr (Sum.inl i)) (Sum.inl y) = D.V i y := rfl

open Classical in
lemma d2W1_inp_inp (y' y : β) :
    d2W1 D (Sum.inl y') (Sum.inl y) = if y' = y ∧ ∃ x, D.Z x y ≠ 0 then 1 else 0 := rfl

lemma d2W1_out (x : α) (b : β ⊕ (Fin D.r ⊕ α)) : d2W1 D (Sum.inr (Sum.inr x)) b = 0 := by
  rcases b with _ | _ | _ <;> rfl

lemma d2W1_inr (a : β ⊕ (Fin D.r ⊕ α)) (c : Fin D.r ⊕ α) : d2W1 D a (Sum.inr c) = 0 := by
  rcases a with _ | _ | _ <;> rcases c with _ | _ <;> rfl

lemma d2W2_out_mid (x : α) (i : Fin D.r) :
    d2W2 D (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inl i)) = D.U i x := rfl

lemma d2W2_out_inp (x : α) (y : β) : d2W2 D (Sum.inr (Sum.inr x)) (Sum.inl y) = D.Z x y := rfl

lemma d2W2_out_out (x x' : α) : d2W2 D (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inr x')) = 0 := rfl

lemma d2W2_inp (y : β) (b : β ⊕ (Fin D.r ⊕ α)) : d2W2 D (Sum.inl y) b = 0 := by
  rcases b with _ | _ | _ <;> rfl

lemma d2W2_mid (i : Fin D.r) (b : β ⊕ (Fin D.r ⊕ α)) : d2W2 D (Sum.inr (Sum.inl i)) b = 0 := by
  rcases b with _ | _ | _ <;> rfl

open Classical in
lemma relay_sum (x : α) (y : β) :
    ∑ y', D.Z x y' * (if y' = y ∧ ∃ x, D.Z x y ≠ 0 then (1 : R) else 0) = D.Z x y := by
  rw [Finset.sum_eq_single y]
  · by_cases hz : D.Z x y = 0
    · simp [hz]
    · rw [if_pos ⟨rfl, x, hz⟩, mul_one]
  · intro y' _ hy'
    rw [if_neg (fun h => hy' h.1), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma d2_mul_apply (x : α) (y : β) :
    (d2W2 D * d2W1 D) (Sum.inr (Sum.inr x)) (Sum.inl y) = D.matrix x y := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [d2W2_out_inp, d2W1_inp_inp, d2W2_out_mid, d2W1_mid_inp, d2W2_out_out, zero_mul,
    Finset.sum_const_zero, add_zero, relay_sum, Depth2.matrix, Matrix.of_apply]
  ring

lemma relay_count :
    (∑ y', ∑ y, ind (d2W1 D (Sum.inl y') (Sum.inl y))) ≤ nnz D.Z := by
  classical
  calc (∑ y', ∑ y, ind (d2W1 D (Sum.inl y') (Sum.inl y)))
      ≤ ∑ y', ∑ x, ind (D.Z x y') := by
        apply Finset.sum_le_sum
        intro y' _
        rw [Finset.sum_eq_single y']
        · by_cases hP : ∃ x, D.Z x y' ≠ 0
          · obtain ⟨x, hx⟩ := hP
            calc ind (d2W1 D (Sum.inl y') (Sum.inl y')) ≤ 1 := ind_le_one _
              _ = ind (D.Z x y') := (ind_of_ne hx).symm
              _ ≤ ∑ x', ind (D.Z x' y') :=
                Finset.single_le_sum (f := fun x' => ind (D.Z x' y'))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
          · rw [d2W1_inp_inp, if_neg (show ¬ (y' = y' ∧ ∃ x, D.Z x y' ≠ 0) from fun h => hP h.2),
              ind_zero]
            exact Nat.zero_le _
        · intro y _ hy
          rw [d2W1_inp_inp, if_neg (show ¬ (y' = y ∧ ∃ x, D.Z x y ≠ 0) from
            fun h => hy h.1.symm), ind_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = nnz D.Z := by
        rw [nnz_eq_sum', Finset.sum_comm]

lemma nnz_d2W1_le : nnz (d2W1 D) ≤ (∑ i, nnzV (D.V i)) + nnz D.Z := by
  rw [nnz_eq_sum']
  simp only [Fintype.sum_sum_type, d2W1_inr, d2W1_out, d2W1_mid_inp, ind_zero,
    Finset.sum_const_zero, add_zero, nnzV_eq_sum']
  have h1 := relay_count D
  omega

lemma nnz_d2W2_le : nnz (d2W2 D) ≤ (∑ i, nnzV (D.U i)) + nnz D.Z := by
  rw [nnz_eq_sum', nnz_eq_sum' D.Z]
  simp only [Fintype.sum_sum_type, d2W2_inp, d2W2_mid, d2W2_out_inp, d2W2_out_mid, d2W2_out_out,
    ind_zero, Finset.sum_const_zero, zero_add, add_zero, Finset.sum_add_distrib, nnzV_eq_sum']
  have : (∑ x, ∑ i, ind (D.U i x)) = ∑ i, ∑ x, ind (D.U i x) := Finset.sum_comm
  omega

end depth2

theorem I_7_depth2_holds_alt : I_7_depth2 := by
  intro R _ α β _ _ D
  classical
  let C0 : Layered R α β (β ⊕ (Fin D.r ⊕ α)) :=
    ⟨[d2W1 D, d2W2 D], Sum.inl, fun x => Sum.inr (Sum.inr x)⟩
  obtain ⟨m', C', h1, h2, h3, h4, h5⟩ := layered_transfer C0
  refine ⟨m', C', h1 Sum.inl_injective, h2 (Sum.inr_injective.comp Sum.inr_injective), ?_, ?_, ?_⟩
  · rw [h3]
    rfl
  · rw [h4]
    ext x y
    simp only [Layered.matrix, C0, Matrix.of_apply, chainProd, Matrix.one_mul]
    exact d2_mul_apply D x y
  · rw [h5]
    simp only [Layered.wires, C0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Depth2.size, Finset.sum_add_distrib]
    have := nnz_d2W1_le D
    have := nnz_d2W2_le D
    omega

end NormalForm

end EpRigidity
