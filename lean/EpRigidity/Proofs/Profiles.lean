import EpRigidity.Proofs.ModPoly

/-!
# I.8 (constant depth): the degree-profile argument

For a layered circuit with layers `L₀, …, L_{d-1}` (`L_j : layer j → layer j+1`), every middle node
`v` of layer `j ∈ [1, d-1]` gets the class `(⌊log₂ indeg⌋, ⌊log₂ outdeg⌋)`.  Inserting
`1 = ∑_c P_{j,c}` (`P_{j,c}` the projector on the nodes of class `c`) between consecutive layers
splits the circuit matrix into the profiles `p = (c₁, …, c_{d-1})`.  For each profile, let `D*` be
the largest degree bound `2^{c+1}` occurring in it, at layer `m*`; grouping the profile's paths by
their layer-`m*` node gives `≤ 2s'/D*` rank-one terms with supports `≤ D*^{d-m*}` and `≤ D*^{m*}`,
so the profile costs `≤ 2s'` at `q = 1/d`.  With I.1 this proves I.8 (conditional form).
-/

open Matrix

namespace EpRigidity

section Seg
variable {R : Type*} [CommRing R] {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- `segProd L a n = L (a+n-1) ⋯ L a`. -/
def segProd (L : ℕ → Matrix ν ν R) (a : ℕ) : ℕ → Matrix ν ν R
  | 0 => 1
  | n + 1 => L (a + n) * segProd L a n

theorem segProd_succ (L : ℕ → Matrix ν ν R) (a n : ℕ) :
    segProd L a (n + 1) = L (a + n) * segProd L a n := rfl

theorem segProd_one (L : ℕ → Matrix ν ν R) (a : ℕ) : segProd L a 1 = L a := by
  rw [segProd_succ, add_zero]
  exact Matrix.mul_one _

theorem segProd_add (L : ℕ → Matrix ν ν R) (a n m : ℕ) :
    segProd L a (n + m) = segProd L (a + n) m * segProd L a n := by
  induction m with
  | zero => simp [segProd]
  | succ m ih =>
    rw [← add_assoc, segProd_succ, ih, segProd_succ, Matrix.mul_assoc, add_assoc]

theorem segProd_congr {L L' : ℕ → Matrix ν ν R} (a n : ℕ)
    (h : ∀ j, a ≤ j → j < a + n → L j = L' j) : segProd L a n = segProd L' a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segProd_succ, segProd_succ, h (a + n) (by omega) (by omega),
      ih (fun j h1 h2 => h j h1 (by omega))]

theorem segProd_shift (L : ℕ → Matrix ν ν R) (a n : ℕ) :
    segProd L (a + 1) n = segProd (fun j => L (j + 1)) a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [segProd_succ, segProd_succ, ih, show a + 1 + n = a + n + 1 by omega]

theorem chainProd_eq_segProd (Ls : List (Matrix ν ν R)) :
    chainProd Ls = segProd (fun j => Ls.getD j 0) 0 Ls.length := by
  induction Ls with
  | nil => rfl
  | cons W Ws ih =>
    rw [chainProd, List.length_cons, show Ws.length + 1 = 1 + Ws.length by omega, segProd_add,
      segProd_one]
    have h := segProd_shift (fun j => (W :: Ws).getD j 0) 0 Ws.length
    simp only [zero_add] at h
    rw [h, ih]
    simp

end Seg

section Degrees
variable {R : Type*} [CommRing R] {ν : Type*} [Fintype ν] [DecidableEq ν]
variable (L : ℕ → Matrix ν ν R)

/-- In-degree of node `v` of layer `j ≥ 1` (wires from layer `j-1`). -/
noncomputable def indeg (j : ℕ) (v : ν) : ℕ := nnzV (fun u => L (j - 1) v u)

/-- Out-degree of node `v` of layer `j` (wires to layer `j+1`). -/
noncomputable def outdeg (j : ℕ) (v : ν) : ℕ := nnzV (fun u => L j u v)

/-- The degree class `(⌊log₂ indeg⌋, ⌊log₂ outdeg⌋)`, clamped to `Fin (K+1)`. -/
noncomputable def cls (K j : ℕ) (v : ν) : Fin (K + 1) × Fin (K + 1) :=
  (⟨min (Nat.log 2 (indeg L j v)) K, by omega⟩, ⟨min (Nat.log 2 (outdeg L j v)) K, by omega⟩)

/-- Projector on the nodes of layer `j` of class `c`. -/
noncomputable def proj (K j : ℕ) (c : Fin (K + 1) × Fin (K + 1)) : Matrix ν ν R :=
  Matrix.diagonal fun v => if cls L K j v = c then 1 else 0

theorem sum_proj (K j : ℕ) : ∑ c, proj L K j c = 1 := by
  ext v w
  simp only [proj, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : v = w
  · simp only [if_pos h]
    rw [Finset.sum_ite_eq]
    simp
  · simp [if_neg h]

/-- The class assigned by the profile `p` to layer `j ∈ [1, n]` (`p 0` is layer `n`). -/
def prof {K : ℕ} (n : ℕ) (p : Fin n → Fin (K + 1) × Fin (K + 1)) (j : ℕ) :
    Fin (K + 1) × Fin (K + 1) :=
  if h : 1 ≤ j ∧ j ≤ n then p ⟨n - j, by omega⟩ else (0, 0)

/-- The layers masked by the profile `p`. -/
noncomputable def maskOf (K n : ℕ) (p : Fin n → Fin (K + 1) × Fin (K + 1)) (j : ℕ) :
    Matrix ν ν R :=
  if 1 ≤ j ∧ j ≤ n then L j * proj L K j (prof n p j) else L j

theorem maskOf_zero (K n : ℕ) (p : Fin n → Fin (K + 1) × Fin (K + 1)) :
    maskOf L K n p 0 = L 0 := by
  simp [maskOf]

theorem maskOf_mid (K n : ℕ) (p : Fin n → Fin (K + 1) × Fin (K + 1)) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ n) : maskOf L K n p j = L j * proj L K j (prof n p j) := by
  simp [maskOf, h1, h2]

/-- Summing the masked chains over all profiles gives the circuit matrix. -/
theorem sum_maskOf (K : ℕ) : ∀ n : ℕ,
    ∑ p : Fin n → Fin (K + 1) × Fin (K + 1), segProd (maskOf L K n p) 0 (n + 1) =
      segProd L 0 (n + 1)
  | 0 => by
    rw [Fintype.sum_unique]
    rw [segProd_one, segProd_one, maskOf_zero]
  | n + 1 => by
    have step : ∀ p : Fin (n + 1) → Fin (K + 1) × Fin (K + 1),
        segProd (maskOf L K (n + 1) p) 0 (n + 1 + 1) =
          L (n + 1) * proj L K (n + 1) (p 0) * segProd (maskOf L K n (Fin.tail p)) 0 (n + 1) := by
      intro p
      rw [segProd_succ, zero_add, maskOf_mid L K (n + 1) p (n + 1) (by omega) le_rfl]
      congr 1
      · congr 2
        simp [prof]
      · refine segProd_congr 0 (n + 1) fun j _ hj => ?_
        by_cases h1 : 1 ≤ j
        · rw [maskOf_mid L K (n + 1) p j h1 (by omega), maskOf_mid L K n _ j h1 (by omega)]
          congr 2
          simp only [prof, dif_pos (show 1 ≤ j ∧ j ≤ n + 1 by omega),
            dif_pos (show 1 ≤ j ∧ j ≤ n by omega), Fin.tail]
          congr 1
          ext
          simp only [Fin.val_succ]
          omega
        · have : j = 0 := by omega
          subst this
          rw [maskOf_zero, maskOf_zero]
    simp only [step]
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (K + 1) × Fin (K + 1)))
      (fun x => L (n + 1) * proj L K (n + 1) x.1 * segProd (maskOf L K n x.2) 0 (n + 1)) _
      (fun x => by simp [Fin.consEquiv])]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_maskOf K n, ← Finset.sum_mul, sum_proj, Matrix.mul_one]
    rw [segProd_succ L 0 (n + 1), zero_add]

end Degrees

section Support
open scoped Classical
variable {R : Type*} [CommRing R]

theorem nnzV_lincomb_le {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → R) (F : ι → κ → R) :
    nnzV (fun b => ∑ v, c v * F v b) ≤
      ∑ v ∈ Finset.univ.filter (fun v => c v ≠ 0), nnzV (F v) := by
  classical
  have key : nnzV (fun b => ∑ v, c v * F v b) ≤
      ((Finset.univ.filter (fun v => c v ≠ 0)).biUnion
        (fun v => Finset.univ.filter (fun b => F v b ≠ 0))).card := by
    unfold nnzV
    refine Finset.card_le_card ?_
    intro b hb
    have hb' : ∑ v, c v * F v b ≠ 0 := (Finset.mem_filter.mp hb).2
    rw [Finset.mem_biUnion]
    by_contra hcon
    push_neg at hcon
    apply hb'
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : c v = 0
    · rw [hv, zero_mul]
    · have h2 := hcon v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      have h3 : F v b = 0 := by
        by_contra h4
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩)
      rw [h3, mul_zero]
  refine key.trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold nnzV
  congr 1

theorem nnzV_comp_le {α ν : Type*} [Fintype α] [Fintype ν] (g : ν → R) (f : α → ν)
    (hf : Function.Injective f) : nnzV (fun x => g (f x)) ≤ nnzV g := by
  classical
  rw [nnzV_eq_card, nnzV_eq_card]
  exact Fintype.card_le_of_injective (fun x => ⟨f x.1, x.2⟩)
    (fun a b h => Subtype.ext (hf (congrArg Subtype.val h)))

variable {ν : Type*} [Fintype ν] [DecidableEq ν]

theorem sum_nnzV_rows (A : Matrix ν ν R) : ∑ v, nnzV (fun u => A v u) = nnz A := by
  classical
  unfold nnz nnzV
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

theorem sum_nnzV_cols (A : Matrix ν ν R) : ∑ u, nnzV (fun v => A v u) = nnz A := by
  classical
  unfold nnz nnzV
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem nnzV_row_le (A : Matrix ν ν R) (v : ν) : nnzV (fun u => A v u) ≤ nnz A := by
  rw [← sum_nnzV_rows]
  exact Finset.single_le_sum (f := fun v => nnzV (fun u => A v u)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

theorem nnzV_col_le (A : Matrix ν ν R) (u : ν) : nnzV (fun v => A v u) ≤ nnz A := by
  rw [← sum_nnzV_cols]
  exact Finset.single_le_sum (f := fun u => nnzV (fun v => A v u)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ u)

variable (L : ℕ → Matrix ν ν R)

theorem filter_card_le_indeg (K j : ℕ) (σj : Fin (K + 1) × Fin (K + 1)) (w : ν) :
    (Finset.univ.filter fun v => L j w v * (if cls L K j v = σj then (1 : R) else 0) ≠ 0).card ≤
      indeg L (j + 1) w := by
  classical
  unfold indeg nnzV
  simp only [Nat.add_sub_cancel]
  refine Finset.card_le_card fun v hv => ?_
  rw [Finset.mem_filter] at hv ⊢
  refine ⟨Finset.mem_univ _, fun h => hv.2 ?_⟩
  rw [h, zero_mul]

/-- Rows of the lower part of a masked chain. -/
theorem row_bound (K : ℕ) (σ : ℕ → Fin (K + 1) × Fin (K + 1)) (mask : ℕ → Matrix ν ν R)
    (hm0 : mask 0 = L 0) (B : ℕ) :
    ∀ k, 1 ≤ k → (∀ j, 1 ≤ j → j < k → mask j = L j * proj L K j (σ j)) →
      (∀ j, 1 ≤ j → j < k → ∀ v, cls L K j v = σ j → indeg L j v ≤ B) →
      ∀ w, nnzV (fun b => segProd mask 0 k w b) ≤ indeg L k w * B ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _ _ w
    rw [segProd_one, hm0]
    simp [indeg]
  | succ k hk ih =>
    intro hm hB w
    have ih' := ih (fun j h1 h2 => hm j h1 (by omega)) (fun j h1 h2 => hB j h1 (by omega))
    rw [segProd_succ, zero_add, hm k hk (by omega)]
    have hentry : (fun b => (L k * proj L K k (σ k) * segProd mask 0 k) w b) =
        fun b => ∑ v, (L k w v * (if cls L K k v = σ k then (1 : R) else 0)) *
          segProd mask 0 k v b := by
      funext b
      rw [Matrix.mul_apply]
      simp only [proj, Matrix.mul_diagonal]
    rw [hentry]
    refine (nnzV_lincomb_le _ _).trans ?_
    calc ∑ v ∈ Finset.univ.filter (fun v => L k w v *
            (if cls L K k v = σ k then (1 : R) else 0) ≠ 0), nnzV (fun b => segProd mask 0 k v b)
        ≤ ∑ v ∈ Finset.univ.filter (fun v => L k w v *
            (if cls L K k v = σ k then (1 : R) else 0) ≠ 0), B * B ^ (k - 1) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv' := (Finset.mem_filter.mp hv).2
          have hc : cls L K k v = σ k := by
            by_contra hc
            rw [if_neg hc, mul_zero] at hv'
            exact hv' rfl
          exact (ih' v).trans (Nat.mul_le_mul_right _ (hB k hk (by omega) v hc))
      _ = (Finset.univ.filter (fun v => L k w v *
            (if cls L K k v = σ k then (1 : R) else 0) ≠ 0)).card * B ^ k := by
          rw [Finset.sum_const, smul_eq_mul, ← pow_succ']
          congr 2
          omega
      _ ≤ indeg L (k + 1) w * B ^ (k + 1 - 1) := by
          rw [Nat.add_sub_cancel]
          exact Nat.mul_le_mul_right _ (filter_card_le_indeg L K k (σ k) w)

/-- Columns of the upper part of a masked chain. -/
theorem col_bound (K : ℕ) (σ : ℕ → Fin (K + 1) × Fin (K + 1)) (mask : ℕ → Matrix ν ν R)
    (B a : ℕ) :
    ∀ k, 1 ≤ k → (∀ j, a ≤ j → j < a + k → mask j = L j * proj L K j (σ j)) →
      (∀ j, a < j → j < a + k → ∀ v, cls L K j v = σ j → outdeg L j v ≤ B) →
      ∀ w, nnzV (fun u => segProd mask a k u w) ≤
        (if cls L K a w = σ a then outdeg L a w else 0) * B ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hm _ w
    rw [segProd_one, hm a le_rfl (by omega)]
    simp only [proj, Matrix.mul_diagonal, pow_zero, mul_one, Nat.sub_self]
    split_ifs with h
    · simp [outdeg]
    · simp only [mul_zero]
      unfold nnzV
      simp
  | succ k hk ih =>
    intro hm hB w
    have ih' := ih (fun j h1 h2 => hm j h1 (by omega)) (fun j h1 h2 => hB j h1 (by omega))
    rw [segProd_succ, hm (a + k) (by omega) (by omega)]
    have hentry : (fun u => (L (a + k) * proj L K (a + k) (σ (a + k)) * segProd mask a k) u w) =
        fun u => ∑ v, ((if cls L K (a + k) v = σ (a + k) then (1 : R) else 0) *
          segProd mask a k v w) * L (a + k) u v := by
      funext u
      rw [Matrix.mul_apply]
      simp only [proj, Matrix.mul_diagonal]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hentry]
    refine (nnzV_lincomb_le _ _).trans ?_
    have hsub : (Finset.univ.filter (fun v => (if cls L K (a + k) v = σ (a + k) then (1 : R)
        else 0) * segProd mask a k v w ≠ 0)).card ≤ nnzV (fun u => segProd mask a k u w) := by
      classical
      unfold nnzV
      refine Finset.card_le_card fun v hv => ?_
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, fun h => hv.2 ?_⟩
      have h' : segProd mask a k v w = 0 := h
      rw [h', mul_zero]
    calc ∑ v ∈ Finset.univ.filter (fun v => (if cls L K (a + k) v = σ (a + k) then (1 : R)
            else 0) * segProd mask a k v w ≠ 0), nnzV (fun u => L (a + k) u v)
        ≤ ∑ v ∈ Finset.univ.filter (fun v => (if cls L K (a + k) v = σ (a + k) then (1 : R)
            else 0) * segProd mask a k v w ≠ 0), B := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv' := (Finset.mem_filter.mp hv).2
          have hc : cls L K (a + k) v = σ (a + k) := by
            by_contra hc
            rw [if_neg hc, zero_mul] at hv'
            exact hv' rfl
          exact hB (a + k) (by omega) (by omega) v hc
      _ = (Finset.univ.filter (fun v => (if cls L K (a + k) v = σ (a + k) then (1 : R)
            else 0) * segProd mask a k v w ≠ 0)).card * B := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ nnzV (fun u => segProd mask a k u w) * B := Nat.mul_le_mul_right _ hsub
      _ ≤ (if cls L K a w = σ a then outdeg L a w else 0) * B ^ (k - 1) * B :=
          Nat.mul_le_mul_right _ (ih' w)
      _ = (if cls L K a w = σ a then outdeg L a w else 0) * B ^ (k + 1 - 1) := by
          rw [mul_assoc, ← pow_succ]
          congr 2
          omega

end Support


section Main
open scoped Classical
variable {R : Type*} [CommRing R] {ν : Type*} [Fintype ν] [DecidableEq ν]

theorem Depth2.add_costq {α β : Type*} [Fintype α] [Fintype β] (D₁ D₂ : Depth2 R α β) (q : ℝ) :
    (D₁.add D₂).costq q ≤ D₁.costq q + D₂.costq q := by
  change (∑ i : Fin (D₁.r + D₂.r), ((nnzV (Fin.append D₁.U D₂.U i) : ℝ) *
      (nnzV (Fin.append D₁.V D₂.V i) : ℝ)) ^ q) + (nnz (D₁.Z + D₂.Z) : ℝ) ≤
    D₁.costq q + D₂.costq q
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  unfold Depth2.costq
  have h' : (nnz (D₁.Z + D₂.Z) : ℝ) ≤ nnz D₁.Z + nnz D₂.Z := by
    exact_mod_cast nnz_add_le D₁.Z D₂.Z
  linarith

theorem Depth2.zero_costq {α β : Type*} [Fintype α] [Fintype β] (q : ℝ) :
    (Depth2.zero : Depth2 R α β).costq q = 0 := by
  change (∑ i : Fin 0, ((nnzV (Fin.elim0 i : α → R) : ℝ) *
      (nnzV (Fin.elim0 i : β → R) : ℝ)) ^ q) + (nnz (0 : Matrix α β R) : ℝ) = 0
  rw [Fin.sum_univ_zero, nnz_zero_mat, Nat.cast_zero, add_zero]

theorem Depth2.exists_sum_costq {α β ι : Type*} [Fintype α] [Fintype β] (s : Finset ι)
    (D : ι → Depth2 R α β) (q : ℝ) :
    ∃ D' : Depth2 R α β, D'.matrix = ∑ i ∈ s, (D i).matrix ∧
      D'.costq q ≤ ∑ i ∈ s, (D i).costq q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Depth2.zero, by simp [Depth2.zero_matrix], by simp [Depth2.zero_costq]⟩
  | insert a s ha ih =>
    obtain ⟨D', hm, hc⟩ := ih
    refine ⟨(D a).add D', ?_, ?_⟩
    · rw [Depth2.add_matrix, hm, Finset.sum_insert ha]
    · rw [Finset.sum_insert ha]
      exact (Depth2.add_costq _ _ q).trans (by linarith)

variable (L : ℕ → Matrix ν ν R)

theorem cls_fst_eq (K j s : ℕ) (hK : K = Nat.log 2 s) (v : ν) (hdeg : indeg L j v ≤ s) :
    (cls L K j v).1.val = Nat.log 2 (indeg L j v) := by
  have h1 : Nat.log 2 (indeg L j v) ≤ K := hK ▸ Nat.log_mono_right hdeg
  simp only [cls]
  exact min_eq_left h1

theorem cls_snd_eq (K j s : ℕ) (hK : K = Nat.log 2 s) (v : ν) (hdeg : outdeg L j v ≤ s) :
    (cls L K j v).2.val = Nat.log 2 (outdeg L j v) := by
  have h1 : Nat.log 2 (outdeg L j v) ≤ K := hK ▸ Nat.log_mono_right hdeg
  simp only [cls]
  exact min_eq_left h1

theorem lt_two_pow_of_log_le {x c : ℕ} (h : Nat.log 2 x ≤ c) : x < 2 ^ (c + 1) :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) x)
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- The number of contributing nodes of the grouping layer. -/
theorem good_count (K s m : ℕ) (hK : K = Nat.log 2 s) (hs1 : nnz (L (m - 1)) ≤ s)
    (hs2 : nnz (L m) ≤ s) (σm : Fin (K + 1) × Fin (K + 1)) :
    (Finset.univ.filter (fun w => cls L K m w = σm ∧ indeg L m w ≠ 0 ∧ outdeg L m w ≠ 0)).card *
      2 ^ (max σm.1.val σm.2.val + 1) ≤ 2 * s := by
  set G := Finset.univ.filter (fun w => cls L K m w = σm ∧ indeg L m w ≠ 0 ∧ outdeg L m w ≠ 0)
  rcases le_total σm.2.val σm.1.val with h | h
  · rw [max_eq_left h, pow_succ]
    have key : G.card * 2 ^ σm.1.val ≤ s := by
      calc G.card * 2 ^ σm.1.val = ∑ _w ∈ G, 2 ^ σm.1.val := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ G, indeg L m w := Finset.sum_le_sum fun w hw => by
            obtain ⟨hc, hi, -⟩ := (Finset.mem_filter.mp hw).2
            have hdeg : indeg L m w ≤ s := (nnzV_row_le (L (m - 1)) w).trans hs1
            have := cls_fst_eq L K m s hK w hdeg
            rw [hc] at this
            rw [this]
            exact Nat.pow_log_le_self 2 hi
        _ ≤ ∑ w, indeg L m w := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = nnz (L (m - 1)) := sum_nnzV_rows (L (m - 1))
        _ ≤ s := hs1
    linarith
  · rw [max_eq_right h, pow_succ]
    have key : G.card * 2 ^ σm.2.val ≤ s := by
      calc G.card * 2 ^ σm.2.val = ∑ _w ∈ G, 2 ^ σm.2.val := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ G, outdeg L m w := Finset.sum_le_sum fun w hw => by
            obtain ⟨hc, -, ho⟩ := (Finset.mem_filter.mp hw).2
            have hdeg : outdeg L m w ≤ s := (nnzV_col_le (L m) w).trans hs2
            have := cls_snd_eq L K m s hK w hdeg
            rw [hc] at this
            rw [this]
            exact Nat.pow_log_le_self 2 ho
        _ ≤ ∑ w, outdeg L m w := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = nnz (L m) := sum_nnzV_cols (L m)
        _ ≤ s := hs2
    linarith

/-- **One profile costs at most `2s` at `q = 1/(n+1)`.** -/
theorem profile_term {α β : Type*} [Fintype α] [Fintype β] (K n s : ℕ) (hn : 1 ≤ n)
    (hK : K = Nat.log 2 s) (hs : ∀ j, j ≤ n → nnz (L j) ≤ s)
    (inp : β → ν) (out : α → ν) (hinp : Function.Injective inp) (hout : Function.Injective out)
    (σ : ℕ → Fin (K + 1) × Fin (K + 1)) (mask : ℕ → Matrix ν ν R) (hm0 : mask 0 = L 0)
    (hm : ∀ j, 1 ≤ j → j ≤ n → mask j = L j * proj L K j (σ j)) :
    ∃ D : Depth2 R α β,
      D.matrix = Matrix.of (fun x y => segProd mask 0 (n + 1) (out x) (inp y)) ∧
      D.costq (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 2 * s := by
  obtain ⟨m, hmI, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n)
    (fun j => max (σ j).1.val (σ j).2.val) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  rw [Finset.mem_Icc] at hmI
  set c := max (σ m).1.val (σ m).2.val with hc
  set Dst := 2 ^ (c + 1) with hDst
  have hin : ∀ j, 1 ≤ j → j ≤ n → ∀ v, cls L K j v = σ j → indeg L j v ≤ Dst := by
    intro j h1 h2 v hv
    have hdeg : indeg L j v ≤ s := (nnzV_row_le (L (j - 1)) v).trans (hs (j - 1) (by omega))
    have hmx := hmax j (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    have hcl := cls_fst_eq L K j s hK v hdeg
    rw [hv] at hcl
    refine le_of_lt (lt_two_pow_of_log_le ?_)
    rw [← hcl]
    exact (le_max_left _ _).trans hmx
  have hou : ∀ j, 1 ≤ j → j ≤ n → ∀ v, cls L K j v = σ j → outdeg L j v ≤ Dst := by
    intro j h1 h2 v hv
    have hdeg : outdeg L j v ≤ s := (nnzV_col_le (L j) v).trans (hs j h2)
    have hmx := hmax j (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    have hcl := cls_snd_eq L K j s hK v hdeg
    rw [hv] at hcl
    refine le_of_lt (lt_two_pow_of_log_le ?_)
    rw [← hcl]
    exact (le_max_right _ _).trans hmx
  set X := segProd mask m (n + 1 - m) with hX
  set Y := segProd mask 0 m with hY
  have hsplit : segProd mask 0 (n + 1) = X * Y := by
    rw [hX, hY, show n + 1 = m + (n + 1 - m) by omega, segProd_add, zero_add]
    congr 2
    omega
  let e := Fintype.equivFin ν
  refine ⟨⟨Fintype.card ν, fun i x => X (out x) (e.symm i), fun i y => Y (e.symm i) (inp y), 0⟩,
    ?_, ?_⟩
  · ext x y
    simp only [Depth2.matrix, Matrix.of_apply, Matrix.zero_apply, add_zero, hsplit,
      Matrix.mul_apply]
    exact Equiv.sum_comp e.symm (fun w => X (out x) w * Y w (inp y))
  · unfold Depth2.costq
    simp only [nnz_zero_mat, Nat.cast_zero, add_zero]
    rw [Fintype.sum_equiv e.symm _ (fun w => ((nnzV (fun x => X (out x) w) : ℝ) *
      (nnzV (fun y => Y w (inp y)) : ℝ)) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) (fun i => rfl)]
    have hq : (0 : ℝ) < (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
    -- per-node bound
    have hnode : ∀ w, ((nnzV (fun x => X (out x) w) : ℝ) * (nnzV (fun y => Y w (inp y)) : ℝ)) ^
        (((n + 1 : ℕ) : ℝ)⁻¹) ≤
        if (cls L K m w = σ m ∧ indeg L m w ≠ 0 ∧ outdeg L m w ≠ 0) then (Dst : ℝ) else 0 := by
      intro w
      have hU := nnzV_comp_le (fun u => X u w) out hout
      have hV := nnzV_comp_le (fun b => Y w b) inp hinp
      have hXb := col_bound L K σ mask Dst m (n + 1 - m) (by omega)
        (fun j h1 h2 => hm j (by omega) (by omega))
        (fun j h1 h2 v hv => hou j (by omega) (by omega) v hv) w
      have hYb := row_bound L K σ mask hm0 Dst m hmI.1 (fun j h1 h2 => hm j h1 (by omega))
        (fun j h1 h2 v hv => hin j h1 (by omega) v hv) w
      split_ifs with hg
      · obtain ⟨hc', -, -⟩ := hg
        rw [if_pos hc'] at hXb
        have hout1 := hou m hmI.1 hmI.2 w hc'
        have hin1 := hin m hmI.1 hmI.2 w hc'
        have hprod : nnzV (fun x => X (out x) w) * nnzV (fun y => Y w (inp y)) ≤ Dst ^ (n + 1) := by
          calc nnzV (fun x => X (out x) w) * nnzV (fun y => Y w (inp y))
              ≤ (outdeg L m w * Dst ^ (n + 1 - m - 1)) * (indeg L m w * Dst ^ (m - 1)) :=
                Nat.mul_le_mul (hU.trans hXb) (hV.trans hYb)
            _ ≤ (Dst * Dst ^ (n + 1 - m - 1)) * (Dst * Dst ^ (m - 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hout1) (Nat.mul_le_mul_right _ hin1)
            _ = Dst ^ (n + 1) := by
                rw [← pow_succ', ← pow_succ', ← pow_add]
                congr 1
                omega
        have hprod' : ((nnzV (fun x => X (out x) w) : ℝ) * (nnzV (fun y => Y w (inp y)) : ℝ)) ≤
            (Dst : ℝ) ^ (n + 1) := by exact_mod_cast hprod
        calc ((nnzV (fun x => X (out x) w) : ℝ) * (nnzV (fun y => Y w (inp y)) : ℝ)) ^
              (((n + 1 : ℕ) : ℝ)⁻¹) ≤ ((Dst : ℝ) ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by positivity) hprod' hq.le
          _ = Dst := Real.pow_rpow_inv_natCast (by positivity) (by omega)
      · have hzero : nnzV (fun x => X (out x) w) * nnzV (fun y => Y w (inp y)) = 0 := by
          by_cases hc' : cls L K m w = σ m
          · have hg' : indeg L m w = 0 ∨ outdeg L m w = 0 := by
              by_contra hh
              push_neg at hh
              exact hg ⟨hc', hh.1, hh.2⟩
            rcases hg' with h0 | h0
            · have : nnzV (fun y => Y w (inp y)) = 0 := by
                have := hV.trans hYb
                rw [h0, zero_mul] at this
                omega
              rw [this, mul_zero]
            · have : nnzV (fun x => X (out x) w) = 0 := by
                have := hU.trans hXb
                rw [if_pos hc', h0, zero_mul] at this
                omega
              rw [this, zero_mul]
          · have : nnzV (fun x => X (out x) w) = 0 := by
              have := hU.trans hXb
              rw [if_neg hc', zero_mul] at this
              omega
            rw [this, zero_mul]
        have : ((nnzV (fun x => X (out x) w) : ℝ) * (nnzV (fun y => Y w (inp y)) : ℝ)) = 0 := by
          exact_mod_cast hzero
        rw [this, Real.zero_rpow hq.ne']
    refine (Finset.sum_le_sum fun w _ => hnode w).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcount := good_count L K s m hK (hs (m - 1) (by omega)) (hs m hmI.2) (σ m)
    have hcount' : ((Finset.univ.filter (fun w => cls L K m w = σ m ∧ indeg L m w ≠ 0 ∧
        outdeg L m w ≠ 0)).card : ℝ) * (Dst : ℝ) ≤ 2 * s := by
      rw [hDst]
      exact_mod_cast hcount
    exact hcount'

/-- **The degree-profile decomposition**: a layered circuit of depth `n+1` with `≤ s` wires per
layer and distinct input/output nodes has a depth-2 decomposition of `cost_{1/(n+1)}`
`≤ 2s (⌊log₂ s⌋ + 1)^{2n}`. -/
theorem layered_depth2 {α β : Type*} [Fintype α] [Fintype β] (n s : ℕ) (hn : 1 ≤ n)
    (hs : ∀ j, j ≤ n → nnz (L j) ≤ s)
    (inp : β → ν) (out : α → ν) (hinp : Function.Injective inp) (hout : Function.Injective out) :
    ∃ D : Depth2 R α β,
      D.matrix = Matrix.of (fun x y => segProd L 0 (n + 1) (out x) (inp y)) ∧
      D.costq (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 2 * s * ((Nat.log 2 s + 1 : ℕ) : ℝ) ^ (2 * n) := by
  have hterm : ∀ p : Fin n → Fin (Nat.log 2 s + 1) × Fin (Nat.log 2 s + 1), ∃ D : Depth2 R α β,
      D.matrix = Matrix.of (fun x y =>
        segProd (maskOf L (Nat.log 2 s) n p) 0 (n + 1) (out x) (inp y)) ∧
      D.costq (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 2 * s := fun p =>
    profile_term L (Nat.log 2 s) n s hn rfl hs inp out hinp hout (prof n p)
      (maskOf L (Nat.log 2 s) n p) (maskOf_zero L _ n p)
      (fun j h1 h2 => maskOf_mid L _ n p j h1 h2)
  choose Dp hDpm hDpc using hterm
  obtain ⟨D, hDm, hDc⟩ := Depth2.exists_sum_costq Finset.univ Dp (((n + 1 : ℕ) : ℝ)⁻¹)
  refine ⟨D, ?_, ?_⟩
  · rw [hDm]
    ext x y
    simp only [Matrix.sum_apply, hDpm, Matrix.of_apply]
    rw [← Matrix.sum_apply (out x) (inp y) Finset.univ
      (fun p => segProd (maskOf L (Nat.log 2 s) n p) 0 (n + 1)), sum_maskOf L (Nat.log 2 s) n]
  · refine hDc.trans ?_
    refine (Finset.sum_le_sum fun p _ => hDpc p).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, ← pow_two, ← pow_mul, nsmul_eq_mul]
    push_cast
    ring

end Main

theorem qRect_inv (n : ℕ) (hn : 1 ≤ n) :
    qRect (1 / (((n + 1 : ℕ) : ℝ) - 1)) = (((n + 1 : ℕ) : ℝ))⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [show ((n + 1 : ℕ) : ℝ) - 1 = n by push_cast; ring]
  unfold qRect
  push_cast
  field_simp

theorem layers_nnz_le_wires {K ν α β : Type*} [CommRing K] [Fintype ν] [DecidableEq ν]
    (C : Layered K α β ν) (j : ℕ) (hj : j < C.layers.length) :
    nnz (C.layers.getD j 0) ≤ C.wires := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))

/-- **I.8 (conditional form) holds.** -/
theorem I_8_cond_holds : I_8_cond := by
  intro K _ P hF1 d hd n _ _ M hM ν _ _ C hinp hout hdepth hC
  obtain ⟨nn, rfl⟩ : ∃ nn, d = nn + 1 := ⟨d - 1, by omega⟩
  have hnn : 1 ≤ nn := by omega
  have hlen : C.layers.length = nn + 1 := hdepth
  have hs : ∀ j, j ≤ nn → nnz ((fun j => C.layers.getD j 0) j) ≤ C.wires :=
    fun j hj => layers_nnz_le_wires C j (by omega)
  obtain ⟨D, hDm, hDc⟩ := layered_depth2 (fun j => C.layers.getD j 0) nn C.wires hnn hs
    C.inp C.out hinp hout
  have hDM : D.matrix = M := by
    rw [hDm, ← hC]
    ext x y
    simp only [Matrix.of_apply, Layered.matrix, chainProd_eq_segProd, hlen]
  have hinj : Function.Injective (algebraMap K (AlgebraicClosure K)) :=
    (algebraMap K (AlgebraicClosure K)).injective
  have hlam : (0 : ℝ) < 1 / (((nn + 1 : ℕ) : ℝ) - 1) := by
    rw [show ((nn + 1 : ℕ) : ℝ) - 1 = nn by push_cast; ring]
    have : (0 : ℝ) < nn := by exact_mod_cast hnn
    positivity
  have h1 := Phi_depth2_le P hF1 hlam (D.map (algebraMap K (AlgebraicClosure K)))
  rw [depth2_map_matrix, hDM, depth2_map_costq _ hinj, qRect_inv nn hnn] at h1
  refine (hM.trans (h1.trans hDc)).trans ?_
  have h3 : ((Nat.log 2 C.wires + 1 : ℕ) : ℝ) ≤ Real.logb 2 C.wires + 1 := by
    have h4 := Real.natLog_le_logb C.wires 2
    simp only [Nat.cast_ofNat] at h4
    push_cast
    linarith
  rw [show 2 * (nn + 1) - 2 = 2 * nn by omega]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 _) (by positivity)

theorem eRect_inv (nn : ℕ) (hnn : 1 ≤ nn) :
    eRect (1 / (((nn + 1 : ℕ) : ℝ) - 1)) = Ed (nn + 1) := by
  have hn : (0 : ℝ) < nn := by exact_mod_cast hnn
  unfold eRect Ed
  rw [show ((nn + 1 : ℕ) : ℝ) - 1 = nn by push_cast; ring]
  have hsq : Real.sqrt (1 + (1 / (nn : ℝ)) ^ 2) = Real.sqrt ((nn : ℝ) ^ 2 + 1) / nn := by
    rw [show 1 + (1 / (nn : ℝ)) ^ 2 = ((nn : ℝ) ^ 2 + 1) / (nn : ℝ) ^ 2 by field_simp]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hn.le]
  rw [hsq]
  push_cast
  field_simp

/-- **I.8 holds** for the matrices of I.3 (layered circuits). -/
theorem I_8_holds : I_8 := by
  intro hPP K _ m A hA d hd ν _ _ C hinp hout hdepth hC
  obtain ⟨P, hP⟩ := hPP (AlgebraicClosure K)
  have hinj : Function.Injective (algebraMap K (AlgebraicClosure K)) :=
    (algebraMap K (AlgebraicClosure K)).injective
  have hA' : ∀ i, Nondeg2 ((A i).map (algebraMap K (AlgebraicClosure K))) :=
    fun i => nondeg2_map _ hinj (A i) (hA i)
  obtain ⟨nn, rfl⟩ : ∃ nn, d = nn + 1 := ⟨d - 1, by omega⟩
  have hlam : (0 : ℝ) < 1 / (((nn + 1 : ℕ) : ℝ) - 1) := by
    rw [show ((nn + 1 : ℕ) : ℝ) - 1 = nn by push_cast; ring]
    have : (0 : ℝ) < nn := by exact_mod_cast (show 0 < nn by omega)
    positivity
  have hval := Phi_kronProd_eq P hP hlam m _ hA'
  have hM : (Fintype.card (BVec m) : ℝ) ^ Ed (nn + 1) ≤
      (P (1 / (((nn + 1 : ℕ) : ℝ) - 1))).Φ
        (Tensor4.CM ((kronProd A).map (algebraMap K (AlgebraicClosure K)))) := by
    rw [kronProd_map, hval, card_BVec, eRect_inv nn (by omega)]
    push_cast
    exact le_refl _
  have := I_8_cond_holds K P hP.1 (nn + 1) hd (BVec m) (kronProd A) hM ν C hinp hout hdepth hC
  rw [card_BVec] at this
  push_cast at this
  exact this

end EpRigidity
