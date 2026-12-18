import Mathlib

/-!
# Beneš routing (Paper I, Appendix B, Lemma B.3)

For `ℓ ≥ 1`, every permutation `σ` of `{0,1}^ℓ` is a composition `τ_0 ∘ τ_1 ∘ ⋯ ∘ τ_{2ℓ−2}` of
*layers* `τ_j(ξ) = ξ ⊕ s_j(ξ) e_{d_j}` whose switch functions satisfy `s_j(ξ ⊕ e_{d_j}) = s_j(ξ)`,
with dimensions `d_j = j` for `j ≤ ℓ − 1` and `d_j = 2ℓ − 2 − j` for `j ≥ ℓ − 1`.

The proof follows the paper: induction on `ℓ`. Dimension-0 layers `τ_f, τ_l` such that
`τ_f ∘ σ ∘ τ_l` preserves the coordinate `ξ_0` come from a 2-colouring of the 2-regular bipartite
multigraph of input pairs and output pairs; here the colouring comes from a perfect matching given
by Hall's marriage theorem. The two halves `ξ_0 = 0, 1` are then routed by induction, and their
layers glue.
-/

namespace EpRigidity.BSV

open Function

/-- Bit vectors of length `ℓ`. -/
abbrev BV (ℓ : ℕ) := Fin ℓ → Bool

/-- `ξ ⊕ e_d`. -/
def flip {ℓ : ℕ} (d : Fin ℓ) (ξ : BV ℓ) : BV ℓ := update ξ d (!ξ d)

@[simp] theorem flip_apply_self {ℓ : ℕ} (d : Fin ℓ) (ξ : BV ℓ) : flip d ξ d = !ξ d := by
  simp [flip]

theorem flip_apply_ne {ℓ : ℕ} {d k : Fin ℓ} (h : k ≠ d) (ξ : BV ℓ) : flip d ξ k = ξ k := by
  simp [flip, h]

@[simp] theorem flip_flip {ℓ : ℕ} (d : Fin ℓ) (ξ : BV ℓ) : flip d (flip d ξ) = ξ := by
  funext k
  by_cases h : k = d
  · subst h; simp
  · rw [flip_apply_ne h, flip_apply_ne h]

theorem flip_ne {ℓ : ℕ} (d : Fin ℓ) (ξ : BV ℓ) : flip d ξ ≠ ξ := by
  intro h
  have h' := congrFun h d
  rw [flip_apply_self] at h'
  cases hd : ξ d <;> simp [hd] at h'

theorem flip_zero_cons {n : ℕ} (b : Bool) (p : BV n) :
    flip 0 (Fin.cons b p : BV (n + 1)) = Fin.cons (!b) p := by
  funext k
  induction k using Fin.cases with
  | zero => simp [flip]
  | succ k => simp [flip, Fin.succ_ne_zero]

theorem flip_succ_cons {n : ℕ} (d : Fin n) (b : Bool) (p : BV n) :
    flip d.succ (Fin.cons b p : BV (n + 1)) = Fin.cons b (flip d p) := by
  funext k
  induction k using Fin.cases with
  | zero => simp [flip, (Fin.succ_ne_zero d).symm]
  | succ k =>
    by_cases h : k = d
    · subst h; simp [flip]
    · simp [flip, h]

/-- A layer of dimension `d` with switch function `s`: `ξ ↦ ξ ⊕ s(ξ) e_d`. -/
def layer {ℓ : ℕ} (d : Fin ℓ) (s : BV ℓ → Bool) (ξ : BV ℓ) : BV ℓ :=
  if s ξ then flip d ξ else ξ

/-- The switch function of a layer of dimension `d` satisfies `s(ξ ⊕ e_d) = s(ξ)`. -/
def Consistent {ℓ : ℕ} (d : Fin ℓ) (s : BV ℓ → Bool) : Prop := ∀ ξ, s (flip d ξ) = s ξ

theorem layer_layer {ℓ : ℕ} {d : Fin ℓ} {s : BV ℓ → Bool} (hs : Consistent d s) (ξ : BV ℓ) :
    layer d s (layer d s ξ) = ξ := by
  unfold layer
  cases h : s ξ
  · simp [h]
  · simp [hs ξ, h]

/-- The composition `τ_0 ∘ τ_1 ∘ ⋯` of a list of layers (the head is applied last). -/
def composeLayers {ℓ : ℕ} : List (Fin ℓ × (BV ℓ → Bool)) → BV ℓ → BV ℓ
  | [] => id
  | p :: L => layer p.1 p.2 ∘ composeLayers L

theorem composeLayers_append {ℓ : ℕ} (L L' : List (Fin ℓ × (BV ℓ → Bool))) (ξ : BV ℓ) :
    composeLayers (L ++ L') ξ = composeLayers L (composeLayers L' ξ) := by
  induction L with
  | nil => rfl
  | cons p L ih => simp only [List.cons_append, composeLayers, comp_apply, ih]

/-- The dimensions of the Beneš network on `{0,1}^ℓ`, recursively: `[0]` for `ℓ = 1`, and
`0, (dims of ℓ − 1) + 1, 0` for `ℓ ≥ 2`. -/
def benesDims : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | n + 2 => 0 :: ((benesDims (n + 1)).map (· + 1) ++ [0])

theorem benesDims_length (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : (benesDims ℓ).length = 2 * ℓ - 1 := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [benesDims, List.length_cons, List.length_append, List.length_map,
      List.length_nil]
    rw [ih]
    omega

theorem benesDims_getElem (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : ℕ) (hj : j < (benesDims ℓ).length) :
    (benesDims ℓ)[j] = if j ≤ ℓ - 1 then j else 2 * ℓ - 2 - j := by
  induction ℓ, hℓ using Nat.le_induction generalizing j with
  | base =>
    simp [benesDims] at hj
    subst hj
    simp [benesDims]
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlen := benesDims_length (m + 1) hn
    rcases j with _ | j
    · simp [benesDims]
    · simp only [benesDims, List.getElem_cons_succ]
      have hj' : j < (benesDims (m + 1)).length + 1 := by
        simp only [benesDims, List.length_cons, List.length_append, List.length_map,
          List.length_nil] at hj
        omega
      by_cases hjl : j < (benesDims (m + 1)).length
      · rw [List.getElem_append_left (by simpa using hjl), List.getElem_map, ih j hjl]
        rw [hlen] at hjl
        split_ifs <;> omega
      · have hjeq : j = (benesDims (m + 1)).length := by omega
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.getElem_singleton]
        rw [hlen] at hjeq
        split_ifs <;> omega

/-! ### The colouring of the input and output pairs -/

theorem tail_flip_zero {n : ℕ} (ζ : BV (n + 1)) : Fin.tail (flip 0 ζ) = Fin.tail ζ := by
  funext k
  simp [Fin.tail, flip_apply_ne (Fin.succ_ne_zero k)]

theorem cons_tail_eq {n : ℕ} {x : BV (n + 1)} {c : Bool} (h : x 0 = c) :
    (Fin.cons c (Fin.tail x) : BV (n + 1)) = x := by
  rw [← h]; exact Fin.cons_self_tail x

theorem bool_eq_not_of_ne {u v : Bool} (h : ¬ u = v) : u = !v := by
  revert h; cases u <;> cases v <;> decide

/-- A colouring `c` of `{0,1}^{n+1}` that differs on every input pair `{ζ, ζ ⊕ e₀}` and on the two
preimages `ζ, σ⁻¹(σ(ζ) ⊕ e₀)` of every output pair. -/
theorem exists_coloring {n : ℕ} (σ : Equiv.Perm (BV (n + 1))) :
    ∃ c : BV (n + 1) → Bool, (∀ ζ, c (flip 0 ζ) = !c ζ) ∧
      ∀ ζ, c (σ.symm (flip 0 (σ ζ))) = !c ζ := by
  classical
  -- input pairs and output pairs are indexed by the tail in `{0,1}^n`
  let out : BV n → Bool → BV n := fun p b => Fin.tail (σ (Fin.cons b p))
  let t : BV n → Finset (BV n) := fun p => {out p false, out p true}
  -- the two elements of the output pair of `σ x`
  have hpair : ∀ x y : BV (n + 1), Fin.tail (σ y) = Fin.tail (σ x) → y = x ∨ y = σ.symm (flip 0 (σ x)) := by
    intro x y hxy
    have hy : σ y = Fin.cons (σ y 0) (Fin.tail (σ x)) := by rw [← hxy]; exact (Fin.cons_self_tail _).symm
    have hx : σ x = Fin.cons (σ x 0) (Fin.tail (σ x)) := (Fin.cons_self_tail _).symm
    by_cases h0 : σ y 0 = σ x 0
    · left
      apply σ.injective
      rw [hy, h0]
      exact Fin.cons_self_tail _
    · right
      have hfl : flip 0 (σ x) = Fin.cons (!σ x 0) (Fin.tail (σ x)) := by
        conv_lhs => rw [hx]
        exact flip_zero_cons _ _
      have hb : σ y 0 = !σ x 0 := bool_eq_not_of_ne h0
      rw [hfl, ← hb, ← hy]
      simp
  have hall : ∀ S : Finset (BV n), S.card ≤ (S.biUnion t).card := by
    intro S
    have h1 : (S ×ˢ (Finset.univ : Finset Bool)).card ≤ 2 * (S.biUnion t).card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := fun e => out e.1 e.2) ?_ 2 ?_
      · intro e he
        obtain ⟨hp, -⟩ := Finset.mem_product.mp he
        refine Finset.mem_biUnion.mpr ⟨e.1, hp, ?_⟩
        cases e.2 <;> simp [t]
      · intro q _
        -- the edges into the output pair `q` come from at most two elements
        obtain ⟨x, hx⟩ : ∃ x : BV (n + 1), Fin.tail (σ x) = q :=
          ⟨σ.symm (Fin.cons false q), by simp⟩
        let x' := σ.symm (flip 0 (σ x))
        have hsub : (S ×ˢ (Finset.univ : Finset Bool)).filter (fun e => out e.1 e.2 = q) ⊆
            ({(Fin.tail x, x 0), (Fin.tail x', x' 0)} : Finset (BV n × Bool)) := by
          intro e he
          obtain ⟨-, hq⟩ := Finset.mem_filter.mp he
          have htl : Fin.tail (σ (Fin.cons e.2 e.1)) = Fin.tail (σ x) := by
            rw [hx]; exact hq
          rcases hpair x _ htl with h | h
          · have : e = (Fin.tail x, x 0) := by
              rw [← h]; simp
            simp [this]
          · have : e = (Fin.tail x', x' 0) := by
              rw [show x' = σ.symm (flip 0 (σ x)) from rfl, ← h]; simp
            simp [this]
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h1
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hfsurj : Surjective f := Finite.injective_iff_surjective.mp hfinj
  -- the chosen bit of each input pair
  have hchoice : ∀ p, ∃ b, out p b = f p := by
    intro p
    have h := hft p
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  choose e he using hchoice
  refine ⟨fun ζ => decide (ζ 0 = e (Fin.tail ζ)), fun ζ => ?_, fun ζ => ?_⟩
  · simp only
    rw [flip_apply_self, tail_flip_zero]
    cases ζ 0 <;> cases e (Fin.tail ζ) <;> simp
  · simp only
    set ζ' := σ.symm (flip 0 (σ ζ)) with hζ'
    have hne : ζ' ≠ ζ := by
      intro h
      have : flip 0 (σ ζ) = σ ζ := by rw [← σ.apply_symm_apply (flip 0 (σ ζ)), ← hζ', h]
      exact flip_ne 0 _ this
    have htl' : Fin.tail (σ ζ') = Fin.tail (σ ζ) := by
      rw [hζ', σ.apply_symm_apply, tail_flip_zero]
    -- `out (tail x) (x 0) = tail (σ x)`
    have hout : ∀ x : BV (n + 1), out (Fin.tail x) (x 0) = Fin.tail (σ x) := by
      intro x; simp only [out, Fin.cons_self_tail]
    -- at most one of `ζ, ζ'` is chosen
    have hmost : ¬ (ζ 0 = e (Fin.tail ζ) ∧ ζ' 0 = e (Fin.tail ζ')) := by
      rintro ⟨h1, h2⟩
      have hf1 : f (Fin.tail ζ) = Fin.tail (σ ζ) := by rw [← he, ← h1, hout]
      have hf2 : f (Fin.tail ζ') = Fin.tail (σ ζ) := by rw [← he, ← h2, hout, htl']
      have hp : Fin.tail ζ' = Fin.tail ζ := hfinj (hf2.trans hf1.symm)
      apply hne
      rw [← Fin.cons_self_tail ζ', ← Fin.cons_self_tail ζ, hp, h2, h1, hp]
    -- at least one is chosen
    have hleast : ζ 0 = e (Fin.tail ζ) ∨ ζ' 0 = e (Fin.tail ζ') := by
      obtain ⟨p, hp⟩ := hfsurj (Fin.tail (σ ζ))
      let w : BV (n + 1) := Fin.cons (e p) p
      have hw : Fin.tail (σ w) = Fin.tail (σ ζ) := by
        have := he p
        simp only [out] at this
        rw [this, hp]
      rcases hpair ζ w hw with h | h
      · left
        have h0 : w 0 = ζ 0 := by rw [h]
        have ht : Fin.tail w = Fin.tail ζ := by rw [h]
        simp only [w, Fin.cons_zero, Fin.tail_cons] at h0 ht
        rw [← h0, ← ht]
      · right
        have h0 : w 0 = ζ' 0 := by rw [h]
        have ht : Fin.tail w = Fin.tail ζ' := by rw [h]
        simp only [w, Fin.cons_zero, Fin.tail_cons] at h0 ht
        rw [← h0, ← ht]
    by_cases h1 : ζ 0 = e (Fin.tail ζ)
    · have h2 : ¬ ζ' 0 = e (Fin.tail ζ') := fun h2 => hmost ⟨h1, h2⟩
      simp [h1, h2]
    · have h2 : ζ' 0 = e (Fin.tail ζ') := hleast.resolve_left h1
      simp [h1, h2]

/-! ### Layers as permutations, halves, and gluing -/

/-- A layer as a permutation. -/
def layerPerm {ℓ : ℕ} (d : Fin ℓ) (s : BV ℓ → Bool) (hs : Consistent d s) : Equiv.Perm (BV ℓ) :=
  Involutive.toPerm (layer d s) (layer_layer hs)

/-- The restriction of a permutation preserving `ξ₀` to the half `ξ₀ = c`. -/
def halfPerm {n : ℕ} (π : Equiv.Perm (BV (n + 1))) (hπ : ∀ ξ, π ξ 0 = ξ 0) (c : Bool) :
    Equiv.Perm (BV n) where
  toFun t := Fin.tail (π (Fin.cons c t))
  invFun t := Fin.tail (π.symm (Fin.cons c t))
  left_inv t := by
    have h0 : π (Fin.cons c t) 0 = c := by rw [hπ]; rfl
    simp only
    rw [cons_tail_eq h0]
    simp
  right_inv t := by
    have hπ' : ∀ ξ, π.symm ξ 0 = ξ 0 := fun ξ => by
      have := hπ (π.symm ξ); rw [Equiv.apply_symm_apply] at this; exact this.symm
    have h0 : π.symm (Fin.cons c t) 0 = c := by rw [hπ']; rfl
    simp only
    rw [cons_tail_eq h0]
    simp

/-- Glue the layers of the two halves (same dimensions) into layers of `{0,1}^{n+1}`. -/
def glue {n : ℕ} : List (Fin n × (BV n → Bool)) → List (Fin n × (BV n → Bool)) →
    List (Fin (n + 1) × (BV (n + 1) → Bool))
  | p :: L₀, q :: L₁ =>
      (p.1.succ, fun ξ => if ξ 0 then q.2 (Fin.tail ξ) else p.2 (Fin.tail ξ)) :: glue L₀ L₁
  | _, _ => []

theorem glue_dims {n : ℕ} (L₀ L₁ : List (Fin n × (BV n → Bool)))
    (h : L₀.map (fun p => (p.1 : ℕ)) = L₁.map (fun p => (p.1 : ℕ))) :
    (glue L₀ L₁).map (fun p => (p.1 : ℕ)) = (L₀.map (fun p => (p.1 : ℕ))).map (· + 1) := by
  induction L₀ generalizing L₁ with
  | nil => cases L₁ <;> simp [glue]
  | cons p L₀ ih =>
    cases L₁ with
    | nil => simp at h
    | cons q L₁ =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [glue, List.map_cons, Fin.val_succ, ih L₁ h.2]

theorem glue_consistent {n : ℕ} (L₀ L₁ : List (Fin n × (BV n → Bool)))
    (h : L₀.map (fun p => (p.1 : ℕ)) = L₁.map (fun p => (p.1 : ℕ)))
    (h₀ : ∀ p ∈ L₀, Consistent p.1 p.2) (h₁ : ∀ p ∈ L₁, Consistent p.1 p.2) :
    ∀ p ∈ glue L₀ L₁, Consistent p.1 p.2 := by
  induction L₀ generalizing L₁ with
  | nil => cases L₁ <;> simp [glue]
  | cons p L₀ ih =>
    cases L₁ with
    | nil => simp at h
    | cons q L₁ =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hpq : p.1 = q.1 := Fin.ext h.1
      intro r hr
      simp only [glue, List.mem_cons] at hr
      rcases hr with rfl | hr
      · intro ξ
        have h0 : flip p.1.succ ξ 0 = ξ 0 := flip_apply_ne (Fin.succ_ne_zero _).symm ξ
        have ht : Fin.tail (flip p.1.succ ξ) = flip p.1 (Fin.tail ξ) := by
          conv_lhs => rw [← Fin.cons_self_tail ξ]
          rw [flip_succ_cons, Fin.tail_cons]
        simp only [h0, ht]
        cases ξ 0
        · exact h₀ p (List.mem_cons_self) (Fin.tail ξ)
        · rw [hpq]; exact h₁ q (List.mem_cons_self) (Fin.tail ξ)
      · exact ih L₁ h.2 (fun r hr => h₀ r (List.mem_cons_of_mem _ hr))
          (fun r hr => h₁ r (List.mem_cons_of_mem _ hr)) r hr

theorem glue_compose {n : ℕ} (L₀ L₁ : List (Fin n × (BV n → Bool)))
    (h : L₀.map (fun p => (p.1 : ℕ)) = L₁.map (fun p => (p.1 : ℕ))) (c : Bool) (t : BV n) :
    composeLayers (glue L₀ L₁) (Fin.cons c t) =
      Fin.cons c (composeLayers (if c then L₁ else L₀) t) := by
  induction L₀ generalizing L₁ t with
  | nil =>
    cases L₁ with
    | nil => cases c <;> rfl
    | cons q L₁ => simp at h
  | cons p L₀ ih =>
    cases L₁ with
    | nil => simp at h
    | cons q L₁ =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hpq : p.1 = q.1 := Fin.ext h.1
      have key : ∀ (u : BV n), layer p.1.succ
          (fun ξ => if ξ 0 then q.2 (Fin.tail ξ) else p.2 (Fin.tail ξ)) (Fin.cons c u) =
          Fin.cons c (layer p.1 (if c then q.2 else p.2) u) := by
        intro u
        cases c
        · simp only [layer, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false]
          split_ifs <;> simp [flip_succ_cons]
        · simp only [layer, Fin.cons_zero, Fin.tail_cons, ite_true]
          split_ifs <;> simp [flip_succ_cons]
      simp only [glue, composeLayers, comp_apply]
      rw [ih L₁ h.2 t, key]
      cases c
      · simp [composeLayers]
      · simp [composeLayers, hpq]

/-! ### The routing theorem -/

theorem bv1_cases (ξ η : BV 1) : η = ξ ∨ η = flip 0 ξ := by
  by_cases h : η 0 = ξ 0
  · left; funext k; fin_cases k; exact h
  · right; funext k; fin_cases k
    simp only [Fin.zero_eta, Fin.isValue, flip_apply_self]
    exact bool_eq_not_of_ne h

theorem bv1_fix_iff (σ : Equiv.Perm (BV 1)) (ξ : BV 1) : σ (flip 0 ξ) = flip 0 ξ ↔ σ ξ = ξ := by
  constructor
  · intro h
    rcases bv1_cases ξ (σ ξ) with h' | h'
    · exact h'
    · exact absurd (σ.injective (h.trans h'.symm)) (flip_ne 0 ξ)
  · intro h
    rcases bv1_cases (flip 0 ξ) (σ (flip 0 ξ)) with h' | h'
    · exact h'
    · rw [flip_flip] at h'
      exact absurd (σ.injective (h'.trans h.symm)) (flip_ne 0 ξ)

theorem benes_aux (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (σ : Equiv.Perm (BV ℓ)) :
    ∃ L : List (Fin ℓ × (BV ℓ → Bool)), L.map (fun p => (p.1 : ℕ)) = benesDims ℓ ∧
      (∀ p ∈ L, Consistent p.1 p.2) ∧ ∀ ξ, composeLayers L ξ = σ ξ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    -- one coordinate: `σ` is the identity or the swap
    classical
    let s : BV 1 → Bool := fun ξ => decide (σ ξ ≠ ξ)
    refine ⟨[(0, s)], rfl, ?_, fun ξ => ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      intro ξ
      simp only [s, ne_eq, bv1_fix_iff σ ξ]
    · simp only [composeLayers, comp_apply, id, layer, s]
      by_cases h : σ ξ = ξ
      · simp [h]
      · rcases bv1_cases ξ (σ ξ) with h' | h'
        · exact absurd h' h
        · simp [h, h', flip_ne 0 ξ]
  | succ n hn ih =>
    classical
    obtain ⟨c, hc1, hc2⟩ := exists_coloring (n := n) σ
    -- the switches of the outer layers
    let a : BV (n + 1) → Bool := fun ζ => xor (ζ 0) (c ζ)
    let b : BV (n + 1) → Bool := fun y => xor (y 0) (c (σ.symm y))
    have ha : Consistent 0 a := by
      intro ζ; simp only [a, flip_apply_self, hc1]; cases ζ 0 <;> cases c ζ <;> rfl
    have hb : Consistent 0 b := by
      intro y
      have := hc2 (σ.symm y)
      rw [σ.apply_symm_apply] at this
      simp only [b, flip_apply_self, this]
      cases y 0 <;> cases c (σ.symm y) <;> rfl
    let π : Equiv.Perm (BV (n + 1)) := layerPerm 0 b hb * σ * layerPerm 0 a ha
    have hπapp : ∀ ξ, π ξ = layer 0 b (σ (layer 0 a ξ)) := fun ξ => rfl
    -- `π` preserves `ξ₀`
    have hπ0 : ∀ ξ, π ξ 0 = ξ 0 := by
      intro ξ
      rw [hπapp]
      set ζ := layer 0 a ξ with hζ
      have hζ0 : ζ 0 = xor (ξ 0) (a ξ) := by
        simp only [hζ, layer]; split_ifs with h <;> simp [h]
      have haζ : a ζ = a ξ := by
        simp only [hζ, layer]; split_ifs <;> simp [ha ξ]
      have hy : layer 0 b (σ ζ) 0 = c ζ := by
        have hbz : b (σ ζ) = xor (σ ζ 0) (c ζ) := by simp only [b, Equiv.symm_apply_apply]
        unfold layer
        rw [hbz]
        cases h1 : σ ζ 0 <;> cases h2 : c ζ <;> simp [flip_apply_self, h1, h2]
      rw [hy]
      have hdef : a ζ = xor (ζ 0) (c ζ) := rfl
      rw [haζ, hζ0] at hdef
      have key : ∀ u v w : Bool, v = xor (xor u v) w → w = u := by decide
      exact key _ _ _ hdef
    -- route the halves
    obtain ⟨L₀, hd₀, hc₀, hL₀⟩ := ih (halfPerm π hπ0 false)
    obtain ⟨L₁, hd₁, hc₁, hL₁⟩ := ih (halfPerm π hπ0 true)
    have hdims : L₀.map (fun p => (p.1 : ℕ)) = L₁.map (fun p => (p.1 : ℕ)) := hd₀.trans hd₁.symm
    refine ⟨(0, b) :: (glue L₀ L₁ ++ [(0, a)]), ?_, ?_, fun ξ => ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [List.map_cons, List.map_append, List.map_nil, Fin.val_zero, benesDims,
        glue_dims L₀ L₁ hdims, hd₀]
    · intro p hp
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | hp | rfl
      · exact hb
      · exact glue_consistent L₀ L₁ hdims hc₀ hc₁ p hp
      · exact ha
    · simp only [composeLayers, comp_apply]
      rw [composeLayers_append]
      simp only [composeLayers, comp_apply, id]
      set ζ := layer 0 a ξ with hζ
      rw [← Fin.cons_self_tail ζ, glue_compose L₀ L₁ hdims]
      have hhalf : composeLayers (if ζ 0 then L₁ else L₀) (Fin.tail ζ) =
          Fin.tail (π (Fin.cons (ζ 0) (Fin.tail ζ))) := by
        cases h : ζ 0
        · simp only [ite_false, Bool.false_eq_true]; rw [hL₀]; rfl
        · simp only [ite_true]; rw [hL₁]; rfl
      rw [hhalf, Fin.cons_self_tail ζ]
      have hπζ : (Fin.cons (ζ 0) (Fin.tail (π ζ)) : BV (n + 1)) = π ζ := by
        conv_lhs => rw [← hπ0 ζ]
        exact Fin.cons_self_tail _
      rw [hπζ, hπapp, hζ, layer_layer ha, layer_layer hb]

/-- **Beneš routing (Lemma B.3).** For `ℓ ≥ 1`, every permutation `σ` of `{0,1}^ℓ` is a
composition `τ_0 ∘ ⋯ ∘ τ_{2ℓ−2}` of layers with consistent switch functions, layer `j` having
dimension `j` for `j ≤ ℓ − 1` and `2ℓ − 2 − j` for `j ≥ ℓ − 1`. -/
theorem benes_routing {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (σ : Equiv.Perm (BV ℓ)) :
    ∃ L : List (Fin ℓ × (BV ℓ → Bool)), L.length = 2 * ℓ - 1 ∧
      (∀ (j : ℕ) (hj : j < L.length), (L[j].1 : ℕ) = if j ≤ ℓ - 1 then j else 2 * ℓ - 2 - j) ∧
      (∀ p ∈ L, Consistent p.1 p.2) ∧ ∀ ξ, composeLayers L ξ = σ ξ := by
  obtain ⟨L, hd, hc, hL⟩ := benes_aux ℓ hℓ σ
  have hlen : L.length = 2 * ℓ - 1 := by
    rw [← benesDims_length ℓ hℓ, ← hd, List.length_map]
  refine ⟨L, hlen, fun j hj => ?_, hc, hL⟩
  have h1 : (L.map (fun p => (p.1 : ℕ)))[j]'(by simpa using hj) = (L[j].1 : ℕ) := by
    simp
  rw [← h1]
  have h2 : j < (benesDims ℓ).length := by rw [← hd]; simpa using hj
  rw [List.getElem_of_eq hd, benesDims_getElem ℓ hℓ j h2]

end EpRigidity.BSV
