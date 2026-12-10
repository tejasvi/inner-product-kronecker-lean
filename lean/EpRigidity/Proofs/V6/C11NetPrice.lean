import EpRigidity.Defs.Networks

/-!
# The price of a product of equality wires

Let `X` be a space with prices (`PricedSpace`), let the one-bit labels `L` be placed at the sites
`loc : L → X.pt`, and let `p, q : I → L` be such that every label is an end of exactly one wire,
that is, `Sum.elim p q : I ⊕ I → L` is bijective. Then the product of equality wires
`⊗_i EQ(p i, q i)` has price `∑_i d(loc (p i), loc (q i))` (`price_eqProduct`). Only the three
properties of a price are used: invariance under renaming legs, additivity for nonzero tensors and
the normalization of a one-bit wire.

* The tensor `1` on no legs has price `0`: by additivity its price `π` satisfies `π = π + π`.
* Renaming the labels along a bijection that preserves the wires and the sites does not change the
  price (`price_relabel`); reindexing the wires does not change the tensor (`eqProduct_comp`).
* A product of wires indexed by `I₁ ⊕ I₂` on the labels `L₁ ⊕ L₂` is the tensor product of the two
  partial products, both nonzero, so the prices add (`price_eqProduct_sum`, `price_split`).
* Induction on the number of wires, with `Fin (n + 1) = Fin n ⊕ Fin 1`.

For `s ∈ ℤ/n` the shift tensor `∑_w e_w ⊗ e_{shift_s(w)}` is the product of the `n` equality wires
`EQ(a_j, t_{j+s})`, and every label is an end of exactly one of them
(`shiftTensor_eq_eqProduct`, `bijective_shift`). Finally, the least power of two `P` at least `P₀`
satisfies `P₀ ≤ P ≤ 2 P₀` for `P₀ ≥ 1`.
-/

open Finset

namespace EpRigidity

namespace NetPrice

/-! ## Products of equality wires -/

/-- A product of equality wires is nonzero: its entry at the all-zero assignment is `1`. -/
theorem eqProduct_ne_zero {L I : Type} [Fintype I] (p q : I → L) : eqProduct p q ≠ 0 := by
  intro h
  have h1 := congrFun h (fun _ => false)
  simp [eqProduct] at h1

/-- Reindexing the wires along a bijection `σ : J ≃ I` does not change the product. -/
theorem eqProduct_comp {L I J : Type} [Fintype I] [Fintype J] (σ : J ≃ I) (p q : I → L) :
    eqProduct p q = eqProduct (fun j => p (σ j)) (fun j => q (σ j)) := by
  funext β
  exact (Equiv.prod_comp σ (fun i => if β (p i) = β (q i) then (1 : ℚ) else 0)).symm

/-- Reindexing the wires preserves the condition that every label is an end of exactly one
wire. -/
theorem bijective_comp {L I J : Type} {p q : I → L} (h : Function.Bijective (Sum.elim p q))
    (σ : J ≃ I) : Function.Bijective (Sum.elim (fun j => p (σ j)) (fun j => q (σ j))) := by
  have : Sum.elim (fun j => p (σ j)) (fun j => q (σ j)) = Sum.elim p q ∘ (σ.sumCongr σ) := by
    funext z; rcases z with j | j <;> rfl
  rw [this]
  exact h.comp (σ.sumCongr σ).bijective

/-- A product of wires indexed by `I₁ ⊕ I₂` on the labels `L₁ ⊕ L₂` is the tensor product of the
two partial products. -/
theorem eqProduct_sum {L₁ L₂ I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] (p₁ q₁ : I₁ → L₁)
    (p₂ q₂ : I₂ → L₂) :
    eqProduct (Sum.map p₁ p₂) (Sum.map q₁ q₂) = fun β =>
      eqProduct p₁ q₁ (fun l => β (Sum.inl l)) * eqProduct p₂ q₂ (fun l => β (Sum.inr l)) := by
  funext β
  unfold eqProduct
  rw [Fintype.prod_sum_type]
  rfl

/-- The wires `EQ(inl i, inr i)`, `i ∈ I`, on the labels `I ⊕ I`: every label is an end of
exactly one wire. -/
theorem bijective_inl_inr (I : Type) :
    Function.Bijective (Sum.elim (Sum.inl : I → I ⊕ I) Sum.inr) := by
  rw [Sum.elim_inl_inr]; exact Function.bijective_id

/-- The wires indexed by `I₁ ⊕ I₂` in standard position on the labels `(I₁ ⊕ I₁) ⊕ (I₂ ⊕ I₂)`. -/
theorem bijective_split (I₁ I₂ : Type) :
    Function.Bijective (Sum.elim (Sum.map (Sum.inl : I₁ → I₁ ⊕ I₁) (Sum.inl : I₂ → I₂ ⊕ I₂))
      (Sum.map Sum.inr Sum.inr)) := by
  constructor
  · rintro ((a | b) | (a | b)) ((a' | b') | (a' | b')) h <;> simp_all
  · rintro ((a | a) | (b | b))
    exacts [⟨Sum.inl (Sum.inl a), rfl⟩, ⟨Sum.inr (Sum.inl a), rfl⟩, ⟨Sum.inl (Sum.inr b), rfl⟩,
      ⟨Sum.inr (Sum.inr b), rfl⟩]

/-! ## Prices -/

variable (X : PricedSpace)

/-- The tensor `1` on no legs has price `0`. -/
theorem price_empty {L : Type} [Fintype L] [IsEmpty L] (loc : L → X.pt) :
    X.price loc (fun _ => 1) = 0 := by
  have h1 : (fun _ => (1 : ℚ)) ≠ (0 : (L → Bool) → ℚ) := by
    intro h; have := congrFun h (fun _ => false); simp at this
  have hmul := X.price_mul loc loc (fun _ => (1 : ℚ)) (fun _ => 1) h1 h1
  have hre : X.price (fun l => loc (Equiv.equivOfIsEmpty (L ⊕ L) L l)) (fun _ => (1 : ℚ)) =
      X.price loc (fun _ => 1) :=
    X.price_reindex (Equiv.equivOfIsEmpty (L ⊕ L) L) loc (fun _ => 1)
  have hloc : Sum.elim loc loc = fun l => loc (Equiv.equivOfIsEmpty (L ⊕ L) L l) :=
    funext fun l => isEmptyElim l
  simp only [mul_one] at hmul
  rw [hloc, hre] at hmul
  linarith

/-- Renaming the labels along a bijection that preserves the wires and the sites does not change
the price of a product of equality wires. -/
theorem price_relabel {I L L' : Type} [Fintype I] [Fintype L] [Fintype L']
    (loc : L → X.pt) (loc' : L' → X.pt) (p q : I → L) (p' q' : I → L')
    (h : Function.Bijective (Sum.elim p q)) (h' : Function.Bijective (Sum.elim p' q'))
    (hp : ∀ i, loc' (p' i) = loc (p i)) (hq : ∀ i, loc' (q' i) = loc (q i)) :
    X.price loc' (eqProduct p' q') = X.price loc (eqProduct p q) := by
  set e := Equiv.ofBijective _ h with he
  set e' := Equiv.ofBijective _ h' with he'
  have key := X.price_reindex (e'.symm.trans e) loc (eqProduct p q)
  rw [← key]
  have hsp : ∀ i, e.symm (p i) = Sum.inl i := fun i => by rw [Equiv.symm_apply_eq]; rfl
  have hsq : ∀ i, e.symm (q i) = Sum.inr i := fun i => by rw [Equiv.symm_apply_eq]; rfl
  congr 1
  · funext l
    obtain ⟨z, rfl⟩ := h'.2 l
    have hz : e'.symm (Sum.elim p' q' z) = z := Equiv.ofBijective_symm_apply_apply _ h' z
    rw [Equiv.trans_apply, hz]
    rcases z with i | i
    · exact hp i
    · exact hq i
  · funext β
    simp only [eqProduct, Equiv.symm_trans_apply, Equiv.symm_symm, hsp, hsq]
    rfl

/-- The prices of two blocks of wires on disjoint labels add. -/
theorem price_eqProduct_sum {L₁ L₂ I₁ I₂ : Type} [Fintype L₁] [Fintype L₂] [Fintype I₁]
    [Fintype I₂] (loc₁ : L₁ → X.pt) (loc₂ : L₂ → X.pt) (p₁ q₁ : I₁ → L₁) (p₂ q₂ : I₂ → L₂) :
    X.price (Sum.elim loc₁ loc₂) (eqProduct (Sum.map p₁ p₂) (Sum.map q₁ q₂)) =
      X.price loc₁ (eqProduct p₁ q₁) + X.price loc₂ (eqProduct p₂ q₂) := by
  rw [eqProduct_sum]
  exact X.price_mul loc₁ loc₂ _ _ (eqProduct_ne_zero p₁ q₁) (eqProduct_ne_zero p₂ q₂)

/-- Splitting the wires `I₁ ⊕ I₂` into two blocks in standard position. -/
theorem price_split {I₁ I₂ L : Type} [Fintype I₁] [Fintype I₂] [Fintype L] (loc : L → X.pt)
    (p q : I₁ ⊕ I₂ → L) (h : Function.Bijective (Sum.elim p q)) :
    X.price loc (eqProduct p q) =
      X.price (Sum.elim (fun i => loc (p (Sum.inl i))) (fun i => loc (q (Sum.inl i))))
          (eqProduct (Sum.inl : I₁ → I₁ ⊕ I₁) Sum.inr) +
        X.price (Sum.elim (fun i => loc (p (Sum.inr i))) (fun i => loc (q (Sum.inr i))))
          (eqProduct (Sum.inl : I₂ → I₂ ⊕ I₂) Sum.inr) := by
  rw [← price_eqProduct_sum]
  exact (price_relabel X loc _ p q _ _ h (bijective_split I₁ I₂)
    (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)).symm

/-- One wire: its price is the distance between the sites of its ends. -/
theorem price_eqProduct_one {L : Type} [Fintype L] (loc : L → X.pt) (p q : Fin 1 → L)
    (h : Function.Bijective (Sum.elim p q)) :
    X.price loc (eqProduct p q) = X.dist (loc (p 0)) (loc (q 0)) := by
  have hw : Function.Bijective
      (Sum.elim (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2))) := by
    constructor
    · rintro (i | i) (j | j) hij
      · rw [Subsingleton.elim i j]
      · simp at hij
      · simp at hij
      · rw [Subsingleton.elim i j]
    · intro k
      fin_cases k
      · exact ⟨Sum.inl 0, rfl⟩
      · exact ⟨Sum.inr 0, rfl⟩
  rw [← price_relabel X loc ![loc (p 0), loc (q 0)] p q _ _ h hw
    (fun i => by rw [Subsingleton.elim i 0]; rfl) (fun i => by rw [Subsingleton.elim i 0]; rfl)]
  have hT : eqProduct (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2)) =
      fun β => if β 0 = β 1 then (1 : ℚ) else 0 := by
    funext β; simp [eqProduct]
  rw [hT, X.price_wire]

/-- The price of `n` wires on `Fin n`, by induction on `n`. -/
theorem price_eqProduct_fin : ∀ (n : ℕ) {L : Type} [Fintype L] (loc : L → X.pt)
    (p q : Fin n → L), Function.Bijective (Sum.elim p q) →
      X.price loc (eqProduct p q) = ∑ i, X.dist (loc (p i)) (loc (q i))
  | 0, L, _, loc, p, q, h => by
    have : IsEmpty L := ⟨fun l => by
      obtain ⟨z, -⟩ := h.2 l
      rcases z with i | i <;> exact i.elim0⟩
    have hT : eqProduct p q = fun _ => 1 := funext fun β => by simp [eqProduct]
    rw [hT, price_empty]
    simp
  | n + 1, L, _, loc, p, q, h => by
    rw [eqProduct_comp (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) p q,
      price_split X loc _ _ (bijective_comp h _),
      price_eqProduct_fin n _ _ _ (bijective_inl_inr _),
      price_eqProduct_one X _ _ _ (bijective_inl_inr _),
      ← Equiv.sum_comp (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
        (fun j => X.dist (loc (p j)) (loc (q j))),
      Fintype.sum_sum_type, Fin.sum_univ_one]
    rfl

/-- **The price of a product of equality wires.** If every label is an end of exactly one wire,
the product `⊗_i EQ(p i, q i)` of equality wires has price `∑_i d(loc (p i), loc (q i))`. -/
theorem price_eqProduct {I L : Type} [Fintype I] [Fintype L] (loc : L → X.pt) (p q : I → L)
    (h : Function.Bijective (Sum.elim p q)) :
    X.price loc (eqProduct p q) = ∑ i, X.dist (loc (p i)) (loc (q i)) := by
  rw [eqProduct_comp (Fintype.equivFin I).symm p q,
    price_eqProduct_fin X _ loc _ _ (bijective_comp h _)]
  exact Equiv.sum_comp (Fintype.equivFin I).symm (fun i => X.dist (loc (p i)) (loc (q i)))

/-! ## The shift tensor -/

/-- For `s ∈ ℤ/n`, every label of `Fin n ⊕ Fin n` is an end of exactly one of the wires
`(inl j, inr (j + s))`. -/
theorem bijective_shift {n : ℕ} (s : Fin n) :
    Function.Bijective (Sum.elim (fun j : Fin n => (Sum.inl j : Fin n ⊕ Fin n))
      (fun j => Sum.inr (j + s))) := by
  have : NeZero n := NeZero.of_pos s.pos
  have : Sum.elim (fun j : Fin n => (Sum.inl j : Fin n ⊕ Fin n)) (fun j => Sum.inr (j + s)) =
      ⇑(Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.addRight s)) := by
    funext z; rcases z with j | j <;> rfl
  rw [this]
  exact Equiv.bijective _

/-- The shift tensor `∑_w e_w ⊗ e_{shift_s(w)}` is the product of the `n` equality wires
`EQ(inl j, inr (j + s))`, i.e. `EQ(a_j, t_{j+s})`. -/
theorem shiftTensor_eq_eqProduct {n : ℕ} (s : Fin n) :
    shiftTensor s = eqProduct (fun j : Fin n => (Sum.inl j : Fin n ⊕ Fin n))
      (fun j => Sum.inr (j + s)) := by
  have : NeZero n := NeZero.of_pos s.pos
  funext β
  simp only [shiftTensor, eqProduct]
  rw [Finset.sum_eq_single (fun j => β (Sum.inl j)) (fun w _ hw => by simp [Ne.symm hw])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, one_mul]
  rw [Finset.prod_boole]
  have hiff : ((fun k => β (Sum.inr k)) = shiftVec s (fun j => β (Sum.inl j))) ↔
      ∀ j ∈ (univ : Finset (Fin n)), β (Sum.inl j) = β (Sum.inr (j + s)) := by
    constructor
    · intro hfun j _
      have h1 := congrFun hfun (j + s)
      simp only [shiftVec, add_sub_cancel_right] at h1
      exact h1.symm
    · intro hall
      funext k
      have h1 := hall (k - s) (Finset.mem_univ _)
      simp only [sub_add_cancel] at h1
      exact h1.symm
  by_cases hc : ∀ j ∈ (univ : Finset (Fin n)), β (Sum.inl j) = β (Sum.inr (j + s))
  · rw [ite_eq_left hc, ite_eq_left (hiff.2 hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.1 h))]

/-! ## The least power of two -/

/-- `P₀ ≤ pow2Ceil P₀`. -/
theorem le_pow2Ceil (P₀ : ℕ) : P₀ ≤ pow2Ceil P₀ := Nat.le_pow_clog (by norm_num) P₀

/-- `pow2Ceil P₀ ≤ 2 P₀` for `P₀ ≥ 1`. -/
theorem pow2Ceil_le_two_mul {P₀ : ℕ} (h : 1 ≤ P₀) : pow2Ceil P₀ ≤ 2 * P₀ := by
  unfold pow2Ceil
  rcases Nat.lt_or_ge 1 P₀ with h1 | h1
  · have h3 : 0 < Nat.clog 2 P₀ := Nat.clog_pos (by norm_num) h1
    have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
    have h4 : 2 ^ Nat.clog 2 P₀ = 2 * 2 ^ (Nat.clog 2 P₀).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h3]
    calc 2 ^ Nat.clog 2 P₀ = 2 * 2 ^ (Nat.clog 2 P₀).pred := h4
      _ ≤ 2 * P₀ := Nat.mul_le_mul_left 2 h2.le
  · obtain rfl : P₀ = 1 := by omega
    simp [Nat.clog_one_right]

/-- `1 ≤ pow2Ceil P₀`. -/
theorem one_le_pow2Ceil (P₀ : ℕ) : 1 ≤ pow2Ceil P₀ := Nat.one_le_two_pow

end NetPrice

end EpRigidity
