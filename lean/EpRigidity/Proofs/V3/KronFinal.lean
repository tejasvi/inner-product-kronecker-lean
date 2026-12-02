import EpRigidity.Proofs.V3.KronSlot

/-!
# Corollary 5.11, part 3: counting the fibers and the assembly

* `slot_sum_le`: the fiber sizes of one slot sum to at most `C₀ q^k (1+k)^β`;
* `V3_kron_holds`: each factor is `L S U` (`exists_LSU`), `L` and `U` are ordered products of
  `q²` elementary slots in a common pattern, `S` has at most one nonzero entry per row, and the
  mixed-product rule turns the Kronecker product into a product of `2q²` slot products and one
  free factor.
-/

open Matrix

namespace EpRigidity

variable {K : Type*} [Field K] [DecidableEq K]

section Count

variable {q k : ℕ}

/-- The weight of a fiber coordinate. -/
noncomputable def slotW (a b : Fin q) (c : Fin k → K) (ℓ : Fin k) : Option (Fin q) → ℝ
  | none => if c ℓ ≠ 0 then 2 else 0
  | some u => if c ℓ ≠ 0 ∧ (u = a ∨ u = b) then 0 else 1

theorem slotW_nonneg (a b : Fin q) (c : Fin k → K) (ℓ : Fin k) (o : Option (Fin q)) :
    0 ≤ slotW a b c ℓ o := by
  cases o <;> simp only [slotW] <;> split_ifs <;> norm_num

theorem sum_slotW {a b : Fin q} (hab : a ≠ b) (c : Fin k → K) (ℓ : Fin k) :
    ∑ o, slotW a b c ℓ o = q := by
  classical
  rw [Fintype.sum_option]
  simp only [slotW]
  by_cases hc : c ℓ = 0
  · simp [hc]
  · simp only [hc, ne_eq, not_false_eq_true, true_and, if_true]
    have : ∑ u : Fin q, (if u = a ∨ u = b then (0 : ℝ) else 1) = q - 2 := by
      have h1 : ∑ u : Fin q, (if u = a ∨ u = b then (0 : ℝ) else 1) =
          ∑ u : Fin q, (1 : ℝ) - ∑ u : Fin q, (if u = a ∨ u = b then (1 : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
      rw [h1, Finset.sum_boole]
      have h2 : (Finset.univ.filter fun u : Fin q => u = a ∨ u = b) = {a, b} := by
        ext u; simp
      rw [h2, Finset.card_pair hab]
      simp
    rw [this]; ring

/-- On a nonempty fiber, the weight is `2` at the free coordinates and `1` elsewhere. -/
theorem prod_slotW_fiber {a b : Fin q} (c : Fin k → K) (t : Fin k → Fin q) :
    ∏ ℓ, slotW a b c ℓ (slotKey a b c t ℓ) =
      2 ^ Fintype.card {ℓ // slotKey a b c t ℓ = none} := by
  classical
  have h : ∀ ℓ, slotW a b c ℓ (slotKey a b c t ℓ) =
      if slotKey a b c t ℓ = none then 2 else 1 := by
    intro ℓ
    simp only [slotKey]
    split_ifs with h1 <;> simp_all [slotW]
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Fintype.card_subtype]

open Classical in
/-- **The fibers of a slot cost at most `C₀ q^k (1+k)^β` in total.** -/
theorem slot_sum_le {a b : Fin q} (hab : a ≠ b) (c : Fin k → K) (sZ : ℕ → ℕ) {C₀ β : ℝ}
    (hC₀ : 0 ≤ C₀) (hβ : 0 ≤ β) (hZ : ∀ n, (sZ n : ℝ) ≤ C₀ * 2 ^ n * (1 + n : ℝ) ^ β) :
    ((∑ y : (Fin k → Option (Fin q)),
      (if Nonempty {t // slotKey a b c t = y} then sZ (Fintype.card {ℓ // y ℓ = none}) else 0) :
        ℕ) : ℝ) ≤ C₀ * q ^ k * (1 + k : ℝ) ^ β := by
  classical
  rw [Nat.cast_sum]
  have hterm : ∀ y : Fin k → Option (Fin q),
      ((if Nonempty {t // slotKey a b c t = y} then sZ (Fintype.card {ℓ // y ℓ = none})
        else 0 : ℕ) : ℝ) ≤ C₀ * (1 + k : ℝ) ^ β * ∏ ℓ, slotW a b c ℓ (y ℓ) := by
    intro y
    split_ifs with hne
    · obtain ⟨⟨t, rfl⟩⟩ := hne
      rw [prod_slotW_fiber]
      set n := Fintype.card {ℓ // slotKey a b c t ℓ = none}
      have hn : n ≤ k := by
        have := Fintype.card_subtype_le (fun ℓ => slotKey a b c t ℓ = none)
        simpa using this
      have h1 : (1 + n : ℝ) ^ β ≤ (1 + k : ℝ) ^ β :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_left hn 1) hβ
      calc (sZ n : ℝ) ≤ C₀ * 2 ^ n * (1 + n : ℝ) ^ β := hZ n
        _ ≤ C₀ * 2 ^ n * (1 + k : ℝ) ^ β := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C₀ * (1 + k : ℝ) ^ β * 2 ^ n := by ring
    · push_cast
      have := Finset.prod_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) => slotW_nonneg a b c ℓ (y ℓ)
      positivity
  calc ∑ y : (Fin k → Option (Fin q)), ((if Nonempty {t // slotKey a b c t = y} then
        sZ (Fintype.card {ℓ // y ℓ = none}) else 0 : ℕ) : ℝ)
      ≤ ∑ y : (Fin k → Option (Fin q)), C₀ * (1 + k : ℝ) ^ β * ∏ ℓ, slotW a b c ℓ (y ℓ) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = C₀ * (1 + k : ℝ) ^ β * ∏ ℓ, ∑ o, slotW a b c ℓ o := by
        rw [← Finset.mul_sum, ← Finset.sum_prod_piFinset, Fintype.piFinset_univ]
    _ = C₀ * q ^ k * (1 + k : ℝ) ^ β := by
        simp_rw [sum_slotW hab c]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

end Count

section Assembly

theorem nnzV_le_one_of_eq {q : ℕ} (w : Fin q → K) (h : ∀ y y', w y ≠ 0 → w y' ≠ 0 → y = y') :
    nnzV w ≤ 1 := by
  rw [nnzV_eq_card, Fintype.card_le_one_iff]
  rintro ⟨y, hy⟩ ⟨y', hy'⟩
  exact Subtype.ext (h y y' hy hy')

theorem slotPos_length (q : ℕ) : (slotPos q).length = q * q := by
  simp [slotPos, List.length_flatMap]

theorem list_sum_le {β : Type*} (l : List β) (f : β → ℕ) {B : ℝ} (hf : ∀ t, (f t : ℝ) ≤ B) :
    (((l.map f).sum : ℕ) : ℝ) ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := hf t
    nlinarith

end Assembly

/-- **Corollary 5.11 holds.** -/
theorem V3_kron_holds : V3_kron := by
  intro hF6 q hq ε hε
  obtain ⟨C₀, hC₀⟩ := hF6 (1 / 2 + ε) (by linarith)
  set C₀' := max C₀ 0 with hC₀'
  refine ⟨2 * (q * q : ℕ) * C₀', fun K _ k M => ?_⟩
  classical
  have hβ : (0 : ℝ) ≤ 1 / 2 + ε := by linarith
  -- circuits for `Z_n` over `K`
  have hZex : ∀ n : ℕ, ∃ s : ℕ, (s : ℝ) ≤ C₀' * 2 ^ n * (1 + n : ℝ) ^ (1 / 2 + ε) ∧
      HasBinCircuit K (zetaMat K n) s := by
    intro n
    obtain ⟨s, hs, hc⟩ := hC₀ K n
    refine ⟨s, le_trans hs ?_, hc⟩
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (by positivity)
  choose sZ hsZ hcZ using hZex
  -- one slot
  have hslot : ∀ (a b : Fin q) (c : Fin k → K), ∃ s : ℕ,
      (s : ℝ) ≤ C₀' * q ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) ∧
      HasBinCircuit K (kronProdQ fun ℓ => elemM a b (c ℓ)) s := by
    intro a b c
    by_cases hab : a = b
    · subst hab
      refine ⟨0, by push_cast; positivity, hasBinCircuit_kronProdQ_rows _ fun ℓ x => ?_⟩
      refine nnzV_le_one_of_eq _ fun y y' h1 h2 => ?_
      have e : ∀ z, elemM a a (c ℓ) x z ≠ 0 → z = x := by
        intro z hz
        by_contra hzx
        apply hz
        simp only [elemM, Matrix.of_apply, if_neg (Ne.symm hzx), zero_add]
        rw [if_neg]
        rintro ⟨rfl, rfl⟩
        exact hzx rfl
      exact (e y h1).trans (e y' h2).symm
    · exact ⟨_, slot_sum_le hab c sZ (le_max_right _ _) hβ hsZ, hasBinCircuit_slot_fibers hab c sZ hcZ⟩
  choose sl hsl hcl using hslot
  -- `L S U` for every factor
  choose L S U hL hS hU hM using fun ℓ => exists_LSU (M ℓ)
  have hdecomp : kronProdQ M =
      ((slotPos q).map fun t => kronProdQ fun ℓ => elemM t.1 t.2 (lowCoef (L ℓ) t)).prod *
        kronProdQ S *
      ((slotPos q).reverse.map fun t => kronProdQ fun ℓ => elemM t.2 t.1 (lowCoef (U ℓ)ᵀ t)).prod := by
    rw [← kronProdQ_list_prod (slotPos q), ← kronProdQ_list_prod (slotPos q).reverse,
      kronProdQ_mul, kronProdQ_mul]
    congr 1
    funext ℓ
    rw [hM ℓ, ← lowerUni_eq_slotProd _ (hL ℓ), ← upperUni_eq_slotProd _ (hU ℓ)]
  have h1 := hasBinCircuit_list_prod (slotPos q)
    (fun t => kronProdQ fun ℓ => elemM t.1 t.2 (lowCoef (L ℓ) t))
    (fun t => sl t.1 t.2 fun ℓ => lowCoef (L ℓ) t) fun t => hcl _ _ _
  have h2 : HasBinCircuit K (kronProdQ S) 0 := by
    refine hasBinCircuit_kronProdQ_rows S fun ℓ x => nnzV_le_one_of_eq _ fun y y' h1 h2 => ?_
    exact (hS ℓ x y x y' h1 h2).mp rfl
  have h3 := hasBinCircuit_list_prod (slotPos q).reverse
    (fun t => kronProdQ fun ℓ => elemM t.2 t.1 (lowCoef (U ℓ)ᵀ t))
    (fun t => sl t.2 t.1 fun ℓ => lowCoef (U ℓ)ᵀ t) fun t => hcl _ _ _
  rw [hdecomp]
  refine ⟨_, ?_, (h1.mul h2).mul h3⟩
  -- the bound
  set B := C₀' * q ^ k * (1 + k : ℝ) ^ (1 / 2 + ε)
  have hb1 := list_sum_le (slotPos q) (fun t => sl t.1 t.2 fun ℓ => lowCoef (L ℓ) t)
    (B := B) fun t => hsl _ _ _
  have hb3 := list_sum_le (slotPos q).reverse (fun t => sl t.2 t.1 fun ℓ => lowCoef (U ℓ)ᵀ t)
    (B := B) fun t => hsl _ _ _
  rw [List.length_reverse, slotPos_length] at hb3
  rw [slotPos_length] at hb1
  push_cast at hb1 hb3 ⊢
  have : (2 : ℝ) * (q * q) * C₀' * q ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) = 2 * ((q * q) * B) := by
    simp only [B]; ring
  rw [this]
  linarith

end EpRigidity
