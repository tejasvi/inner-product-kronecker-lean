import EpRigidity.ENP.Model

/-!
# Paper I §6.7: the tests (a) and (b), the restricted gates, and the restriction of circuits

* `testA_sumProd`: `testA D SP = ∑_z J(z)² (j₀ − J(z))²`, and `sum_testA_eq_zero_iff`: this is `0`
  iff `J(z) ∈ {0, j₀}` for every `z` (test (a): `Y = J/j₀` is Boolean).
* `restrictV_val`, `restrictV_bdd`: `g(V_i(ξ, η))` is the threshold gate `restrictV` of `ξ`, whose
  weights and threshold are at most `(ν + 1) B` when those of `g` are at most `B`.
* `testB_sumProd`: `testB D SP = ∑_η ∑_ξ u₀ u₁ u₂` (with `u_i` scaled by `j₀`), and
  `testB_eq_zero_iff`: if `J(z) ∈ {0, j₀}` everywhere and `j₀ ≠ 0`, this is `0` iff the Boolean
  assignment `[J = j₀]` satisfies `φ` (test (b)).
* `Gate1.restrict`, `exactSumThr_restrict`: fixing the input bits outside a placed label turns an
  exact SUM∘THR circuit into one on the label with the same number of gates.
-/

open Finset

namespace EpRigidity.ENP

/-! ### Sum-Products of short lists -/

section SumProd

variable {h : ℕ}

theorem sumProd_two (g₁ g₂ : IGate h) : sumProd [g₁, g₂] = ∑ z, g₁.val z * g₂.val z := by
  simp [sumProd]

theorem sumProd_three (g₁ g₂ g₃ : IGate h) :
    sumProd [g₁, g₂, g₃] = ∑ z, g₁.val z * g₂.val z * g₃.val z := by
  simp [sumProd, mul_assoc]

theorem sumProd_four (g₁ g₂ g₃ g₄ : IGate h) :
    sumProd [g₁, g₂, g₃, g₄] = ∑ z, g₁.val z * g₂.val z * g₃.val z * g₄.val z := by
  simp [sumProd, mul_assoc]

end SumProd

/-! ### Powers of sums as iterated sums -/

section Powers

variable {ι : Type*} [Fintype ι]

theorem sum_pow_two (a : ι → ℤ) : (∑ i, a i) ^ 2 = ∑ i₁, ∑ i₂, a i₁ * a i₂ := by
  rw [sq, Finset.sum_mul_sum]

theorem sum_pow_three (a : ι → ℤ) :
    (∑ i, a i) ^ 3 = ∑ i₁, ∑ i₂, ∑ i₃, a i₁ * a i₂ * a i₃ := by
  rw [pow_succ, sum_pow_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Finset.mul_sum]

theorem sum_pow_four (a : ι → ℤ) :
    (∑ i, a i) ^ 4 = ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, a i₁ * a i₂ * a i₃ * a i₄ := by
  rw [pow_succ, sum_pow_three, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₃ _ => ?_
  rw [Finset.mul_sum]

end Powers

/-! ### Test (a) -/

namespace Desc

variable {h : ℕ}

theorem sum_swap2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℤ) :
    ∑ z, ∑ a, ∑ b, F a b z = ∑ a, ∑ b, ∑ z, F a b z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

theorem sum_swap3 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℤ) :
    ∑ z, ∑ a, ∑ b, ∑ c, F a b c z = ∑ a, ∑ b, ∑ c, ∑ z, F a b c z := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => sum_swap2 (fun b c z => F a b c z)

theorem sum_swap4 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (F : α → β → γ → δ → ε → ℤ) :
    ∑ z, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d z = ∑ a, ∑ b, ∑ c, ∑ d, ∑ z, F a b c d z := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => sum_swap3 (fun b c d z => F a b c d z)

theorem sum_J_two (D : Desc h) :
    ∑ t₁, ∑ t₂, D.j t₁ * D.j t₂ * sumProd [D.g t₁, D.g t₂] = ∑ z, (D.J z) ^ 2 := by
  simp only [sumProd_two, Finset.mul_sum, J, sum_pow_two]
  conv_rhs => rw [sum_swap2]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
    Finset.sum_congr rfl fun z _ => ?_
  ring

theorem sum_J_three (D : Desc h) :
    ∑ t₁, ∑ t₂, ∑ t₃, D.j t₁ * D.j t₂ * D.j t₃ * sumProd [D.g t₁, D.g t₂, D.g t₃] =
      ∑ z, (D.J z) ^ 3 := by
  simp only [sumProd_three, Finset.mul_sum, J, sum_pow_three]
  conv_rhs => rw [sum_swap3]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
    Finset.sum_congr rfl fun t₃ _ => Finset.sum_congr rfl fun z _ => ?_
  ring

theorem sum_J_four (D : Desc h) :
    ∑ t₁, ∑ t₂, ∑ t₃, ∑ t₄,
        D.j t₁ * D.j t₂ * D.j t₃ * D.j t₄ * sumProd [D.g t₁, D.g t₂, D.g t₃, D.g t₄] =
      ∑ z, (D.J z) ^ 4 := by
  simp only [sumProd_four, Finset.mul_sum, J, sum_pow_four]
  conv_rhs => rw [sum_swap4]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
    Finset.sum_congr rfl fun t₃ _ => Finset.sum_congr rfl fun t₄ _ =>
      Finset.sum_congr rfl fun z _ => ?_
  ring

/-- `testA` with the true Sum-Products is `∑_z J² (j₀ − J)²`, i.e. `j₀⁴ ∑_z Y² (1 − Y)²`. -/
theorem testA_sumProd (D : Desc h) :
    D.testA sumProd = ∑ z, (D.J z) ^ 2 * (D.j₀ - D.J z) ^ 2 := by
  have hexp : ∀ z, (D.J z) ^ 2 * (D.j₀ - D.J z) ^ 2 =
      D.j₀ ^ 2 * (D.J z) ^ 2 - 2 * D.j₀ * (D.J z) ^ 3 + (D.J z) ^ 4 := fun z => by ring
  rw [testA, sum_J_two, sum_J_three, sum_J_four]
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Test (a): `∑_z J² (j₀ − J)² = 0` iff `J(z) ∈ {0, j₀}` for every `z`. -/
theorem sum_testA_eq_zero_iff (D : Desc h) :
    ∑ z, (D.J z) ^ 2 * (D.j₀ - D.J z) ^ 2 = 0 ↔ ∀ z, D.J z = 0 ∨ D.J z = D.j₀ := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun z _ => by positivity)]
  refine ⟨fun hz z => ?_, fun hz z _ => ?_⟩
  · have := hz z (Finset.mem_univ z)
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.mp h1)
    · exact Or.inr (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)).symm
  · rcases hz z with h1 | h1
    · simp [h1]
    · simp [h1]

end Desc

/-! ### The restricted gates of test (b) -/

namespace IGate

variable (φ : Formula)

theorem bitZ_xor (a c : Bool) :
    (if xor a c then (1 : ℤ) else 0) = (if c then 1 else 0) + (if c then -1 else 1) * (if a then 1 else 0) := by
  cases a <;> cases c <;> simp

/-- `w · V_i(ξ, η) = w' · ξ + w · V_i(0, η)`. -/
theorem restrictV_sum (g : IGate φ.ν) (i : Fin 3) (η : BVec φ.ℓ₂) (ξ : BVec φ.ℓ₁) :
    ∑ k, g.w k * bitZ (φ.var i ξ η) k =
      (∑ k, (g.restrictV φ i η).w k * bitZ ξ k) +
        ∑ k, g.w k * bitZ (φ.var i (fun _ => false) η) k := by
  simp only [Fin.sum_univ_add, Formula.var, Fin.append_left, Fin.append_right, bitZ, restrictV]
  rw [← add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hc : φ.S i η (Fin.castAdd φ.ℓ₂ k) <;> cases hx : ξ k <;> simp

/-- `g(V_i(ξ, η))` as a threshold gate of `ξ`. -/
theorem restrictV_val (g : IGate φ.ν) (i : Fin 3) (η : BVec φ.ℓ₂) (ξ : BVec φ.ℓ₁) :
    (g.restrictV φ i η).val ξ = g.val (φ.var i ξ η) := by
  have hθ : (g.restrictV φ i η).θ = g.θ - ∑ k, g.w k * bitZ (φ.var i (fun _ => false) η) k := rfl
  have hiff : (g.restrictV φ i η).θ ≤ ∑ k, (g.restrictV φ i η).w k * bitZ ξ k ↔
      g.θ ≤ ∑ k, g.w k * bitZ (φ.var i ξ η) k := by
    rw [hθ, restrictV_sum φ g i η ξ, sub_le_iff_le_add]
  unfold val
  by_cases hc : g.θ ≤ ∑ k, g.w k * bitZ (φ.var i ξ η) k
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc (hiff.mp h')), ite_eq_right hc]

theorem abs_bitZ_le {k : ℕ} (z : BVec k) (i : Fin k) : |bitZ z i| ≤ 1 := by
  unfold bitZ; split_ifs <;> simp

/-- The weights and threshold of the restricted gate are at most `(ν + 1) B`. -/
theorem restrictV_bdd {g : IGate φ.ν} {B : ℤ} (hg : g.Bdd B) (i : Fin 3) (η : BVec φ.ℓ₂) :
    (g.restrictV φ i η).Bdd ((φ.ν + 1) * B) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) hg.2
  refine ⟨fun k => ?_, ?_⟩
  · have hk : |(g.restrictV φ i η).w k| = |g.w (Fin.castAdd φ.ℓ₂ k)| := by
      simp only [restrictV]; split_ifs <;> simp
    rw [hk]
    calc |g.w (Fin.castAdd φ.ℓ₂ k)| ≤ B := hg.1 _
      _ = 1 * B := (one_mul B).symm
      _ ≤ (φ.ν + 1) * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          have : (0 : ℤ) ≤ φ.ν := Int.natCast_nonneg _
          linarith
  · simp only [restrictV]
    have hsum : |∑ k, g.w k * bitZ (φ.var i (fun _ => false) η) k| ≤ φ.ν * B := by
      calc |∑ k, g.w k * bitZ (φ.var i (fun _ => false) η) k|
          ≤ ∑ k, |g.w k * bitZ (φ.var i (fun _ => false) η) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin φ.ν, B := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            calc |g.w k| * |bitZ (φ.var i (fun _ => false) η) k| ≤ B * 1 :=
                  mul_le_mul (hg.1 k) (abs_bitZ_le _ _) (abs_nonneg _) hB
              _ = B := mul_one B
        _ = φ.ν * B := by simp
    calc |g.θ - ∑ k, g.w k * bitZ (φ.var i (fun _ => false) η) k|
        ≤ |g.θ| + |∑ k, g.w k * bitZ (φ.var i (fun _ => false) η) k| := abs_sub _ _
      _ ≤ B + φ.ν * B := add_le_add hg.2 hsum
      _ = (φ.ν + 1) * B := by ring

theorem one_val {h : ℕ} (z : BVec h) : (IGate.one : IGate h).val z = 1 := by
  simp [one, val]

end IGate

/-! ### Test (b) -/

namespace Desc

variable (φ : Formula)

/-- `j₀ u_i(ξ)` for the clauses `(ξ, η)`: `J(V_i)` if `b_i(η) = 1`, `j₀ − J(V_i)` if `b_i(η) = 0`. -/
def U (D : Desc φ.ν) (i : Fin 3) (ξ : BVec φ.ℓ₁) (η : BVec φ.ℓ₂) : ℤ :=
  if φ.b i η then D.J (φ.var i ξ η) else D.j₀ - D.J (φ.var i ξ η)

theorem U_eq_sum (D : Desc φ.ν) (i : Fin 3) (ξ : BVec φ.ℓ₁) (η : BVec φ.ℓ₂) :
    D.U φ i ξ η = ∑ o, D.litCoef (φ.b i η) o * (litGate φ D i η o).val ξ := by
  rw [Fintype.sum_option]
  simp only [litCoef, litGate, IGate.one_val, IGate.restrictV_val, U, J]
  cases φ.b i η
  · simp only [Bool.false_eq_true, ite_false, mul_one, neg_mul, Finset.sum_neg_distrib]
    ring
  · simp only [ite_true, zero_mul, zero_add]

theorem prod_three_sums {ι : Type*} [Fintype ι] (a b c : ι → ℤ) :
    (∑ o, a o) * (∑ o, b o) * (∑ o, c o) = ∑ o₁, ∑ o₂, ∑ o₃, a o₁ * b o₂ * c o₃ := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun o₂ _ => ?_
  rw [Finset.mul_sum]

/-- `testB` with the true Sum-Products is `∑_η ∑_ξ U₀ U₁ U₂`. -/
theorem testB_sumProd (D : Desc φ.ν) :
    D.testB φ sumProd = ∑ η, ∑ ξ, D.U φ 0 ξ η * D.U φ 1 ξ η * D.U φ 2 ξ η := by
  simp only [testB, sumProd_three, U_eq_sum, prod_three_sums]
  refine Finset.sum_congr rfl fun η _ => ?_
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o₃ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  ring

/-- The Boolean assignment `[J = j₀]`. -/
def Ybool {h : ℕ} (D : Desc h) (z : BVec h) : Bool := decide (D.J z = D.j₀)

/-- Under test (a) and `j₀ ≠ 0`: `U_i = j₀ [literal i is false]`. -/
theorem U_eq_of_bool (D : Desc φ.ν) (hD : ∀ z, D.J z = 0 ∨ D.J z = D.j₀) (hj : D.j₀ ≠ 0)
    (i : Fin 3) (ξ : BVec φ.ℓ₁) (η : BVec φ.ℓ₂) :
    D.U φ i ξ η = if φ.LitFalse (D.Ybool) i ξ η then D.j₀ else 0 := by
  have hlit : φ.LitFalse D.Ybool i ξ η ↔ (D.J (φ.var i ξ η) = D.j₀ ↔ φ.b i η = true) := by
    unfold Formula.LitFalse Ybool
    cases φ.b i η <;> by_cases h : D.J (φ.var i ξ η) = D.j₀ <;> simp [h]
  unfold U
  rcases hD (φ.var i ξ η) with h0 | h1
  · have hne : D.J (φ.var i ξ η) ≠ D.j₀ := by rw [h0]; exact fun h => hj h.symm
    cases hb : φ.b i η
    · have hl : φ.LitFalse D.Ybool i ξ η := hlit.mpr (by simp [hb, hne])
      rw [ite_eq_left hl]; simp [h0]
    · have hl : ¬ φ.LitFalse D.Ybool i ξ η := fun h => hne ((hlit.mp h).mpr hb)
      rw [ite_eq_right hl]; simp [h0]
  · cases hb : φ.b i η
    · have hl : ¬ φ.LitFalse D.Ybool i ξ η := fun h => by
        have h2 := (hlit.mp h).mp h1
        rw [hb] at h2
        exact Bool.false_ne_true h2
      rw [ite_eq_right hl]; simp [h1]
    · have hl : φ.LitFalse D.Ybool i ξ η := hlit.mpr (by simp [hb, h1])
      rw [ite_eq_left hl]; simp [h1]

/-- Test (b): under test (a) and `j₀ ≠ 0`, `∑_η ∑_ξ U₀ U₁ U₂ = 0` iff `[J = j₀]` satisfies `φ`. -/
theorem sum_testB_eq_zero_iff (D : Desc φ.ν) (hD : ∀ z, D.J z = 0 ∨ D.J z = D.j₀)
    (hj : D.j₀ ≠ 0) :
    ∑ η, ∑ ξ, D.U φ 0 ξ η * D.U φ 1 ξ η * D.U φ 2 ξ η = 0 ↔ φ.Sat D.Ybool := by
  classical
  have hterm : ∀ ξ η, D.U φ 0 ξ η * D.U φ 1 ξ η * D.U φ 2 ξ η =
      D.j₀ ^ 3 * (if ∀ i, φ.LitFalse D.Ybool i ξ η then 1 else 0) := by
    intro ξ η
    rw [U_eq_of_bool φ D hD hj 0, U_eq_of_bool φ D hD hj 1, U_eq_of_bool φ D hD hj 2]
    by_cases h0 : φ.LitFalse D.Ybool 0 ξ η <;> by_cases h1 : φ.LitFalse D.Ybool 1 ξ η <;>
      by_cases h2 : φ.LitFalse D.Ybool 2 ξ η
    all_goals
      first
      | (have hall : ∀ i, φ.LitFalse D.Ybool i ξ η := by
            intro i; fin_cases i <;> assumption
         simp [h0, h1, h2, hall]; ring)
      | (have hnot : ¬ ∀ i, φ.LitFalse D.Ybool i ξ η := by
            intro hall
            first | exact h0 (hall 0) | exact h1 (hall 1) | exact h2 (hall 2)
         simp [h0, h1, h2, hnot])
  simp only [hterm, ← Finset.mul_sum]
  rw [mul_eq_zero]
  have hj3 : D.j₀ ^ 3 ≠ 0 := pow_ne_zero 3 hj
  simp only [hj3, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun η _ => Finset.sum_nonneg fun ξ _ => by
    split_ifs <;> norm_num)]
  constructor
  · intro hz ξ η hall
    have h1 := hz η (Finset.mem_univ η)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun ξ _ => by split_ifs <;> norm_num)] at h1
    have h2 := h1 ξ (Finset.mem_univ ξ)
    simp [hall] at h2
  · intro hsat η _
    refine Finset.sum_eq_zero fun ξ _ => ?_
    simp [hsat ξ η]

end Desc

/-! ### Restricting circuits to a placed label -/

namespace Placement

variable {ν m : ℕ} (P : Placement ν m)

theorem place_pos (z : BVec ν) (j : Fin ν) : P.place z (P.pos j) = z j := by
  classical
  have h : ∃ j', P.pos j' = P.pos j := ⟨j, rfl⟩
  simp only [place, dite_eq_left h]
  rw [P.pos.injective h.choose_spec]

theorem place_not (z : BVec ν) (i : Fin m) (hi : ¬ ∃ j, P.pos j = i) : P.place z i = P.fix i := by
  classical
  simp only [place, dite_eq_right hi]

end Placement

namespace Gate1

variable {ν m : ℕ}

/-- The constant part `∑_{i ∉ pos} w_i fix_i` of `w · place(z)`. -/
noncomputable def fixPart (G : Gate1 m) (P : Placement ν m) : ℝ := by
  classical exact ∑ i, if ∃ j, P.pos j = i then 0 else G.w i * bit P.fix i

/-- The gate on the label: weights `w_{pos j}`, threshold `θ − fixPart`. -/
noncomputable def restrict (G : Gate1 m) (P : Placement ν m) : Gate1 ν where
  w j := G.w (P.pos j)
  θ := G.θ - G.fixPart P

theorem val_place (G : Gate1 m) (P : Placement ν m) (z : BVec ν) :
    G.val (P.place z) = (G.restrict P).val z + G.fixPart P := by
  classical
  unfold val fixPart restrict
  simp only
  -- split each term according to whether `i` is a position of the label
  have hsplit : ∀ i, G.w i * bit (P.place z) i =
      (if ∃ j, P.pos j = i then G.w i * bit (P.place z) i else 0) +
        (if ∃ j, P.pos j = i then 0 else G.w i * bit P.fix i) := by
    intro i
    by_cases hi : ∃ j, P.pos j = i
    · simp [hi]
    · have hp := P.place_not z i hi
      simp [hi, bit, hp]
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun i => ∃ j, P.pos j = i) = Finset.univ.map P.pos := by
    ext i; simp
  rw [hfilt, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bit, P.place_pos]

theorem thr_place (G : Gate1 m) (P : Placement ν m) (z : BVec ν) :
    G.thr (P.place z) = (G.restrict P).thr z := by
  classical
  unfold thr
  rw [val_place]
  have hθ : (G.restrict P).θ = G.θ - G.fixPart P := rfl
  rw [hθ]
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

end Gate1

/-- Fixing the bits outside a placed label keeps an exact SUM∘THR circuit with `s` gates. -/
theorem exactSumThr_restrict {ν m s : ℕ} {f : BVec m → Bool} (P : Placement ν m)
    (h : ExactSumThr m s f) : ExactSumThr ν s (fun z => f (P.place z)) := by
  obtain ⟨c₀, c, G, hG⟩ := h
  refine ⟨c₀, c, fun t => (G t).restrict P, fun z => ?_⟩
  rw [hG (P.place z)]
  simp only [Gate1.thr_place]

end EpRigidity.ENP
