import EpRigidity.Conn.Bridge
import EpRigidity.BSV.LocalCircuits

/-!
# Theorem 6.14 without the circuit premise: the circuits of Appendix B are built

`stdC M hk c₁ n`: the circuits of Appendix B (`stdCircuits`) for the input `1^n` and `ℓ = n + c₁`.

`hyp_circuits_std`: they satisfy the premise `hyp_circuits`: they compute `TIME` and `MEM_i`
(`stdCircuits_compute`), and have at most `(n + 2)^d` gates in total, where
`d = stdK M c₁ + 3` (`circSize_stdC_le`).

`bsv_of_verifier`, `enp_thm_of_verifier`: `enp_hyp_bsv` and Theorem 6.14 from `hyp_verifier` (the
conclusion of Lemma B.5), `hyp_formula` for these circuits, and the algorithmic premises.

**Scope.** Lemma B.5 is still a premise (`hyp_verifier`), and so is `hyp_formula`. The efficient
computability of `φ_{1^n}` is not formalized, and no formal premise states it. Since `phiB1` numbers
gates and clauses by `Fintype.equivFin`, the formula fixed by `hyp_formula` is not even known to be
computable. Efficiency enters Theorem 6.14 only through the informal reading of `enp_hyp_check` and
`enp_hyp_hierarchy`.
-/

noncomputable section

namespace EpRigidity.Conn

open Filter EpRigidity.ENP EpRigidity.BSV

variable {k : ℕ}

/-- The circuits of Appendix B for the input `1^n` and `ℓ = n + c₁`. -/
def stdC (M : TM k) (hk : 0 < k) (c₁ n : ℕ) :
    Fin (k + 1) → Circuit (RecIdx M (n + c₁) ⊕ RecIdx M (n + c₁)) :=
  stdCircuits M hk (fun _ : Fin n => true)

/-- The constant of the size bound of `stdC`. -/
def stdK (M : TM k) (c₁ : ℕ) : ℕ :=
  (8 * Fintype.card (M.Q × (Fin k → M.Γ)) * (k + 1) + 27 * (k + 1) + 6 * k * (k + 1)) *
      (13 * (c₁ + Fintype.card M.Q + Fintype.card M.Γ + 3) ^ 2) +
    24 * k * (13 * (c₁ + Fintype.card M.Q + Fintype.card M.Γ + 3) ^ 2) +
    (2 * Fintype.card (M.Q × (Fin k → M.Γ)) + 2 + 2 * k)

theorem le_pow_of_le_mul_cube {K m Y : ℕ} (hY : 2 ≤ Y) (h : m ≤ K * Y ^ 3) :
    m ≤ Y ^ (K + 3) := by
  have h1 : K < 2 ^ K := Nat.lt_two_pow_self
  have h2 : 2 ^ K ≤ Y ^ K := Nat.pow_le_pow_left hY K
  calc m ≤ K * Y ^ 3 := h
    _ ≤ Y ^ K * Y ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = Y ^ (K + 3) := (pow_add Y K 3).symm

/-- **The size of the circuits**: at most `stdK M c₁ · (n + 2)³` gates. -/
theorem circSize_stdC_le (M : TM k) (hk : 0 < k) (c₁ n : ℕ) :
    circSize (stdC M hk c₁ n) ≤ stdK M c₁ * (n + 2) ^ 3 := by
  have h := circSize_stdCircuits_le (ℓ := n + c₁) M hk (fun _ : Fin n => true)
  have hb : Bsz M (n + c₁) = 12 * (n + c₁ + Fintype.card M.Q + Fintype.card M.Γ + 3) ^ 2 := rfl
  show circSize (stdCircuits (ℓ := n + c₁) M hk (fun _ : Fin n => true)) ≤ stdK M c₁ * (n + 2) ^ 3
  unfold stdK
  generalize circSize (stdCircuits (ℓ := n + c₁) M hk (fun _ : Fin n => true)) = S at h ⊢
  generalize Bsz M (n + c₁) = b at h hb
  generalize Fintype.card (M.Q × (Fin k → M.Γ)) = D at h ⊢
  generalize Fintype.card M.Q = q at hb ⊢
  generalize Fintype.card M.Γ = g at hb ⊢
  have h1 : n + c₁ + q + g + 3 ≤ (c₁ + q + g + 3) * (n + 2) := by nlinarith
  have h2 : (n + c₁ + q + g + 3) ^ 2 ≤ (c₁ + q + g + 3) ^ 2 * (n + 2) ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h1 2
  have h3 : 1 ≤ (c₁ + q + g + 3) ^ 2 * (n + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hβ : b + 1 ≤ 13 * (c₁ + q + g + 3) ^ 2 * (n + 2) ^ 2 := by rw [hb]; nlinarith
  have hY3 : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1Y : 0 < (n + 2) ^ 3 := by positivity
  have e : (2 * (D * (4 * ((k + 1) * (b + 1)) + 1) + 1) + 27 * ((k + 1) * (b + 1))) +
      k * (6 * ((k + 1) * (b + 1)) + 4 * (6 * ((n + 1) * (b + 1))) + 2) =
      (8 * D * (k + 1) + 27 * (k + 1) + 6 * k * (k + 1)) * (b + 1) +
        24 * k * ((n + 1) * (b + 1)) + (2 * D + 2 + 2 * k) := by ring
  calc S ≤ (8 * D * (k + 1) + 27 * (k + 1) + 6 * k * (k + 1)) * (b + 1) +
        24 * k * ((n + 1) * (b + 1)) + (2 * D + 2 + 2 * k) := h.trans (le_of_eq e)
    _ ≤ (8 * D * (k + 1) + 27 * (k + 1) + 6 * k * (k + 1)) *
          (13 * (c₁ + q + g + 3) ^ 2 * (n + 2) ^ 3) +
        24 * k * ((n + 2) * (13 * (c₁ + q + g + 3) ^ 2 * (n + 2) ^ 2)) +
        (2 * D + 2 + 2 * k) * (n + 2) ^ 3 :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (le_trans hβ (Nat.mul_le_mul_left _ hY3)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hβ)))
        (Nat.le_mul_of_pos_right _ h1Y)
    _ = _ := by ring

/-- **The circuits of Appendix B satisfy `hyp_circuits`.** -/
theorem hyp_circuits_std (M : TM k) (hk : 0 < k) (c₁ : ℕ) :
    hyp_circuits M hk c₁ (stdC M hk c₁) :=
  ⟨stdK M c₁ + 3, Filter.Eventually.of_forall fun n =>
    ⟨stdCircuits_compute M hk _, le_pow_of_le_mul_cube (by omega) (circSize_stdC_le M hk c₁ n)⟩⟩

/-- **`enp_hyp_bsv` from the verifier of Lemma B.5.** -/
theorem bsv_of_verifier (E : ENPData) (M : TM k) (hk : 0 < k) (c₁ : ℕ)
    (hver : hyp_verifier E M hk c₁) (hφ : hyp_formula E M c₁ (stdC M hk c₁)) :
    enp_hyp_bsv E :=
  bsv_of_machine E M hk c₁ (stdC M hk c₁) hver (hyp_circuits_std M hk c₁) hφ

/-- **Theorem 6.14** from the verifier of Lemma B.5 (`hyp_verifier`), the formulas of Theorem B.1
with the circuits of Appendix B (`hyp_formula`), and the algorithmic premises. -/
theorem enp_thm_of_verifier (E : ENPData) (M : TM k) (hk : 0 < k) (c₁ : ℕ)
    (hver : hyp_verifier E M hk c₁) (hφ : hyp_formula E M c₁ (stdC M hk c₁))
    (hinp : enp_hyp_input E) (hsp : enp_hyp_sumprod E) (hchk : enp_hyp_check E)
    (hhier : enp_hyp_hierarchy E)
    (wit : (n : ℕ) → BVec (E.φ n).ν → Bool)
    (hwit : ∀ n, (∃ Y, (E.φ n).Sat Y) → (E.φ n).Sat (wit n))
    (L : (m : ℕ) → BVec m → Bool)
    (hL : ∀ᶠ n in atTop, ∀ z, L (E.m n) ((E.pl n).place z) = wit n z)
    (ε : ℝ) (hε : ε < 1 / 8) :
    ∃ᶠ m : ℕ in atTop, ∀ s : ℕ, (s : ℝ) ≤ (2 : ℝ) ^ (ε * (m : ℝ)) →
      ¬ ExactSumThr m s (L m) ∧ ¬ SumEthr m s (L m) :=
  enp_thm_of_machine E M hk c₁ (stdC M hk c₁) hver (hyp_circuits_std M hk c₁) hφ hinp hsp hchk
    hhier wit hwit L hL ε hε

end EpRigidity.Conn

end
