import EpRigidity.ENP.Main
import EpRigidity.BSV.Size

/-!
# Theorem B.1 gives the premise `enp_hyp_bsv` of Theorem 6.14

`ofPForm`: a formula of Appendix B as a formula of Section 6.7 (the same fields, and the same
satisfiability).

The machine-level premises, for a `k`-tape machine `M`, a constant `c₁` and circuits `C n`:
* `hyp_verifier` (Lemma B.5): for large `n`, `1^n ∈ L₀` iff `M(1^n, y)` accepts for some
  `y ∈ {0,1}^T`, `T = 2^{n+c₁}`;
* `hyp_circuits`: for large `n`, `C n` computes `TIME` and `MEM_i` on bit strings for the input
  `1^n` and `ℓ = n + c₁`, and has at most `(n+2)^d` gates in total;
* `hyp_formula`: for large `n`, `φ_{1^n}` is the formula `phiB1` of `M` and `C n`.

`bsv_of_machine`: these premises give `enp_hyp_bsv`, with `c₂ = ell2Const M c₁ d`.

`enp_thm_of_machine`: Theorem 6.14 with `enp_hyp_bsv` replaced by these premises.

**Scope.** None of the three premises is proved here:
* `hyp_verifier` is the conclusion of Lemma B.5 (not formalized);
* `hyp_circuits` is the polynomial-size circuit claim of Appendix B ("Records"). `BridgeStd.lean`
  proves it for the circuits of `LocalCircuits.lean` (`hyp_circuits_std`);
* `hyp_formula` ties `φ_{1^n}` to the construction of Theorem B.1.

That `φ_{1^n}` can be computed efficiently is not formalized either. It enters Theorem 6.14 only
through the informal reading of `enp_hyp_check` and `enp_hyp_hierarchy`.
-/

namespace EpRigidity.Conn

open Filter EpRigidity.ENP EpRigidity.BSV

/-- A formula of Appendix B as a formula of Section 6.7. -/
def ofPForm (φ : PForm) : Formula := ⟨φ.ℓ₁, φ.ℓ₂, φ.S, φ.b⟩

theorem ofPForm_sat_iff (φ : PForm) : (∃ Y, (ofPForm φ).Sat Y) ↔ ∃ Y, φ.Sat Y := Iff.rfl

variable {k : ℕ}

/-- **The conclusion of Lemma B.5, as a premise** (the verifier for `L₀`; Lemma B.5 itself is not
formalized): for large `n`, `1^n ∈ L₀` iff `M(1^n, y)` accepts for some `y ∈ {0,1}^T`,
`T = 2^{n+c₁}`. -/
def hyp_verifier (E : ENPData) (M : TM k) (hk : 0 < k) (c₁ : ℕ) : Prop :=
  ∀ᶠ n in atTop,
    (E.L₀ n ↔ ∃ y : Fin (2 ^ (n + c₁)) → Bool, M.Accepts hk (fun _ : Fin n => true) y)

/-- **The circuits of the local checks**: for large `n`, `C n` computes `TIME` and `MEM_i` on bit
strings for the input `1^n` and `ℓ = n + c₁`, and has at most `(n+2)^d` gates in total. -/
def hyp_circuits (M : TM k) (hk : 0 < k) (c₁ : ℕ)
    (C : (n : ℕ) → Fin (k + 1) → Circuit (RecIdx M (n + c₁) ⊕ RecIdx M (n + c₁))) : Prop :=
  ∃ d : ℕ, ∀ᶠ n in atTop,
    CircuitsCompute (M := M) (ℓ := n + c₁) hk (fun _ : Fin n => true) (C n) ∧
      circSize (C n) ≤ (n + 2) ^ d

/-- **The formulas are those of Theorem B.1**: for large `n`, `φ_{1^n}` is `phiB1` of `M` and
`C n`. -/
def hyp_formula (E : ENPData) (M : TM k) (c₁ : ℕ)
    (C : (n : ℕ) → Fin (k + 1) → Circuit (RecIdx M (n + c₁) ⊕ RecIdx M (n + c₁))) : Prop :=
  ∀ᶠ n in atTop, ∃ h : 1 ≤ n + c₁, E.φ n = ofPForm (phiB1 h M (C n))

/-- **Theorem B.1 gives `enp_hyp_bsv`**: `ℓ₁ = n + c₁`, `ℓ₂ ≤ c₂ log₂ n + c₂`, and `φ_{1^n}` is
satisfiable iff `1^n ∈ L₀`. -/
theorem bsv_of_machine (E : ENPData) (M : TM k) (hk : 0 < k) (c₁ : ℕ)
    (C : (n : ℕ) → Fin (k + 1) → Circuit (RecIdx M (n + c₁) ⊕ RecIdx M (n + c₁)))
    (hver : hyp_verifier E M hk c₁) (hcirc : hyp_circuits M hk c₁ C)
    (hφ : hyp_formula E M c₁ C) : enp_hyp_bsv E := by
  obtain ⟨d, hcirc⟩ := hcirc
  refine ⟨c₁, ell2Const M c₁ d, ?_⟩
  filter_upwards [hver, hcirc, hφ] with n hv hcs hf
  obtain ⟨hC, hS⟩ := hcs
  obtain ⟨h, hE⟩ := hf
  rw [hE]
  refine ⟨rfl, ell2_le_log hS, ?_⟩
  exact (ofPForm_sat_iff _).trans ((theorem_B1 hk (fun _ => true) h hC).trans hv.symm)

/-- **Theorem 6.14** with the premise `enp_hyp_bsv` replaced by the machine-level premises. -/
theorem enp_thm_of_machine (E : ENPData) (M : TM k) (hk : 0 < k) (c₁ : ℕ)
    (C : (n : ℕ) → Fin (k + 1) → Circuit (RecIdx M (n + c₁) ⊕ RecIdx M (n + c₁)))
    (hver : hyp_verifier E M hk c₁) (hcirc : hyp_circuits M hk c₁ C)
    (hφ : hyp_formula E M c₁ C) (hinp : enp_hyp_input E) (hsp : enp_hyp_sumprod E)
    (hchk : enp_hyp_check E) (hhier : enp_hyp_hierarchy E)
    (wit : (n : ℕ) → BVec (E.φ n).ν → Bool)
    (hwit : ∀ n, (∃ Y, (E.φ n).Sat Y) → (E.φ n).Sat (wit n))
    (L : (m : ℕ) → BVec m → Bool)
    (hL : ∀ᶠ n in atTop, ∀ z, L (E.m n) ((E.pl n).place z) = wit n z)
    (ε : ℝ) (hε : ε < 1 / 8) :
    ∃ᶠ m : ℕ in atTop, ∀ s : ℕ, (s : ℝ) ≤ (2 : ℝ) ^ (ε * (m : ℝ)) →
      ¬ ExactSumThr m s (L m) ∧ ¬ SumEthr m s (L m) :=
  enp_thm_holds E (bsv_of_machine E M hk c₁ C hver hcirc hφ) hinp hsp hchk hhier wit hwit L hL
    ε hε

end EpRigidity.Conn
