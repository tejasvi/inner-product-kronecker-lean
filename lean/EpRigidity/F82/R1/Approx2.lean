import EpRigidity.F82.R1.Approx

/-!
# Random `𝔽_p` approximations of the gates on valid encodings (proof of Theorem 7.1)

Section 7, "Low rank over `𝔽_p`": "By [Williams, Lemma 6.1], each bottom gate has a random `𝔽_p`-matrix with
`0/1` entries, pointwise error at most `ε'` and `log₂`-rank `O_p(log((n + S + 2)/ε'))`. By [Williams,
Lemma 5.1], each AND or OR layer multiplies the `log₂`-rank by `O_p(L₀)` ..."

* `bot_approx`: every bottom gate, read on encodings of `ℤ_r^h`, has a random `𝔽_p` matrix with `0/1`
  outcomes, pointwise error `≤ ε` and at most `⌊2^{C_p log₂((n+S+2)/ε)}⌋` rank-one terms (`W_lem61`).
* `ao_approx`: every AND/OR gate has a random `𝔽_p` matrix with `0/1` outcomes, pointwise error `≤ ε` and at
  most `1 + (⌊2^{B}⌋ + 1)^{p-1}` rank-one terms, where `B = bnd51 …` is the bound of `W_lem51` applied with
  the tests of `bot_approx` at error `ε/(2S')`, `S' = nb + na`; the outcomes are made `0/1` by `boolize`
  (Lemma 5.1 does not state that its approximation is `0/1`-valued).
-/

namespace EpRigidity.R1

open Finset

theorem nat_le_floor_of_logb {k : ℕ} {B : ℝ} (hk : Real.logb 2 (1 + (k : ℝ)) ≤ B) :
    k ≤ ⌊(2:ℝ) ^ B⌋₊ := by
  have h1 : (1 + (k : ℝ)) ≤ (2:ℝ) ^ B := by
    rwa [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)] at hk
  apply Nat.le_floor
  linarith

/-- A matrix of rank at most `k` has at most `k` rank-one terms after restriction. -/
theorem isLowRank_restrict_of_rank {X Y X' Y' F : Type} [Field F] [Fintype X] [Fintype Y]
    {M : Matrix X Y F} {k : ℕ} (hk : M.rank ≤ k) (f : X' → X) (g : Y' → Y) :
    IsLowRank k (fun x y => M (f x) (g y)) :=
  (isLowRank_of_rank_le hk).comp f g

/-- `β` of Lemma 5.1 for the tests of a circuit with `S'` gates below the output, at error `ε/(2S')`. -/
noncomputable def beta51 (Cp : ℝ) (n S S' : ℕ) (ε : ℝ) : ℕ :=
  ⌈Cp * Real.logb 2 ((n + S + 2) / (ε / (2 * S')))⌉₊

/-- The bound of Lemma 5.1 with `S'` gates, error `ε` and `β = beta51 …`. -/
noncomputable def bnd51 (p : ℕ) (Cp : ℝ) (n S S' d : ℕ) (ε : ℝ) : ℝ :=
  (2 * (p - 1 : ℝ) * ⌈Real.logb p (2 / ε)⌉₊) *
    (2 * (p - 1 : ℝ) * ⌈Real.logb p (2 * S' / ε)⌉₊) ^ (d - 1) *
    max (beta51 Cp n S S' ε : ℝ) (Real.logb 2 (2 * S'))

/-- **Bottom gates** on valid encodings (`W_lem61`). -/
theorem bot_approx {c₀ : ℕ} (hW61 : W_lem61 c₀) (p : ℕ) [Fact p.Prime] :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (r h b d m : ℕ) (C : ModCirc (b * h) d m), C.InG c₀ →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ j : Fin C.nb,
        ∃ R : RandMat (Vec r h) (Vec r h) (ZMod p), R.Boolean ∧
          R.ErrLe (fun x y => ind01 (C.bot j).val (enc r b h x) (enc r b h y)) ε ∧
          ∀ ω, IsLowRank ⌊(2:ℝ) ^ (Cp * Real.logb 2 ((((b * h : ℕ) : ℝ) + C.size + 2) / ε))⌋₊
            (R.M ω) := by
  obtain ⟨Cp, hCp, H⟩ := hW61 p Fact.out
  refine ⟨Cp, hCp, fun r h b d m C hC ε hε hε1 j => ?_⟩
  obtain ⟨R0, hB, hE, hrank⟩ := H (b * h) C.size ε hε hε1 (C.bot j) (hC j)
  refine ⟨R0.restrict (enc r b h) (enc r b h), R0.restrict_boolean hB _ _,
    R0.restrict_errLe _ _ _ ε hE, fun ω => ?_⟩
  exact isLowRank_restrict_of_rank (nat_le_floor_of_logb (hrank ω)) _ _

/-- **AND/OR gates** on valid encodings (`W_lem51` above the tests of `W_lem61`, then `boolize`). -/
theorem ao_approx {c₀ : ℕ} (hW61 : W_lem61 c₀) (hW51 : W_lem51) (p : ℕ) [Fact p.Prime] :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (r h b d m : ℕ) [NeZero r] (C : ModCirc (b * h) d m), C.InG c₀ →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ g : Fin C.na,
        ∃ R : RandMat (Vec r h) (Vec r h) (ZMod p), R.Boolean ∧
          R.ErrLe (fun x y => ind01 (fun x y => C.aoVal x y d g) (enc r b h x) (enc r b h y)) ε ∧
          ∀ ω, IsLowRank
            (1 + (⌊(2:ℝ) ^ (bnd51 p Cp (b * h) C.size (C.nb + C.na) d ε)⌋₊ + 1) ^ (p - 1))
            (R.M ω) := by
  obtain ⟨Cp, hCp, H⟩ := hW61 p Fact.out
  refine ⟨Cp, hCp, fun r h b d m _ C hC ε hε hε1 g => ?_⟩
  classical
  set TC := C.toCirc.toTCirc (enc r b h) (enc r b h) with hTC
  have hd : 1 ≤ d := Fin.pos (C.lvl g)
  have hsize : TC.size = C.nb + C.na := rfl
  have hS1 : 1 ≤ TC.size := by
    rw [hsize]
    have := g.pos
    omega
  have hS1r : (1:ℝ) ≤ (TC.size : ℝ) := by exact_mod_cast hS1
  -- the error and `β` for the tests
  have h2S : (0:ℝ) < 2 * TC.size := by linarith
  have hε2 : 0 < ε / (2 * TC.size) := div_pos hε h2S
  have hε21 : ε / (2 * TC.size) ≤ 1 := by
    rw [div_le_one h2S]
    linarith
  have hratio : (1:ℝ) < (((b * h : ℕ) : ℝ) + C.size + 2) / (ε / (2 * TC.size)) := by
    rw [one_lt_div hε2]
    have : ε / (2 * TC.size) ≤ 1 := hε21
    have : (0:ℝ) ≤ ((b * h : ℕ) : ℝ) + C.size := by positivity
    linarith
  have hβ : 1 ≤ beta51 Cp (b * h) C.size (C.nb + C.na) ε := by
    unfold beta51
    rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
    have hlog : 0 < Real.logb 2 ((((b * h : ℕ) : ℝ) + C.size + 2) / (ε / (2 * ((C.nb + C.na : ℕ) : ℝ)))) :=
      Real.logb_pos (by norm_num) hratio
    exact mul_pos hCp hlog
  -- the premise of Lemma 5.1: approximations of the tests
  have hprem : ∀ j, ∃ R : RandMat (Vec r h) (Vec r h) (ZMod p),
      R.ErrLe (ind01 (TC.test j)) (ε / (2 * TC.size)) ∧
        ∀ ω, (R.M ω).rank ≤ 2 ^ (beta51 Cp (b * h) C.size (C.nb + C.na) ε) - 1 := by
    intro j
    obtain ⟨R0, _, hE, hrank⟩ := H (b * h) C.size (ε / (2 * TC.size)) hε2 hε21 (C.bot j) (hC j)
    refine ⟨R0.restrict (enc r b h) (enc r b h), R0.restrict_errLe _ _ _ _ hE, fun ω => ?_⟩
    have hk : (R0.M ω).rank + 1 ≤ 2 ^ (beta51 Cp (b * h) C.size (C.nb + C.na) ε) := by
      have h1 : Real.logb 2 (1 + ((R0.M ω).rank : ℝ)) ≤
          (beta51 Cp (b * h) C.size (C.nb + C.na) ε : ℝ) :=
        (hrank ω).trans (Nat.le_ceil _)
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast] at h1
      exact_mod_cast (by linarith : ((R0.M ω).rank : ℝ) + 1 ≤ 2 ^ (beta51 Cp (b * h) C.size
        (C.nb + C.na) ε))
    have hres := (isLowRank_restrict_of_rank (le_refl (R0.M ω).rank) (enc r b h) (enc r b h)).rank_le
    exact le_trans hres (Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hk))
  obtain ⟨B, hBE, hBrank⟩ := hW51 p Fact.out (Vec r h) (Vec r h) d hd TC g ε
    (beta51 Cp (b * h) C.size (C.nb + C.na) ε) hε hβ hS1 hprem
  -- the target of Lemma 5.1 is the gate value
  have htarget : (ind01 (F := ZMod p) (fun x y => TC.aoVal x y d g)) =
      fun x y => ind01 (F := ZMod p) (fun x y => C.aoVal x y d g) (enc r b h x) (enc r b h y) := by
    funext x y
    unfold ind01
    exact if_congr (Circ.toTCirc_aoVal _ _ _ x y d g) rfl rfl
  refine ⟨B.boolize, B.boolize_boolean, ?_, fun ω => ?_⟩
  · rw [← htarget]
    exact B.boolize_errLe _ (fun x y => ind01_zero_or_one _ x y) ε hBE
  · apply B.boolize_isLowRank ω
    apply isLowRank_of_rank_le
    exact nat_le_floor_of_logb (hBrank ω)

end EpRigidity.R1
