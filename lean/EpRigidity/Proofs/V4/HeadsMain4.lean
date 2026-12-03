import EpRigidity.Proofs.V4.HeadsMain3

/-!
# Theorem 7.22: the pointwise bound and the three exceptional terms

At a restriction `(T, out)` with `t/2 ≤ |T| ≤ 2t`, `|E| ≤ t/4` and `2q μ(|Ā| > a) ≤ ε`,
Lemma 7.19 gives `μ_{T,out}(F ≠ 0) ≤ C_q(ε + 2(v + ln p)/t + √2 t^{−1/2})`; elsewhere
`μ_{T,out}(F ≠ 0) ≤ 1`. The exceptional restrictions have probability at most `2e^{−t/12}`
(Chernoff), `4𝔼|E|/t` (Markov) and `(2q/ε) Pr[|Ā| > a] ≤ ε/(2q)` (Markov twice, with
`a ≥ 4q² · 20.5h₀τN/ε²`).
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

/-- **The pointwise bound.** -/
theorem muG_pointwise {q g₀ g₁ p N K : ℕ} {Cq cq : ℝ} (hq : 2 ≤ q) (hJ : JuntaConst q g₀ Cq cq)
    (hg₁ : ∀ n, g₁ ≤ n → lamQ q ^ n ≤ 1 / (2 * q)) (hp : p.Prime) (hpq : ¬ p ∣ q)
    {τ C ε : ℝ} {t : ℕ} (hk : 0 < k) (hK : 1 ≤ K) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hC : 1 ≤ C)
    (hε : 0 < ε) (hε1 : ε < 1) (ht2 : 2 * max g₀ g₁ ≤ t) (ht1 : 1 ≤ t)
    (ht : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t)
    (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q) (hG : ∀ l, InGKt K τ (G l))
    (hvan : VanishesOn q r (khF false c G)) (hX : 4 * q * N * (k : ℝ) ^ (-(C ^ 2 / 2)) ≤ ε)
    (a : ℕ) (hCq : 0 ≤ Cq) (T : Finset (Fin k)) (x₀ y₀ : BVec k) :
    muG T x₀ y₀ (fun x y => khF false c G x y ≠ 0) ≤
      Cq * (ε + 2 * ((((2 * (q / 2) * mPrime q p (2 * t) N a ε : ℕ) : ℝ) + Real.log p) / t) +
        Real.sqrt 2 / Real.sqrt t) +
      ind (¬ ((t : ℝ) / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * t)) +
      ind ((t : ℝ) / 4 < (Eset t C G T x₀ y₀).card) +
      ind (ε < 2 * q * muG T x₀ y₀ (fun x y => a < (Abar (q / 2) τ c G x y).card)) := by
  set m' := mPrime q p (2 * t) N a ε with hm'
  set v : ℝ := ((2 * (q / 2) * m' : ℕ) : ℝ) with hv
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hB0 : 0 ≤ Cq * (ε + 2 * ((v + Real.log p) / t) + Real.sqrt 2 / Real.sqrt t) := by
    have : 0 ≤ v := Nat.cast_nonneg _
    positivity
  have hi1 := ind_nonneg (¬ ((t : ℝ) / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * t))
  have hi2 := ind_nonneg ((t : ℝ) / 4 < (Eset t C G T x₀ y₀).card)
  have hi3 := ind_nonneg (ε < 2 * q * muG T x₀ y₀ (fun x y => a < (Abar (q / 2) τ c G x y).card))
  have hmu1 := muG_le_one T x₀ y₀ (fun x y => khF false c G x y ≠ 0)
  by_cases hS : (t : ℝ) / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * t
  · by_cases hE : (t : ℝ) / 4 < (Eset t C G T x₀ y₀).card
    · rw [ind_pos hE]; linarith
    by_cases hA : ε < 2 * q * muG T x₀ y₀ (fun x y => a < (Abar (q / 2) τ c G x y).card)
    · rw [ind_pos hA]; linarith
    push Not at hE hA
    rw [ind_neg (not_not.mpr hS), ind_neg (not_lt.mpr hE), ind_neg (not_lt.mpr hA)]
    have htT : t ≤ 2 * T.card := by
      have : (t : ℝ) ≤ 2 * T.card := by linarith [hS.1]
      exact_mod_cast this
    have hE4 : 4 * (Eset t C G T x₀ y₀).card ≤ t := by
      have : ((4 * (Eset t C G T x₀ y₀).card : ℕ) : ℝ) ≤ t := by push_cast; linarith
      exact_mod_cast this
    have hTg : max g₀ g₁ ≤ T.card := by omega
    have hlev := hg₁ T.card (le_of_max_le_right hTg)
    have hg₀ : g₀ ≤ T.card := le_of_max_le_left hTg
    have hE2 : 2 * (Eset t C G T x₀ y₀).card ≤ T.card := by omega
    obtain ⟨hm1, hm⟩ := mprime_cond (q := q) (p := p) (N := N) (a := a) (t := t) hq hp.two_le hε
      hε1 (M := T.card) hS.2
    have hgood := muG_good hJ hq hp hpq hk hK hτ hτ1 hC hε hε1 ht G c r hG hvan T x₀ y₀ hlev hg₀
      hE2 a m' hm1 hm hA hX
    refine hgood.trans ?_
    have hT0 : (0 : ℝ) < T.card := by linarith [hS.1]
    have hv0 : 0 ≤ v := Nat.cast_nonneg _
    have h1 : (v + Real.log p) / T.card ≤ 2 * ((v + Real.log p) / t) := by
      rw [div_le_iff₀ hT0]
      have : 0 ≤ v + Real.log p := by positivity
      have e : 2 * ((v + Real.log p) / t) * T.card = (v + Real.log p) * (2 * T.card / t) := by ring
      rw [e]
      have : (1 : ℝ) ≤ 2 * (T.card : ℝ) / t := by rw [le_div_iff₀ ht0]; linarith [hS.1]
      nlinarith
    have h2 : 1 / Real.sqrt T.card ≤ Real.sqrt 2 / Real.sqrt t := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hT0) (Real.sqrt_pos.mpr ht0), one_mul,
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith [hS.1])
    have : ε + (v + Real.log p) / T.card + 1 / Real.sqrt T.card ≤
        ε + 2 * ((v + Real.log p) / t) + Real.sqrt 2 / Real.sqrt t := by linarith
    nlinarith
  · rw [ind_pos hS]
    linarith

/-- **The excluded set**: `𝔼|E| ≤ N(2Ke^{−t/(19kτ²)} + 2K³ρ²) + Kρ(N_nz · 82C√(t ln k/k) + N · 2k^{−2C²})`. -/
theorem ETO_Eset_bound {q N K : ℕ} {τ C : ℝ} {t : ℕ} (hq : 2 ≤ q) (hK : 1 ≤ K) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hC : 1 ≤ C) (ht1 : 1 ≤ t) (htk : (t : ℝ) ≤ k / 4)
    (ht : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t)
    (G : Fin N → HeadGate k) (hG : ∀ l, InGKt K τ (G l)) :
    ETO ((t : ℝ) / k) (fun T x₀ y₀ => ((Eset t C G T x₀ y₀).card : ℝ)) ≤
      N * (2 * K * Real.exp (-(t / (19 * k * τ ^ 2))) + 2 * (K : ℝ) ^ 3 * (t / k) ^ 2) +
        K * (t / k) * ((Nnz C G : ℝ) * (82 * C * Real.sqrt (t * Real.log k / k)) +
          N * (2 * (k : ℝ) ^ (-(2 * C ^ 2)))) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hk : (0 : ℝ) < k := by linarith
  have htk' : (t : ℝ) ≤ k := by linarith
  have h0 : (0 : ℝ) ≤ t / k := by positivity
  have h1 : (t : ℝ) / k ≤ 1 := (div_le_one hk).mpr htk'
  set A : ℝ := 82 * C * Real.sqrt (t * Real.log k / k) with hA
  set B : ℝ := 2 * (k : ℝ) ^ (-(2 * C ^ 2)) with hB
  have hA0 : 0 ≤ A := by rw [hA]; have : 0 ≤ C := by linarith
                         positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  set nz : Fin N → Prop := fun l => (G l).Hx.Nonempty ∧ ¬ GlobFixed C (G l) with hnz
  set β : Fin N → ℝ := fun l => if nz l then A else B with hβ
  have hβ0 : ∀ l, 0 ≤ β l := fun l => by simp only [hβ]; split_ifs <;> assumption
  have hgate : ∀ l, ∀ T : Finset (Fin k), (G l).tail ≠ 0 → ∀ h, (G l).Hx ∩ T = {h} →
      Typical t (G l) T → prXY (fun x y => GatedAt C (G l) T h x y) ≤ β l := by
    intro l T htail h hh htyp
    have h724 := tp_lem_kh_gated_holds q k K t τ C (G l) T h hq hK hτ hτ1 hC ht1 htk (hG l) htail hh
      htyp ht
    simp only [hβ]
    split_ifs with hl
    · exact h724.1
    · have hne : (G l).Hx.Nonempty := ⟨h, (mem_inter.mp (hh ▸ mem_singleton_self h)).1⟩
      have hglob : GlobFixed C (G l) := by
        by_contra hg
        exact hl ⟨hne, hg⟩
      exact h724.2 hglob
  have hcontrib : ∀ l, ETO ((t : ℝ) / k) (fun T x₀ y₀ =>
      ind (BadG t C (G l) T x₀ y₀) * ((G l).Hx ∩ T).card) ≤
      2 * K * Real.exp (-(t / (19 * k * τ ^ 2))) + 2 * (K : ℝ) ^ 3 * (t / k) ^ 2 +
        K * (t / k) * β l :=
    fun l => ETO_contrib_le hτ hk ht0.le htk' (hG l) (hβ0 l) (hgate l)
  have hsumβ : ∑ l, β l ≤ (Nnz C G : ℝ) * A + N * B := by
    simp only [hβ]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : ((univ.filter nz).card : ℝ) = Nnz C G := by
      unfold Nnz
      congr 2
    have hc2 : ((univ.filter fun l => ¬ nz l).card : ℝ) ≤ N := by
      have := card_le_univ (univ.filter fun l => ¬ nz l)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [hc1]
    nlinarith
  calc ETO ((t : ℝ) / k) (fun T x₀ y₀ => ((Eset t C G T x₀ y₀).card : ℝ))
      ≤ ETO ((t : ℝ) / k) (fun T x₀ y₀ =>
          ∑ l, ind (BadG t C (G l) T x₀ y₀) * ((G l).Hx ∩ T).card) :=
        ETO_mono h0 h1 fun T x₀ y₀ => card_Eset_le t C G T x₀ y₀
    _ = ∑ l, ETO ((t : ℝ) / k) (fun T x₀ y₀ =>
          ind (BadG t C (G l) T x₀ y₀) * ((G l).Hx ∩ T).card) := ETO_sum univ _ _
    _ ≤ ∑ l : Fin N, (2 * K * Real.exp (-(t / (19 * k * τ ^ 2))) + 2 * (K : ℝ) ^ 3 * (t / k) ^ 2 +
          K * (t / k) * β l) := Finset.sum_le_sum fun l _ => hcontrib l
    _ = N * (2 * K * Real.exp (-(t / (19 * k * τ ^ 2))) + 2 * (K : ℝ) ^ 3 * (t / k) ^ 2) +
          K * (t / k) * ∑ l, β l := by
        rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
    _ ≤ _ := by
        have : 0 ≤ (K : ℝ) * (t / k) := by positivity
        have := mul_le_mul_of_nonneg_left hsumβ this
        linarith

/-- **The active term**: `(2q/ε) Pr[|Ā| > a] ≤ ε/(2q)` for `a ≥ 4q² · 20.5h₀τN/ε²`. -/
theorem ETO_A_bound {q N p K : ℕ} {τ ε : ℝ} (hq : 2 ≤ q) (hτ : 0 ≤ τ) (hε : 0 < ε)
    (c : Fin N → ZMod p) (G : Fin N → HeadGate k) (hG : ∀ l, InGKt K τ (G l)) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ETO ρ (fun T x₀ y₀ => ind (ε < 2 * q * muG T x₀ y₀ (fun x y =>
        ⌈4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2⌉₊ < (Abar (q / 2) τ c G x y).card)))
      ≤ ε / (2 * q) := by
  set a : ℕ := ⌈4 * q ^ 2 * (20.5 * ((q / 2 : ℕ) : ℝ) * τ * N) / ε ^ 2⌉₊ with ha
  set abar : ℝ := 20.5 * ((q / 2 : ℕ) : ℝ) * τ * N with habar
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have habar0 : 0 ≤ abar := by positivity
  refine (ETO_markov h0 h1 _ (fun T x₀ y₀ => by
    have := muG_nonneg T x₀ y₀ (fun x y => a < (Abar (q / 2) τ c G x y).card)
    positivity) hε).trans ?_
  rw [ETO_const_mul, ← prXY_eq_ETO]
  have hP := prXY_Abar_le (k := k) hq hτ c G hG a
  have ha1 : 4 * q ^ 2 * abar / ε ^ 2 ≤ a := Nat.le_ceil _
  have hapos : (0 : ℝ) < a + 1 := by positivity
  rw [div_le_div_iff₀ hε (by positivity)]
  have h2 : 2 * q * prXY (fun x y => a < (Abar (q / 2) τ c G x y).card) ≤ 2 * q * (abar / (a + 1)) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  have h3 : 2 * q * (abar / (a + 1)) * (2 * q) ≤ ε * ε := by
    rw [div_le_iff₀ (by positivity)] at ha1
    rw [show 2 * q * (abar / (a + 1)) * (2 * q) = 4 * q ^ 2 * abar / (a + 1) by ring,
      div_le_iff₀ hapos]
    nlinarith
  nlinarith

end Heads

end EpRigidity
