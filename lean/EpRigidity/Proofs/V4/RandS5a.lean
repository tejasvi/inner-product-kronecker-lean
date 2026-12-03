import EpRigidity.Statements.S7HeavyCut

/-!
# A martingale bound for `φ = ∑_c ν(c)(−1)^{|Z ∩ [c]|}` under i.i.d. signs (Lemma 7.41, first step)

Let the elements of `[n] = {0, …, n−1}` be minus signs independently with probability `p`
(weights `wtB p n T = p^{|T|}(1−p)^{n−|T|}` for the set `T` of minus signs), and `ρ = 1 − 2p`.
For coefficients `a`, `φ_n(a, T) = ∑_{c≤n} a(c)(−1)^{|T∩[c]|}` has mean
`E_n(a) = ∑_{c≤n} a(c)ρ^c`. Revealing the last sign: with `a'(n) = a(n) + ρ a(n+1)`,
`φ_{n+1}(a, T ∪ {n}^{ε}) − E_{n+1}(a) = (φ_n(a', T) − E_n(a')) + a(n+1)(−1)^{|T|}(ε − ρ)`, so by
Hoeffding's lemma for a two-point variable (`hoeff2`) the moment generating function satisfies
`𝔼 exp(θ(φ − E)) ≤ exp(θ² V/2)` with `V = ∑_{1≤t≤n} w_t²`, `w_t = ∑_{t≤c≤n} a(c)ρ^{c−t}`
(`mgf_bound`). Chernoff's bound gives both tails (`tail_bound`).
-/

open Finset Real MeasureTheory ProbabilityTheory

namespace EpRigidity

namespace RandS5

/-- Hoeffding's lemma for a centred two-point variable. -/
theorem hoeff2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : ℝ) :
    (1 - p) * exp (p * v) + p * exp (-(1 - p) * v) ≤ exp (v ^ 2 / 8) := by
  set a₁ := p * v with ha₁
  set a₂ := -(1 - p) * v with ha₂
  set μ : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac a₁ +
    ENNReal.ofReal p • Measure.dirac a₂ with hμ
  have hμuniv : μ Set.univ = 1 := by
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]
    simp
  have : IsProbabilityMeasure μ := ⟨hμuniv⟩
  have hI : ∀ g : ℝ → ℝ, ∫ ω, g ω ∂μ = (1 - p) * g a₁ + p * g a₂ := by
    intro g
    have i1 : Integrable g (ENNReal.ofReal (1 - p) • Measure.dirac a₁) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have i2 : Integrable g (ENNReal.ofReal p • Measure.dirac a₂) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [hμ, integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal hp0]
    simp
  have hint : μ[id] = 0 := by
    rw [hI]; simp only [id, ha₁, ha₂]; ring
  have hb : ∀ᵐ ω ∂μ, id ω ∈ Set.Icc (min a₁ a₂) (max a₁ a₂) := by
    rw [ae_iff]
    have hS : MeasurableSet {ω : ℝ | ¬ id ω ∈ Set.Icc (min a₁ a₂) (max a₁ a₂)} :=
      measurableSet_Icc.compl
    rw [hμ, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
    simp [Set.indicator]
  have hm := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero (μ := μ) (X := id)
    measurable_id.aemeasurable hb hint (t := 1) one_pos
  rw [mgf, hI] at hm
  simp only [id, one_mul] at hm
  refine hm.trans (le_of_eq ?_)
  congr 1
  have e : a₁ - a₂ = v := by rw [ha₁, ha₂]; ring
  have hd : max a₁ a₂ - min a₁ a₂ = |v| := by
    rw [max_sub_min_eq_abs]
    first | rw [abs_sub_comm, e] | rw [e]
  push_cast
  rw [Real.norm_eq_abs, hd, abs_abs, one_pow, mul_one, div_pow, sq_abs]
  ring

/-- The weight of a set `T ⊆ [n]` of minus signs. -/
noncomputable def wtB (p : ℝ) (n : ℕ) (T : Finset ℕ) : ℝ := p ^ T.card * (1 - p) ^ (n - T.card)

/-- `E_n(a) = ∑_{c≤n} a(c)ρ^c`. -/
noncomputable def Ephi (ρ : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ := ∑ c ∈ range (n + 1), a c * ρ ^ c

/-- `w_t = ∑_{t≤c≤n} a(c)ρ^{c−t}`. -/
noncomputable def wco (ρ : ℝ) (n : ℕ) (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ c ∈ Icc t n, a c * ρ ^ (c - t)

/-- `V_n(a) = ∑_{1≤t≤n} w_t²`. -/
noncomputable def Vphi (ρ : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ := ∑ t ∈ Icc 1 n, wco ρ n a t ^ 2

/-- `a'(n) = a(n) + ρ a(n+1)`. -/
noncomputable def aUpd (ρ : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  Function.update a n (a n + ρ * a (n + 1))

theorem wtB_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (T : Finset ℕ) :
    0 ≤ wtB p n T := by
  unfold wtB
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem card_le_of_sub {n : ℕ} {T : Finset ℕ} (hT : T ⊆ range n) : T.card ≤ n := by
  simpa using card_le_card hT

theorem wtB_succ {p : ℝ} {n : ℕ} {T : Finset ℕ} (hT : T ⊆ range n) :
    wtB p (n + 1) T = (1 - p) * wtB p n T := by
  unfold wtB
  have h := card_le_of_sub hT
  rw [show n + 1 - T.card = (n - T.card) + 1 by omega, pow_succ]
  ring

theorem wtB_succ_insert {p : ℝ} {n : ℕ} {T : Finset ℕ} (hT : T ⊆ range n) :
    wtB p (n + 1) (insert n T) = p * wtB p n T := by
  unfold wtB
  have hn : n ∉ T := fun h => by simpa using hT h
  rw [card_insert_of_notMem hn, show n + 1 - (T.card + 1) = n - T.card by omega, pow_succ]
  ring

theorem phiS5_succ {n : ℕ} (a : ℕ → ℝ) {T : Finset ℕ} (hT : T ⊆ range n) :
    phiS5 (n + 1) a T = phiS5 n a T + a (n + 1) * (-1) ^ T.card := by
  unfold phiS5
  rw [sum_range_succ]
  congr 2
  rw [inter_eq_left.mpr (hT.trans (range_subset_range.mpr (Nat.le_succ n)))]

theorem phiS5_succ_insert {n : ℕ} (a : ℕ → ℝ) {T : Finset ℕ} (hT : T ⊆ range n) :
    phiS5 (n + 1) a (insert n T) = phiS5 n a T - a (n + 1) * (-1) ^ T.card := by
  unfold phiS5
  have hn : n ∉ T := fun h => by simpa using hT h
  rw [sum_range_succ, sub_eq_add_neg]
  congr 1
  · refine sum_congr rfl fun c hc => ?_
    rw [insert_inter_of_notMem (by simpa using (mem_range.mp hc))]
  · have : insert n T ∩ range (n + 1) = insert n T := by
      refine inter_eq_left.mpr (insert_subset (by simp) ?_)
      exact hT.trans (range_subset_range.mpr (Nat.le_succ n))
    rw [this, card_insert_of_notMem hn, pow_succ]
    ring

theorem phiS5_aUpd (ρ : ℝ) {n : ℕ} (a : ℕ → ℝ) {T : Finset ℕ} (hT : T ⊆ range n) :
    phiS5 n (aUpd ρ n a) T = phiS5 n a T + ρ * a (n + 1) * (-1) ^ T.card := by
  unfold phiS5 aUpd
  rw [sum_range_succ, sum_range_succ, Function.update_self, inter_eq_left.mpr hT]
  have : ∑ c ∈ range n, Function.update a n (a n + ρ * a (n + 1)) c * (-1) ^ (T ∩ range c).card =
      ∑ c ∈ range n, a c * (-1) ^ (T ∩ range c).card :=
    sum_congr rfl fun c hc => by rw [Function.update_of_ne (by simpa using (mem_range.mp hc).ne)]
  rw [this]
  ring

theorem Ephi_aUpd (ρ : ℝ) (n : ℕ) (a : ℕ → ℝ) : Ephi ρ n (aUpd ρ n a) = Ephi ρ (n + 1) a := by
  unfold Ephi aUpd
  rw [sum_range_succ, sum_range_succ (n := n + 1), sum_range_succ, Function.update_self]
  have : ∑ c ∈ range n, Function.update a n (a n + ρ * a (n + 1)) c * ρ ^ c =
      ∑ c ∈ range n, a c * ρ ^ c :=
    sum_congr rfl fun c hc => by rw [Function.update_of_ne (by simpa using (mem_range.mp hc).ne)]
  rw [this, pow_succ]
  ring

theorem wco_aUpd (ρ : ℝ) {n t : ℕ} (a : ℕ → ℝ) (ht : t ≤ n) :
    wco ρ n (aUpd ρ n a) t = wco ρ (n + 1) a t := by
  unfold wco aUpd
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : t ≤ n + 1), sum_insert (by simp)]
  have : ∀ c ∈ Icc t n, Function.update a n (a n + ρ * a (n + 1)) c * ρ ^ (c - t) =
      a c * ρ ^ (c - t) + if c = n then ρ * a (n + 1) * ρ ^ (n - t) else 0 := by
    intro c _
    by_cases h : c = n
    · subst h; rw [Function.update_self, if_pos rfl]; ring
    · rw [Function.update_of_ne h, if_neg h, add_zero]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' (Icc t n) n, if_pos (by simp [ht]),
    show n + 1 - t = (n - t) + 1 by omega, pow_succ]
  ring

theorem Vphi_succ (ρ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    Vphi ρ (n + 1) a = Vphi ρ n (aUpd ρ n a) + a (n + 1) ^ 2 := by
  unfold Vphi
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1), sum_insert (by simp)]
  have hlast : wco ρ (n + 1) a (n + 1) = a (n + 1) := by
    unfold wco
    simp
  rw [hlast, add_comm]
  congr 1
  exact sum_congr rfl fun t ht => by rw [wco_aUpd ρ a (mem_Icc.mp ht).2]

/-- The moment generating function of `φ − E` under i.i.d. signs. -/
theorem mgf_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) : ∀ (n : ℕ) (a : ℕ → ℝ),
    ∑ T ∈ (range n).powerset, wtB p n T * exp (θ * (phiS5 n a T - Ephi (1 - 2 * p) n a)) ≤
      exp (θ ^ 2 * Vphi (1 - 2 * p) n a / 2) := by
  set ρ := 1 - 2 * p with hρ
  intro n
  induction n with
  | zero =>
    intro a
    simp [wtB, phiS5, Ephi, Vphi]
  | succ n ih =>
    intro a
    rw [range_add_one, sum_powerset_insert (by simp), ← sum_add_distrib]
    set a' := aUpd ρ n a
    have hpt : ∀ T ∈ (range n).powerset,
        wtB p (n + 1) T * exp (θ * (phiS5 (n + 1) a T - Ephi ρ (n + 1) a)) +
          wtB p (n + 1) (insert n T) *
            exp (θ * (phiS5 (n + 1) a (insert n T) - Ephi ρ (n + 1) a)) ≤
        exp (θ ^ 2 * a (n + 1) ^ 2 / 2) *
          (wtB p n T * exp (θ * (phiS5 n a' T - Ephi ρ n a'))) := by
      intro T hT
      rw [mem_powerset] at hT
      set σ : ℝ := (-1) ^ T.card with hσ
      set X := phiS5 n a' T - Ephi ρ n a' with hX
      have hσ2 : σ ^ 2 = 1 := by rw [hσ, ← pow_mul, mul_comm, pow_mul]; simp
      have e1 : phiS5 (n + 1) a T - Ephi ρ (n + 1) a = X + p * (2 * a (n + 1) * σ) := by
        rw [hX, phiS5_succ a hT, phiS5_aUpd ρ a hT, Ephi_aUpd, hρ]; ring
      have e2 : phiS5 (n + 1) a (insert n T) - Ephi ρ (n + 1) a =
          X + (-(1 - p)) * (2 * a (n + 1) * σ) := by
        rw [hX, phiS5_succ_insert a hT, phiS5_aUpd ρ a hT, Ephi_aUpd, hρ]; ring
      rw [e1, e2, wtB_succ hT, wtB_succ_insert hT]
      have hw := wtB_nonneg hp0 hp1 n T
      have hh := hoeff2 p hp0 hp1 (θ * (2 * a (n + 1) * σ))
      have hexp : (θ * (2 * a (n + 1) * σ)) ^ 2 / 8 = θ ^ 2 * a (n + 1) ^ 2 / 2 := by
        have : (θ * (2 * a (n + 1) * σ)) ^ 2 = 4 * θ ^ 2 * a (n + 1) ^ 2 * σ ^ 2 := by ring
        rw [this, hσ2]; ring
      rw [hexp] at hh
      have : (1 - p) * wtB p n T * exp (θ * (X + p * (2 * a (n + 1) * σ))) +
          p * wtB p n T * exp (θ * (X + -(1 - p) * (2 * a (n + 1) * σ))) =
          wtB p n T * exp (θ * X) * ((1 - p) * exp (p * (θ * (2 * a (n + 1) * σ))) +
            p * exp (-(1 - p) * (θ * (2 * a (n + 1) * σ)))) := by
        rw [mul_add θ X, mul_add θ X, exp_add, exp_add]
        ring_nf
      rw [this]
      calc wtB p n T * exp (θ * X) * ((1 - p) * exp (p * (θ * (2 * a (n + 1) * σ))) +
            p * exp (-(1 - p) * (θ * (2 * a (n + 1) * σ))))
          ≤ wtB p n T * exp (θ * X) * exp (θ ^ 2 * a (n + 1) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by ring
    calc ∑ T ∈ (range n).powerset,
          (wtB p (n + 1) T * exp (θ * (phiS5 (n + 1) a T - Ephi ρ (n + 1) a)) +
            wtB p (n + 1) (insert n T) *
              exp (θ * (phiS5 (n + 1) a (insert n T) - Ephi ρ (n + 1) a)))
        ≤ ∑ T ∈ (range n).powerset, exp (θ ^ 2 * a (n + 1) ^ 2 / 2) *
            (wtB p n T * exp (θ * (phiS5 n a' T - Ephi ρ n a'))) := sum_le_sum hpt
      _ = exp (θ ^ 2 * a (n + 1) ^ 2 / 2) *
            ∑ T ∈ (range n).powerset, wtB p n T * exp (θ * (phiS5 n a' T - Ephi ρ n a')) := by
          rw [mul_sum]
      _ ≤ exp (θ ^ 2 * a (n + 1) ^ 2 / 2) * exp (θ ^ 2 * Vphi ρ n a' / 2) :=
          mul_le_mul_of_nonneg_left (ih a') (exp_pos _).le
      _ = exp (θ ^ 2 * Vphi ρ (n + 1) a / 2) := by
          rw [← exp_add, Vphi_succ, show a' = aUpd ρ n a from rfl]; ring_nf

/-- One-sided Chernoff bound from the moment generating function. -/
theorem chernoff_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (X : Finset ℕ → ℝ)
    (lam θ B : ℝ) (hθ : 0 ≤ θ)
    (hmgf : ∑ T ∈ (range n).powerset, wtB p n T * exp (θ * X T) ≤ B) :
    ∑ T ∈ (range n).powerset with lam ≤ X T, wtB p n T ≤ exp (-(θ * lam)) * B := by
  rw [sum_filter]
  calc ∑ T ∈ (range n).powerset, (if lam ≤ X T then wtB p n T else 0)
      ≤ ∑ T ∈ (range n).powerset, exp (-(θ * lam)) * (wtB p n T * exp (θ * X T)) := by
        refine sum_le_sum fun T _ => ?_
        have hw := wtB_nonneg hp0 hp1 n T
        split_ifs with h
        · have : 1 ≤ exp (-(θ * lam)) * exp (θ * X T) := by
            rw [← exp_add]
            exact one_le_exp (by nlinarith)
          nlinarith
        · positivity
    _ = exp (-(θ * lam)) * ∑ T ∈ (range n).powerset, wtB p n T * exp (θ * X T) := by
        rw [mul_sum]
    _ ≤ exp (-(θ * lam)) * B := mul_le_mul_of_nonneg_left hmgf (exp_pos _).le

/-- Two-sided tail bound: `Pr[|φ − E| ≥ λ] ≤ 2 exp(−λ²/(2V̄))` for `V ≤ V̄`. -/
theorem tail_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (a : ℕ → ℝ) (lam Vb : ℝ)
    (hV : Vphi (1 - 2 * p) n a ≤ Vb) (hVb : 0 < Vb) (hlam : 0 ≤ lam) :
    ∑ T ∈ (range n).powerset with lam ≤ |phiS5 n a T - Ephi (1 - 2 * p) n a|, wtB p n T ≤
      2 * exp (-(lam ^ 2 / (2 * Vb))) := by
  set X : Finset ℕ → ℝ := fun T => phiS5 n a T - Ephi (1 - 2 * p) n a with hX
  set θ := lam / Vb with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hlam hVb.le
  have hVn : 0 ≤ Vphi (1 - 2 * p) n a := sum_nonneg fun t _ => sq_nonneg _
  have key : exp (-(θ * lam)) * exp (θ ^ 2 * Vb / 2) = exp (-(lam ^ 2 / (2 * Vb))) := by
    rw [← exp_add]
    congr 1
    rw [hθ]
    field_simp
    ring
  have hB : ∀ θ' : ℝ, θ' ^ 2 = θ ^ 2 →
      ∑ T ∈ (range n).powerset, wtB p n T * exp (θ' * X T) ≤ exp (θ ^ 2 * Vb / 2) := by
    intro θ' h
    refine (mgf_bound hp0 hp1 θ' n a).trans ?_
    rw [h]
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg θ])
  have h1 := chernoff_one hp0 hp1 n X lam θ _ hθ0 (hB θ rfl)
  have h2 := chernoff_one hp0 hp1 n (fun T => -X T) lam θ _ hθ0 (by
    have := hB (-θ) (by ring)
    simpa [neg_mul, mul_neg] using this)
  rw [key] at h1 h2
  have hsub : (range n).powerset.filter (fun T => lam ≤ |X T|) ⊆
      (range n).powerset.filter (fun T => lam ≤ X T) ∪
        (range n).powerset.filter (fun T => lam ≤ -X T) := by
    intro T hT
    rw [mem_filter] at hT
    rw [mem_union, mem_filter, mem_filter]
    rcases le_abs'.mp hT.2 with h | h
    · right; exact ⟨hT.1, by linarith⟩
    · left; exact ⟨hT.1, h⟩
  calc ∑ T ∈ (range n).powerset with lam ≤ |X T|, wtB p n T
      ≤ ∑ T ∈ (range n).powerset.filter (fun T => lam ≤ X T) ∪
          (range n).powerset.filter (fun T => lam ≤ -X T), wtB p n T :=
        sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => wtB_nonneg hp0 hp1 n T
    _ ≤ ∑ T ∈ (range n).powerset with lam ≤ X T, wtB p n T +
          ∑ T ∈ (range n).powerset with lam ≤ -X T, wtB p n T :=
        by
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun T _ => wtB_nonneg hp0 hp1 n T)
    _ ≤ 2 * exp (-(lam ^ 2 / (2 * Vb))) := by linarith

end RandS5

end EpRigidity
