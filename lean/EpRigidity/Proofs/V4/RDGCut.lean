import EpRigidity.Proofs.V4.RDGGate4
import EpRigidity.Statements.S7RD

/-!
# Cut statistics from the window bounds

Hoeffding's inequality `#{x : |⟨v,x⟩ − m| ≥ u} ≤ 2 · 2^k e^{−u²/(2σ²)}` handles the thresholds that are not
near. Together with the ratio bound (constant `F`) for near thresholds this gives (G1); the pair bound
(constant `G`) gives `𝔼[β_l β_{l'}] ≤ (1 + e) 𝔼β_l 𝔼β_{l'}` for `l ≠ l'`, and summing gives (G2).
-/

open Real Finset

namespace EpRigidity

namespace RDG

open TP Classical

variable {k : ℕ}

theorem lin_sub_mn (v : Fin k → ℝ) (x : BVec k) : lin v x - mn v = ∑ i, v i * (bval x i - 1 / 2) := by
  unfold lin mn
  rw [sum_div, ← sum_sub_distrib]
  congr 1
  funext i
  ring

theorem sum_exp_lin (v : Fin k → ℝ) (a : ℝ) :
    ∑ x : BVec k, exp (a * (lin v x - mn v)) = 2 ^ k * ∏ i, cosh (a * v i / 2) := by
  have h : ∀ x : BVec k, exp (a * (lin v x - mn v)) =
      ∏ i, exp (a * v i * (((x i : ℕ) : ℝ) - 1 / 2)) := by
    intro x
    rw [lin_sub_mn, mul_sum, exp_sum]
    congr 1
    funext i
    unfold bval
    ring_nf
  simp_rw [h]
  refine (sum_prod_fin2 (fun i b => exp (a * v i * (((b : ℕ) : ℝ) - 1 / 2)))).trans ?_
  rw [show (2 : ℝ) ^ k = ∏ _i : Fin k, (2 : ℝ) by simp, ← prod_mul_distrib]
  congr 1
  funext i
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_sub]
  rw [cosh_eq]
  ring_nf

theorem hoeffding_one (v : Fin k → ℝ) (hσ : 0 < sg2 v) {u : ℝ} (hu : 0 ≤ u) :
    (∑ x, if u ≤ lin v x - mn v then (1 : ℝ) else 0) ≤ 2 ^ k * exp (-(u ^ 2 / (2 * sg2 v))) := by
  set a := u / sg2 v with ha
  have ha0 : 0 ≤ a := div_nonneg hu hσ.le
  have hpt : ∀ x, (if u ≤ lin v x - mn v then (1 : ℝ) else 0) ≤
      exp (-(a * u)) * exp (a * (lin v x - mn v)) := by
    intro x
    rw [← exp_add]
    split_ifs with h
    · apply one_le_exp
      nlinarith
    · exact (exp_pos _).le
  have hcosh : ∏ i, cosh (a * v i / 2) ≤ exp (a ^ 2 * sg2 v / 2) := by
    calc ∏ i, cosh (a * v i / 2) ≤ ∏ i, exp ((a * v i / 2) ^ 2 / 2) :=
          prod_le_prod₀ (fun i _ => (cosh_pos _).le) fun i _ => cosh_le_exp_half_sq _
      _ = exp (a ^ 2 * sg2 v / 2) := by
          rw [← exp_sum]
          congr 1
          unfold sg2
          rw [mul_div_assoc', ← sum_div, mul_sum, sum_div, sum_div, sum_div]
          congr 1
          funext i
          ring
  calc ∑ x, (if u ≤ lin v x - mn v then (1 : ℝ) else 0)
      ≤ ∑ x, exp (-(a * u)) * exp (a * (lin v x - mn v)) := sum_le_sum fun x _ => hpt x
    _ = exp (-(a * u)) * (2 ^ k * ∏ i, cosh (a * v i / 2)) := by rw [← mul_sum, sum_exp_lin]
    _ ≤ exp (-(a * u)) * (2 ^ k * exp (a ^ 2 * sg2 v / 2)) := by gcongr
    _ = 2 ^ k * exp (-(u ^ 2 / (2 * sg2 v))) := by
        rw [mul_left_comm, ← exp_add, ha]
        congr 2
        field_simp
        ring

theorem hoeffding (v : Fin k → ℝ) (hσ : 0 < sg2 v) {u : ℝ} (hu : 0 ≤ u) :
    (∑ x, if u ≤ |lin v x - mn v| then (1 : ℝ) else 0) ≤ 2 * 2 ^ k * exp (-(u ^ 2 / (2 * sg2 v))) := by
  have h1 := hoeffding_one v hσ hu
  have hσ' : sg2 (fun i => -v i) = sg2 v := by unfold sg2; congr 1; congr 1; funext i; ring
  have h2 := hoeffding_one (fun i => -v i) (by rw [hσ']; exact hσ) hu
  rw [hσ'] at h2
  have hlin : ∀ x, lin (fun i => -v i) x - mn (fun i => -v i) = -(lin v x - mn v) := by
    intro x
    unfold lin mn
    simp only [neg_mul, sum_neg_distrib]
    ring
  simp_rw [hlin] at h2
  have hpt : ∀ x, (if u ≤ |lin v x - mn v| then (1 : ℝ) else 0) ≤
      (if u ≤ lin v x - mn v then (1 : ℝ) else 0) + (if u ≤ -(lin v x - mn v) then (1 : ℝ) else 0) := by
    intro x
    by_cases h : u ≤ |lin v x - mn v|
    · rw [if_pos h]
      rcases le_abs'.mp h with h' | h'
      · have h'' : u ≤ -(lin v x - mn v) := by linarith
        rw [if_pos h'']
        split_ifs <;> norm_num
      · rw [if_pos h']
        split_ifs <;> norm_num
    · rw [if_neg h]
      split_ifs <;> norm_num
  calc (∑ x, if u ≤ |lin v x - mn v| then (1 : ℝ) else 0)
      ≤ ∑ x, ((if u ≤ lin v x - mn v then (1 : ℝ) else 0) + (if u ≤ -(lin v x - mn v) then (1 : ℝ) else 0)) :=
        sum_le_sum fun x _ => hpt x
    _ = (∑ x, if u ≤ lin v x - mn v then (1 : ℝ) else 0) +
          ∑ x, (if u ≤ -(lin v x - mn v) then (1 : ℝ) else 0) := sum_add_distrib
    _ ≤ 2 ^ k * exp (-(u ^ 2 / (2 * sg2 v))) + 2 ^ k * exp (-(u ^ 2 / (2 * sg2 v))) := add_le_add h1 h2
    _ = 2 * 2 ^ k * exp (-(u ^ 2 / (2 * sg2 v))) := by ring

/-- Thresholds that are not near are rarely cut. -/
theorem nonnear_bound (P : Prm) (hP : P.OK) (hM2 : P.M ^ 2 = 12 * Real.log k) (hlog : 0 ≤ Real.log k)
    (hV : 10000 ≤ P.Vlo) {v : Fin k → ℝ} (hv : GateC P v) {t r : ℝ} (hnn : ¬ NearC P v t) (hr : r ≤ 2 * P.M) :
    (∑ x, if |t - lin v x| ≤ r then (1 : ℝ) else 0) ≤ 2 * 2 ^ k * exp (-(11 / 2 * Real.log k)) := by
  obtain ⟨hM, hlo, hhi, -⟩ := hv
  set σ := √(∑ i, v i ^ 2) / 2 with hσdef
  have hS : 0 < ∑ i, v i ^ 2 := by linarith [hP.Vlo_pos]
  have hσ2 : σ ^ 2 = sg2 v := by
    rw [hσdef, div_pow, sq_sqrt hS.le]
    unfold sg2
    ring
  have hσ50 : 50 ≤ σ := by
    rw [hσdef, le_div_iff₀ (by norm_num)]
    rw [show (50 : ℝ) * 2 = √10000 by rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, sqrt_sq (by norm_num)]; norm_num]
    exact sqrt_le_sqrt (by linarith)
  have hsg : 0 < sg2 v := by rw [← hσ2]; positivity
  have hM0 := hP.M_nonneg
  have hnear : σ * P.M < |t - mn v| := by
    unfold NearC at hnn
    push_neg at hnn
    exact hnn
  set u := P.M * (σ - 2) with hu
  have hu0 : 0 ≤ u := mul_nonneg hM0 (by linarith)
  have hpt : ∀ x, (if |t - lin v x| ≤ r then (1 : ℝ) else 0) ≤ if u ≤ |lin v x - mn v| then (1 : ℝ) else 0 := by
    intro x
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      have := abs_sub_abs_le_abs_sub (t - mn v) (t - lin v x)
      have e : t - mn v - (t - lin v x) = lin v x - mn v := by ring
      rw [e] at this
      nlinarith
    · norm_num
    · exact le_rfl
  refine (sum_le_sum fun x _ => hpt x).trans ((hoeffding v hsg hu0).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp, neg_le_neg_iff, ← hσ2, hu]
  rw [le_div_iff₀ (by positivity)]
  have h1 : (σ - 2) ^ 2 ≥ 11 / 12 * σ ^ 2 := by nlinarith
  have e : (P.M * (σ - 2)) ^ 2 = 12 * Real.log k * (σ - 2) ^ 2 := by rw [mul_pow, hM2]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 12 * Real.log k)]

theorem ipx_eq_lin (v : Fin k → ℝ) (x : BVec k) : ipx v x = lin v x := rfl

theorem nearRD_iff (P : Prm) (hM : P.M = √(12 * Real.log k)) (v : Fin k → ℝ) (t : ℝ) :
    IsNearRD k v t ↔ NearC P v t := by
  unfold IsNearRD NearC mn
  rw [hM]

theorem EX_cast_card {N : ℕ} (p : Fin N → BVec k → Prop) [∀ l x, Decidable (p l x)] :
    EX (fun x => (((univ.filter fun l => p l x).card : ℕ) : ℝ)) =
      ∑ l, (∑ x, if p l x then (1 : ℝ) else 0) / 2 ^ k := by
  unfold EX
  simp_rw [natCast_card_filter]
  rw [sum_comm, sum_div]

theorem ite_mul_ite_one (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : ℝ) else 0) * (if q then (1 : ℝ) else 0) = if p ∧ q then (1 : ℝ) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem EX_cast_card_sq {N : ℕ} (p : Fin N → BVec k → Prop) [∀ l x, Decidable (p l x)] :
    EX (fun x => (((univ.filter fun l => p l x).card : ℕ) : ℝ) ^ 2) =
      ∑ l, ∑ l', (∑ x, if p l x ∧ p l' x then (1 : ℝ) else 0) / 2 ^ k := by
  unfold EX
  simp_rw [natCast_card_filter, sq, sum_mul_sum, ite_mul_ite_one]
  rw [sum_comm, sum_div]
  congr 1
  funext l
  rw [sum_comm, sum_div]

/-- **Cut statistics for good directions.** -/
theorem cutstats_of_good {N : ℕ} (P : Prm) (hP : P.OK) (hM : P.M = √(12 * Real.log k))
    (hlog : 0 ≤ Real.log k) (hV : 10000 ≤ P.Vlo) (hr0 : 0 < rStar k) {e : ℝ} (he0 : 0 ≤ e)
    (hF : 1 - e ≤ P.Fk) (hG : P.Gk ≤ 1 + e)
    (hsmall : (N : ℝ) * (2 * exp (-(11 / 2 * Real.log k))) ≤ rStar k / k)
    (v : Fin N → Fin k → ℝ) (hv : ∀ l, GateC P (v l)) (hpair : ∀ l l', l ≠ l' → PairC P (v l) (v l'))
    (hr : ∀ l, 2 ≤ rho univ (v l) ∧ rho univ (v l) ≤ rStar k) (hrM : ∀ l, rho univ (v l) ≤ 2 * P.M) :
    CutStatsGood k e v := by
  have hM2 : P.M ^ 2 = 12 * Real.log k := by rw [hM, sq_sqrt (by linarith)]
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨hr, fun t => ⟨?_, ?_⟩⟩
  · -- (G1)
    unfold aCnt bCnt
    have ha := EX_cast_card (k := k)
      (fun l x => -(rho univ (v l)) < t l - ipx (v l) x ∧ t l - ipx (v l) x ≤ rho univ (v l))
    have hb := EX_cast_card (k := k) (fun l x => IsNearRD k (v l) (t l) ∧ |t l - ipx (v l) x| ≤ 1)
    beta_reduce at ha hb
    rw [ha, hb]
    have hl : ∀ l, (1 - e) * (1 / rStar k) * ((∑ x, if (-(rho univ (v l)) < t l - ipx (v l) x ∧
        t l - ipx (v l) x ≤ rho univ (v l)) then (1 : ℝ) else 0) / 2 ^ k) ≤
        (∑ x, if (IsNearRD k (v l) (t l) ∧ |t l - ipx (v l) x| ≤ 1) then (1 : ℝ) else 0) / 2 ^ k +
          1 / rStar k * (2 * exp (-(11 / 2 * Real.log k))) := by
      intro l
      set r := rho univ (v l)
      have hA : (∑ x, if (-r < t l - ipx (v l) x ∧ t l - ipx (v l) x ≤ r) then (1 : ℝ) else 0) ≤
          ∑ x, if |t l - lin (v l) x| ≤ r then (1 : ℝ) else 0 := by
        refine sum_le_sum fun x _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          rw [abs_le, ← ipx_eq_lin]
          exact ⟨h1.1.le, h1.2⟩
        · norm_num
        · exact le_rfl
      have hA0 : 0 ≤ ∑ x, if (-r < t l - ipx (v l) x ∧ t l - ipx (v l) x ≤ r) then (1 : ℝ) else 0 :=
        sum_nonneg fun x _ => by split_ifs <;> norm_num
      have hrs : 0 < rStar k := hr0
      by_cases hn : NearC P (v l) (t l)
      · have hB : (∑ x, if (IsNearRD k (v l) (t l) ∧ |t l - ipx (v l) x| ≤ 1) then (1 : ℝ) else 0) =
            ∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          rw [ipx_eq_lin]
          simp only [(nearRD_iff P hM (v l) (t l)).mpr hn, true_and]
        rw [hB]
        have hA1 := gate_A1 P hP (hv l) hn (r := r) (by linarith [(hr l).1]) (hrM l)
        have hr1 : 0 < r := by linarith [(hr l).1]
        have hext : 0 ≤ 1 / rStar k * (2 * exp (-(11 / 2 * Real.log k))) := by positivity
        rcases le_or_gt (1 - e) 0 with he | he
        · have : (1 - e) * (1 / rStar k) * ((∑ x, if (-r < t l - ipx (v l) x ∧ t l - ipx (v l) x ≤ r)
              then (1 : ℝ) else 0) / 2 ^ k) ≤ 0 := by
            apply mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg he (by positivity))
            positivity
          have : 0 ≤ (∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0) / 2 ^ k :=
            div_nonneg (sum_nonneg fun x _ => by split_ifs <;> norm_num) h2k.le
          linarith
        · -- (1 - e)/r* · A ≤ Fk/r · Ar ≤ #{|.| ≤ 1}
          have h1 : (1 - e) * (1 / rStar k) ≤ P.Fk * (1 / r) := by
            apply mul_le_mul hF (one_div_le_one_div_of_le hr1 (hr l).2) (by positivity)
              (by linarith)
          have hAr0 : 0 ≤ ∑ x, if |t l - lin (v l) x| ≤ r then (1 : ℝ) else 0 :=
            sum_nonneg fun x _ => by split_ifs <;> norm_num
          have h2 : P.Fk * (1 / r) * (∑ x, if |t l - lin (v l) x| ≤ r then (1 : ℝ) else 0) ≤
              ∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0 := by
            rw [mul_comm P.Fk, mul_assoc, one_div, inv_mul_le_iff₀ hr1]
            exact hA1
          have h3 : (1 - e) * (1 / rStar k) * (∑ x, if (-r < t l - ipx (v l) x ∧ t l - ipx (v l) x ≤ r)
              then (1 : ℝ) else 0) ≤ ∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0 := by
            calc _ ≤ P.Fk * (1 / r) * (∑ x, if (-r < t l - ipx (v l) x ∧ t l - ipx (v l) x ≤ r)
                  then (1 : ℝ) else 0) := mul_le_mul_of_nonneg_right h1 hA0
              _ ≤ P.Fk * (1 / r) * (∑ x, if |t l - lin (v l) x| ≤ r then (1 : ℝ) else 0) := by
                  have : 0 ≤ P.Fk * (1 / r) := le_trans (by positivity) h1
                  exact mul_le_mul_of_nonneg_left hA this
              _ ≤ _ := h2
          have h4 : (1 - e) * (1 / rStar k) * ((∑ x, if (-r < t l - ipx (v l) x ∧ t l - ipx (v l) x ≤ r)
              then (1 : ℝ) else 0) / 2 ^ k) ≤ (∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0) / 2 ^ k := by
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right h3 h2k.le
          linarith
      · have hB : (∑ x, if (IsNearRD k (v l) (t l) ∧ |t l - ipx (v l) x| ≤ 1) then (1 : ℝ) else 0) = 0 := by
          refine sum_eq_zero fun x _ => ?_
          rw [if_neg]
          rintro ⟨h1, -⟩
          exact hn ((nearRD_iff P hM (v l) (t l)).mp h1)
        rw [hB, zero_div, zero_add]
        have hnn := nonnear_bound P hP hM2 hlog hV (hv l) hn (hrM l) (t := t l)
        have h1 : (1 - e) * (1 / rStar k) ≤ 1 / rStar k := by
          have : 0 ≤ 1 / rStar k := by positivity
          nlinarith
        calc (1 - e) * (1 / rStar k) * ((∑ x, if (-r < t l - ipx (v l) x ∧ t l - ipx (v l) x ≤ r)
              then (1 : ℝ) else 0) / 2 ^ k)
            ≤ 1 / rStar k * ((∑ x, if (-r < t l - ipx (v l) x ∧ t l - ipx (v l) x ≤ r)
              then (1 : ℝ) else 0) / 2 ^ k) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ 1 / rStar k * ((2 * 2 ^ k * exp (-(11 / 2 * Real.log k))) / 2 ^ k) := by
              gcongr
              exact hA.trans hnn
          _ = 1 / rStar k * (2 * exp (-(11 / 2 * Real.log k))) := by
              congr 1
              field_simp
    have hsum := sum_le_sum fun l (_ : l ∈ Finset.univ) => hl l
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h5 : (N : ℝ) * (1 / rStar k * (2 * exp (-(11 / 2 * Real.log k)))) ≤ 1 / k := by
      rw [show (N : ℝ) * (1 / rStar k * (2 * exp (-(11 / 2 * Real.log k)))) =
        ((N : ℝ) * (2 * exp (-(11 / 2 * Real.log k)))) / rStar k by ring, div_le_iff₀ hr0]
      calc (N : ℝ) * (2 * exp (-(11 / 2 * Real.log k))) ≤ rStar k / k := hsmall
        _ = 1 / k * rStar k := by ring
    linarith
  · -- (G2)
    unfold bCnt
    have ha := EX_cast_card_sq (k := k) (fun l x => IsNearRD k (v l) (t l) ∧ |t l - ipx (v l) x| ≤ 1)
    have hb := EX_cast_card (k := k) (fun l x => IsNearRD k (v l) (t l) ∧ |t l - ipx (v l) x| ≤ 1)
    beta_reduce at ha hb
    rw [ha, hb]
    set p : Fin N → BVec k → Prop := fun l x => IsNearRD k (v l) (t l) ∧ |t l - ipx (v l) x| ≤ 1 with hp
    set B : Fin N → ℝ := fun l => (∑ x, if p l x then (1 : ℝ) else 0) / 2 ^ k with hB
    have hB0 : ∀ l, 0 ≤ B l := fun l => div_nonneg (sum_nonneg fun x _ => by split_ifs <;> norm_num) h2k.le
    have hC : ∀ l l', (∑ x, if p l x ∧ p l' x then (1 : ℝ) else 0) / 2 ^ k ≤
        (if l = l' then B l else 0) + (1 + e) * (B l * B l') := by
      intro l l'
      by_cases hll : l = l'
      · subst hll
        rw [if_pos rfl]
        have : (∑ x, if p l x ∧ p l x then (1 : ℝ) else 0) / 2 ^ k = B l := by
          rw [hB]
          congr 1
          refine sum_congr rfl fun x _ => ?_
          simp only [and_self]
        rw [this]
        have := hB0 l
        nlinarith
      · rw [if_neg hll, zero_add]
        by_cases hn : NearC P (v l) (t l) ∧ NearC P (v l') (t l')
        · have hA3 := gate_A3 P hP (hv l) (hv l') (hpair l l' hll) hn.1 hn.2
          have hn1 := (nearRD_iff P hM (v l) (t l)).mpr hn.1
          have hn2 := (nearRD_iff P hM (v l') (t l')).mpr hn.2
          have e1 : (∑ x, if p l x ∧ p l' x then (1 : ℝ) else 0) =
              ∑ x, if |t l - lin (v l) x| ≤ 1 ∧ |t l' - lin (v l') x| ≤ 1 then (1 : ℝ) else 0 := by
            refine sum_congr rfl fun x _ => ?_
            simp only [hp, hn1, hn2, true_and, ipx_eq_lin]
          have e2 : B l = (∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0) / 2 ^ k := by
            simp only [hB]
            congr 1
            refine sum_congr rfl fun x _ => ?_
            simp only [hp, hn1, true_and, ipx_eq_lin]
          have e3 : B l' = (∑ x, if |t l' - lin (v l') x| ≤ 1 then (1 : ℝ) else 0) / 2 ^ k := by
            simp only [hB]
            congr 1
            refine sum_congr rfl fun x _ => ?_
            simp only [hp, hn2, true_and, ipx_eq_lin]
          rw [e1, e2, e3]
          have hpos : 0 ≤ (∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0) *
              (∑ x, if |t l' - lin (v l') x| ≤ 1 then (1 : ℝ) else 0) :=
            mul_nonneg (sum_nonneg fun x _ => by split_ifs <;> norm_num)
              (sum_nonneg fun x _ => by split_ifs <;> norm_num)
          rw [div_le_iff₀ h2k]
          have e4 : (1 + e) * ((∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0) / 2 ^ k *
              ((∑ x, if |t l' - lin (v l') x| ≤ 1 then (1 : ℝ) else 0) / 2 ^ k)) * 2 ^ k =
              (1 + e) * ((∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0) *
              (∑ x, if |t l' - lin (v l') x| ≤ 1 then (1 : ℝ) else 0)) / 2 ^ k := by
            field_simp
          rw [e4, le_div_iff₀ h2k]
          calc (∑ x, if |t l - lin (v l) x| ≤ 1 ∧ |t l' - lin (v l') x| ≤ 1 then (1 : ℝ) else 0) * 2 ^ k
              = 2 ^ k * (∑ x, if |t l - lin (v l) x| ≤ 1 ∧ |t l' - lin (v l') x| ≤ 1 then (1 : ℝ) else 0) := by
                ring
            _ ≤ P.Gk * ((∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0) *
                (∑ x, if |t l' - lin (v l') x| ≤ 1 then (1 : ℝ) else 0)) := hA3
            _ ≤ (1 + e) * ((∑ x, if |t l - lin (v l) x| ≤ 1 then (1 : ℝ) else 0) *
                (∑ x, if |t l' - lin (v l') x| ≤ 1 then (1 : ℝ) else 0)) := mul_le_mul_of_nonneg_right hG hpos
        · have hz : (∑ x, if p l x ∧ p l' x then (1 : ℝ) else 0) = 0 := by
            refine sum_eq_zero fun x _ => ?_
            rw [if_neg]
            rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
            exact hn ⟨(nearRD_iff P hM (v l) (t l)).mp h1, (nearRD_iff P hM (v l') (t l')).mp h2⟩
          rw [hz, zero_div]
          have := mul_nonneg (hB0 l) (hB0 l')
          nlinarith
    have hsum : ∑ l, ∑ l', (∑ x, if p l x ∧ p l' x then (1 : ℝ) else 0) / 2 ^ k ≤
        ∑ l, B l + (1 + e) * (∑ l, B l) ^ 2 := by
      calc ∑ l, ∑ l', (∑ x, if p l x ∧ p l' x then (1 : ℝ) else 0) / 2 ^ k
          ≤ ∑ l, ∑ l', ((if l = l' then B l else 0) + (1 + e) * (B l * B l')) :=
            sum_le_sum fun l _ => sum_le_sum fun l' _ => hC l l'
        _ = ∑ l, B l + (1 + e) * (∑ l, B l) ^ 2 := by
            simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]
            rw [sq, sum_mul_sum, mul_sum]
            congr 1
            refine sum_congr rfl fun l _ => ?_
            rw [mul_sum]
    show ∑ l, ∑ l', (∑ x, if p l x ∧ p l' x then (1 : ℝ) else 0) / 2 ^ k - (∑ l, B l) ^ 2 ≤
      ∑ l, B l + e * (∑ l, B l) ^ 2
    nlinarith

end RDG

end EpRigidity
