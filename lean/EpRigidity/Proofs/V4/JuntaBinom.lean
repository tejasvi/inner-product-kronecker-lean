import EpRigidity.Proofs.V4.JuntaCount

/-!
# A binomial estimate on a fiber

For `(x, y)` in the fiber of `(x₀, y₀)` over `G'` (with `|G'| = g`) let `n_{ab}` be the sizes of the
quarters of `G'` and `R = n₁₁ n₀₀ / ((n₁₀ + 1)(n₀₁ + 1))`. Then
`∑_{fiber} |R − 1| ≤ 4 √2 · 4^g / √(g + 1)` (`sum_fiber_abs_Rq_sub_one_le`).

Fix `x` and let `S = {i ∈ G' : x_i = 1}`, `m = |S|`. Then `R = α_m(u) α_{g−m}(s)` with
`α_m(u) = u / (m − u + 1)`, `u = |{i ∈ S : y_i = 1}|` and `s = |{i ∈ G' ∖ S : y_i = 0}|`, and `u`, `s`
depend on disjoint sets of coordinates of `y` (`sum_split`). From `C(m, u) α_m(u) = C(m, u − 1)`
and unimodality of `u ↦ C(m, u)`, `∑_u C(m, u) |α_m(u) − 1| ≤ 2 C(m, ⌊m/2⌋)` and
`∑_u C(m, u) α_m(u) ≤ 2^m`. With `|αβ − 1| ≤ |α − 1| β + |β − 1|` this gives
`∑_{fiber} |R − 1| ≤ 4 ∑_m C(g, m) C(m, ⌊m/2⌋) 2^{g−m}`, and `(m + 1) C(m, ⌊m/2⌋)² ≤ 4^m` together
with `∑_m C(g, m)/(m + 1) ≤ 2^{g+1}/(g + 1)` bounds the last sum by `√2 · 4^g / √(g + 1)`.
-/

open Finset

namespace EpRigidity

namespace JuntaBinom

open TP Classical

variable {k : ℕ}

/-! ## Binomial sums -/

/-- `α_m(u) = u / (m − u + 1)`. -/
noncomputable def ratio (m u : ℕ) : ℝ := (u : ℝ) / (((m - u : ℕ) : ℝ) + 1)

theorem ratio_nonneg (m u : ℕ) : 0 ≤ ratio m u := by
  unfold ratio; positivity

theorem choose_mul_ratio_succ {m v : ℕ} (hv : v < m) :
    (m.choose (v + 1) : ℝ) * ratio m (v + 1) = m.choose v := by
  unfold ratio
  have h := Nat.choose_succ_right_eq m v
  have e : (((m - (v + 1) : ℕ) : ℝ) + 1) = ((m - v : ℕ) : ℝ) := by
    have : m - (v + 1) + 1 = m - v := by omega
    rw [← this]; push_cast; ring
  have hne : ((m - v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - v ≠ 0 by omega)
  rw [e, mul_div_assoc', div_eq_iff hne]
  exact_mod_cast h

/-- For a sequence increasing up to `p` and decreasing afterwards the total variation telescopes. -/
theorem sum_abs_sub_unimodal (f : ℕ → ℝ) (p : ℕ) (hup : ∀ v, v < p → f v ≤ f (v + 1))
    (hdown : ∀ v, p ≤ v → f (v + 1) ≤ f v) {n : ℕ} (hn : p ≤ n) :
    ∑ v ∈ range n, |f (v + 1) - f v| = 2 * f p - f 0 - f n := by
  have hlow : ∀ n, n ≤ p → ∑ v ∈ range n, |f (v + 1) - f v| = f n - f 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ, ih (by omega), abs_of_nonneg (sub_nonneg.mpr (hup n (by omega)))]
      ring
  induction n, hn using Nat.le_induction with
  | base => rw [hlow p le_rfl]; ring
  | succ n hpn ih =>
    rw [sum_range_succ, ih, abs_of_nonpos (sub_nonpos.mpr (hdown n hpn))]
    ring

theorem choose_succ_le_of_half_le {m v : ℕ} (h : m / 2 ≤ v) : m.choose (v + 1) ≤ m.choose v := by
  have e := Nat.choose_succ_right_eq m v
  have h1 : m - v ≤ v + 1 := by omega
  have : m.choose (v + 1) * (v + 1) ≤ m.choose v * (v + 1) := by
    rw [e]; exact Nat.mul_le_mul_left _ h1
  exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos v)

/-- `∑_u C(m, u) |α_m(u) − 1| ≤ 2 C(m, ⌊m/2⌋)`. -/
theorem sum_choose_abs_ratio_sub_one_le (m : ℕ) :
    ∑ u ∈ range (m + 1), (m.choose u : ℝ) * |ratio m u - 1| ≤ 2 * m.choose (m / 2) := by
  rw [sum_range_succ']
  have h0 : (m.choose 0 : ℝ) * |ratio m 0 - 1| = 1 := by simp [ratio]
  have hv : ∀ v ∈ range m, (m.choose (v + 1) : ℝ) * |ratio m (v + 1) - 1| =
      |(m.choose (v + 1) : ℝ) - m.choose v| := by
    intro v hv
    have hc : (0 : ℝ) ≤ m.choose (v + 1) := Nat.cast_nonneg _
    have e : (m.choose (v + 1) : ℝ) * |ratio m (v + 1) - 1| =
        |(m.choose (v + 1) : ℝ) * (ratio m (v + 1) - 1)| := by
      rw [abs_mul, abs_of_nonneg hc]
    rw [e, mul_sub, mul_one, choose_mul_ratio_succ (mem_range.mp hv), abs_sub_comm]
  rw [sum_congr rfl hv, h0]
  have ht := sum_abs_sub_unimodal (fun v => (m.choose v : ℝ)) (m / 2)
    (fun v hv => by exact_mod_cast Nat.choose_le_succ_of_lt_half_left hv)
    (fun v hv => by exact_mod_cast choose_succ_le_of_half_le hv) (Nat.div_le_self m 2)
  rw [ht, Nat.choose_zero_right, Nat.choose_self]
  push_cast
  linarith

/-- `∑_u C(m, u) α_m(u) ≤ 2^m`. -/
theorem sum_choose_mul_ratio_le (m : ℕ) :
    ∑ u ∈ range (m + 1), (m.choose u : ℝ) * ratio m u ≤ 2 ^ m := by
  rw [sum_range_succ']
  have h0 : (m.choose 0 : ℝ) * ratio m 0 = 0 := by simp [ratio]
  rw [h0, add_zero, sum_congr rfl (fun v hv => choose_mul_ratio_succ (mem_range.mp hv))]
  have h2 : ∑ v ∈ range (m + 1), (m.choose v : ℝ) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [sum_range_succ] at h2
  have : (0 : ℝ) ≤ m.choose m := Nat.cast_nonneg _
  linarith

theorem centralBinom_sq_le (n : ℕ) : (2 * n + 1) * n.centralBinom ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Nat.succ_mul_centralBinom_succ n
    have h1 : (2 * n + 3) * (2 * n + 1) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    have key : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      calc (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2)
          = (2 * n + 3) * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
        _ = 4 * ((2 * n + 3) * (2 * n + 1)) * ((2 * n + 1) * n.centralBinom ^ 2) := by
          rw [e]; ring
        _ ≤ 4 * (4 * (n + 1) ^ 2) * 16 ^ n := by gcongr
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- `(m + 1) C(m, ⌊m/2⌋)² ≤ 4^m`. -/
theorem choose_half_sq_le (m : ℕ) : (m + 1) * m.choose (m / 2) ^ 2 ≤ 4 ^ m := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · have e : 2 * n / 2 = n := by omega
    have e4 : (4 : ℕ) ^ (2 * n) = 16 ^ n := by rw [pow_mul]; norm_num
    rw [e, ← Nat.centralBinom_eq_two_mul_choose, e4]
    exact centralBinom_sq_le n
  · have e : (2 * n + 1) / 2 = n := by omega
    rw [e]
    have e1 := Nat.choose_mul_succ_eq (2 * n) n
    have e2 : 2 * n + 1 - n = n + 1 := by omega
    rw [e2, ← Nat.centralBinom_eq_two_mul_choose] at e1
    have h := centralBinom_sq_le n
    have h4 : (4 : ℕ) ^ (2 * n + 1) = 4 * 16 ^ n := by
      rw [pow_succ, pow_mul]; norm_num; ring
    have h5 : 2 * (n + 1) * (2 * n + 1) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    have key : (n + 1) ^ 2 * ((2 * n + 1 + 1) * (2 * n + 1).choose n ^ 2) ≤
        (n + 1) ^ 2 * 4 ^ (2 * n + 1) := by
      calc (n + 1) ^ 2 * ((2 * n + 1 + 1) * (2 * n + 1).choose n ^ 2)
          = 2 * (n + 1) * ((2 * n + 1).choose n * (n + 1)) ^ 2 := by ring
        _ = 2 * (n + 1) * (2 * n + 1) * ((2 * n + 1) * n.centralBinom ^ 2) := by
          rw [← e1]; ring
        _ ≤ 2 * (n + 1) * (2 * n + 1) * 16 ^ n := by gcongr
        _ ≤ 4 * (n + 1) ^ 2 * 16 ^ n := by gcongr
        _ = (n + 1) ^ 2 * 4 ^ (2 * n + 1) := by rw [h4]; ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- `∑_m C(n, m)/(m + 1) ≤ 2^{n+1}/(n + 1)`. -/
theorem sum_choose_div_succ_le (n : ℕ) :
    ∑ m ∈ range (n + 1), (n.choose m : ℝ) / (m + 1) ≤ 2 ^ (n + 1) / (n + 1) := by
  have e : ∀ m ∈ range (n + 1), (n.choose m : ℝ) / (m + 1) =
      ((n + 1).choose (m + 1) : ℝ) / (n + 1) := by
    intro m _
    have h := Nat.add_one_mul_choose_eq n m
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have h' : ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) =
        ((n + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  rw [sum_congr rfl e, ← sum_div]
  gcongr
  have h := Nat.sum_range_choose (n + 1)
  rw [sum_range_succ', Nat.choose_zero_right] at h
  have h' : ∑ m ∈ range (n + 1), ((n + 1).choose (m + 1) : ℝ) + 1 = 2 ^ (n + 1) := by
    exact_mod_cast h
  linarith

/-- `∑_m C(n, m) C(m, ⌊m/2⌋) 2^{n−m} ≤ √2 · 4^n / √(n + 1)`. -/
theorem sum_choose_central_le (n : ℕ) :
    ∑ m ∈ range (n + 1), (n.choose m : ℝ) * m.choose (m / 2) * 2 ^ (n - m) ≤
      4 ^ n * Real.sqrt 2 / Real.sqrt (n + 1) := by
  set c : ℕ → ℝ := fun m => (m.choose (m / 2) : ℝ) / 2 ^ m with hc
  have hterm : ∀ m ∈ range (n + 1), (n.choose m : ℝ) * m.choose (m / 2) * 2 ^ (n - m) =
      2 ^ n * ((n.choose m : ℝ) * c m) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have e : (2 : ℝ) ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [hc, e]
    field_simp
  have hc2 : ∀ m : ℕ, ((n : ℝ) + 1) * c m ^ 2 ≤ (n + 1) / (m + 1) := by
    intro m
    have h : ((m + 1 : ℕ) : ℝ) * (m.choose (m / 2) : ℝ) ^ 2 ≤ ((4 ^ m : ℕ) : ℝ) := by
      exact_mod_cast choose_half_sq_le m
    push_cast at h
    have e4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hcm : c m ^ 2 * (m + 1) ≤ 1 := by
      rw [hc]
      simp only
      rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity), ← e4]
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  set s := Real.sqrt (n + 1) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  set r := Real.sqrt 2 with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum : ∑ m ∈ range (n + 1), (n.choose m : ℝ) * c m * (2 * r * s) ≤ 4 * 2 ^ n := by
    have h1 : ∀ m ∈ range (n + 1), (n.choose m : ℝ) * c m * (2 * r * s) ≤
        (n.choose m : ℝ) * 2 + (n + 1) * ((n.choose m : ℝ) / (m + 1)) := by
      intro m _
      have hC : (0 : ℝ) ≤ n.choose m := Nat.cast_nonneg _
      have h2 : 2 * r * s * c m ≤ 2 + (n + 1) * c m ^ 2 := by
        nlinarith [sq_nonneg (r - s * c m)]
      have h3 := hc2 m
      have h4 : 2 * r * s * c m ≤ 2 + (n + 1) / (m + 1) := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hC
      have e : (n.choose m : ℝ) * (2 + (n + 1) / (m + 1)) =
          (n.choose m : ℝ) * 2 + (n + 1) * ((n.choose m : ℝ) / (m + 1)) := by ring
      nlinarith
    calc ∑ m ∈ range (n + 1), (n.choose m : ℝ) * c m * (2 * r * s)
        ≤ ∑ m ∈ range (n + 1), ((n.choose m : ℝ) * 2 + (n + 1) * ((n.choose m : ℝ) / (m + 1))) :=
          sum_le_sum h1
      _ = (∑ m ∈ range (n + 1), (n.choose m : ℝ)) * 2 +
            (n + 1) * ∑ m ∈ range (n + 1), (n.choose m : ℝ) / (m + 1) := by
          rw [sum_add_distrib, sum_mul, mul_sum]
      _ ≤ 2 ^ n * 2 + (n + 1) * (2 ^ (n + 1) / (n + 1)) := by
          have e : ∑ m ∈ range (n + 1), (n.choose m : ℝ) = 2 ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [e]
          gcongr
          exact sum_choose_div_succ_le n
      _ = 4 * 2 ^ n := by field_simp; ring
  rw [sum_congr rfl hterm, ← mul_sum]
  set S := ∑ m ∈ range (n + 1), (n.choose m : ℝ) * c m with hSdef
  have hS : 2 * r * s * S ≤ 4 * 2 ^ n := by
    rw [hSdef, mul_sum]
    calc ∑ i ∈ range (n + 1), 2 * r * s * ((n.choose i : ℝ) * c i)
        = ∑ m ∈ range (n + 1), (n.choose m : ℝ) * c m * (2 * r * s) := by
          apply sum_congr rfl; intro m _; ring
      _ ≤ 4 * 2 ^ n := hsum
  have hSs : s * S ≤ r * 2 ^ n := by
    have h := mul_le_mul_of_nonneg_left hS hr0.le
    have e : r * (2 * r * s * S) = 4 * (s * S) := by
      rw [show r * (2 * r * s * S) = 2 * r ^ 2 * (s * S) by ring, hr2]; ring
    rw [e] at h
    linarith
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [le_div_iff₀ hs0]
  calc 2 ^ n * S * s = 2 ^ n * (s * S) := by ring
    _ ≤ 2 ^ n * (r * 2 ^ n) := by gcongr
    _ = 4 ^ n * r := by rw [h4]; ring

/-- `B_g(m) = 2 C(m, ⌊m/2⌋) 2^{g−m} + 2^m · 2 C(g − m, ⌊(g − m)/2⌋)`. -/
noncomputable def bndR (g m : ℕ) : ℝ :=
  2 * m.choose (m / 2) * 2 ^ (g - m) + 2 ^ m * (2 * (g - m).choose ((g - m) / 2))

/-- `∑_m C(g, m) B_g(m) ≤ 4 √2 · 4^g / √(g + 1)`. -/
theorem sum_bnd_le (g : ℕ) :
    ∑ m ∈ range (g + 1), (g.choose m : ℝ) * bndR g m ≤
      4 * (4 ^ g * Real.sqrt 2 / Real.sqrt (g + 1)) := by
  unfold bndR
  have hrefl : ∑ m ∈ range (g + 1),
      (g.choose m : ℝ) * (2 ^ m * (2 * (g - m).choose ((g - m) / 2))) =
      ∑ m ∈ range (g + 1), 2 * ((g.choose m : ℝ) * m.choose (m / 2) * 2 ^ (g - m)) := by
    rw [← sum_range_reflect (fun m => (g.choose m : ℝ) * (2 ^ m * (2 * (g - m).choose ((g - m) / 2))))
      (g + 1)]
    apply sum_congr rfl
    intro m hm
    have hmg : m ≤ g := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have e1 : g + 1 - 1 - m = g - m := by omega
    have e2 : g - (g - m) = m := by omega
    rw [e1, e2, Nat.choose_symm hmg]
    ring
  have hsplit : ∑ m ∈ range (g + 1), (g.choose m : ℝ) * (2 * m.choose (m / 2) * 2 ^ (g - m) +
        2 ^ m * (2 * (g - m).choose ((g - m) / 2))) =
      2 * ∑ m ∈ range (g + 1), (g.choose m : ℝ) * m.choose (m / 2) * 2 ^ (g - m) +
      ∑ m ∈ range (g + 1), (g.choose m : ℝ) * (2 ^ m * (2 * (g - m).choose ((g - m) / 2))) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    ring
  rw [hsplit, hrefl, ← mul_sum]
  have := sum_choose_central_le g
  linarith

/-! ## Splitting the coordinates of `y` -/

theorem fin2_ne_one {b : Fin 2} : ¬ b = 1 ↔ b = 0 := by
  rcases FrameBasic.fin2_cases b with h | h <;> simp [h]

theorem fin2_ne_zero {b : Fin 2} : ¬ b = 0 ↔ b = 1 := by
  rcases FrameBasic.fin2_cases b with h | h <;> simp [h]

/-- For `G = S ∪ S'` (disjoint) the vectors with a fixed outside of `G` correspond to the pairs
`(T₁, T₂)` with `T₁ ⊆ S`, `T₂ ⊆ S'`, via `T₁ = {i ∈ S : y_i = 1}` and `T₂ = {i ∈ S' : y_i = 0}`. -/
theorem sum_split {G S S' : Finset (Fin k)} (hd : Disjoint S S') (hu : S ∪ S' = G) (y₀ : BVec k)
    (g : Finset (Fin k) → Finset (Fin k) → ℝ) :
    ∑ y ∈ (univ.filter fun y : BVec k => ∀ i, i ∉ G → y i = y₀ i),
        g (S.filter fun i => y i = 1) (S'.filter fun i => y i = 0) =
      ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S'.powerset, g T₁ T₂ := by
  rw [← sum_product (s := S.powerset) (t := S'.powerset) (f := fun p => g p.1 p.2)]
  have hSG : ∀ i ∈ S, i ∈ G := fun i hi => hu ▸ mem_union_left _ hi
  have hS'G : ∀ i ∈ S', i ∈ G := fun i hi => hu ▸ mem_union_right _ hi
  refine sum_nbij' (fun y => (S.filter fun i => y i = 1, S'.filter fun i => y i = 0))
    (fun p => (fun i => if i ∈ p.1 then 1 else if i ∈ S' \ p.2 then 1 else if i ∈ G then 0
      else y₀ i : BVec k))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y _
    simp only [mem_product, mem_powerset]
    exact ⟨filter_subset _ _, filter_subset _ _⟩
  · rintro ⟨T₁, T₂⟩ hp
    simp only [mem_product, mem_powerset] at hp
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    have h1 : i ∉ T₁ := fun h => hi (hSG i (hp.1 h))
    have h2 : i ∉ S' \ T₂ := fun h => hi (hS'G i (mem_sdiff.mp h).1)
    simp [h1, h2, hi]
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    funext i
    by_cases hiS : i ∈ S
    · have hiS' : i ∉ S' := disjoint_left.mp hd hiS
      rcases FrameBasic.fin2_cases (y i) with h | h <;> simp [hiS, hiS', h, hSG i hiS]
    · by_cases hiS' : i ∈ S'
      · rcases FrameBasic.fin2_cases (y i) with h | h <;> simp [hiS, hiS', h, hS'G i hiS']
      · have hiG : i ∉ G := by rw [← hu]; simp [hiS, hiS']
        simp [hiS, hiS', hiG, hy i hiG]
  · rintro ⟨T₁, T₂⟩ hp
    simp only [mem_product, mem_powerset] at hp
    simp only [Prod.mk.injEq]
    constructor
    · ext i
      simp only [mem_filter]
      constructor
      · rintro ⟨hiS, h⟩
        by_contra hT
        have : i ∉ S' := disjoint_left.mp hd hiS
        simp [hT, this, hSG i hiS] at h
      · intro hT
        exact ⟨hp.1 hT, by simp [hT]⟩
    · ext i
      simp only [mem_filter]
      constructor
      · rintro ⟨hiS', h⟩
        by_contra hT
        have : i ∉ T₁ := fun h' => disjoint_left.mp hd (hp.1 h') hiS'
        simp [this, hiS', hT] at h
      · intro hT
        have hiS' := hp.2 hT
        have : i ∉ T₁ := fun h' => disjoint_left.mp hd (hp.1 h') hiS'
        exact ⟨hiS', by simp [this, hT, hS'G i hiS']⟩

/-- The `y`-sum for a fixed split `G = S ∪ S'`. -/
theorem sum_split_bound {G S S' : Finset (Fin k)} (hd : Disjoint S S') (hu : S ∪ S' = G)
    (y₀ : BVec k) :
    ∑ y ∈ (univ.filter fun y : BVec k => ∀ i, i ∉ G → y i = y₀ i),
        |ratio S.card (S.filter fun i => y i = 1).card *
          ratio S'.card (S'.filter fun i => y i = 0).card - 1| ≤
      2 * S.card.choose (S.card / 2) * 2 ^ S'.card +
        2 ^ S.card * (2 * S'.card.choose (S'.card / 2)) := by
  rw [sum_split hd hu y₀ (fun T₁ T₂ => |ratio S.card T₁.card * ratio S'.card T₂.card - 1|)]
  have hpt : ∀ a b : ℝ, 0 ≤ b → |a * b - 1| ≤ |a - 1| * b + |b - 1| := by
    intro a b hb
    calc |a * b - 1| = |(a - 1) * b + (b - 1)| := by ring_nf
      _ ≤ |(a - 1) * b| + |b - 1| := abs_add_le _ _
      _ = |a - 1| * b + |b - 1| := by rw [abs_mul, abs_of_nonneg hb]
  have e1 : ∑ T ∈ S.powerset, |ratio S.card T.card - 1| =
      ∑ u ∈ range (S.card + 1), (S.card.choose u : ℝ) * |ratio S.card u - 1| := by
    rw [sum_powerset_apply_card (fun u => |ratio S.card u - 1|)]
    simp [nsmul_eq_mul]
  have e2 : ∑ T ∈ S'.powerset, ratio S'.card T.card =
      ∑ u ∈ range (S'.card + 1), (S'.card.choose u : ℝ) * ratio S'.card u := by
    rw [sum_powerset_apply_card (fun u => ratio S'.card u)]
    simp [nsmul_eq_mul]
  have e3 : ∑ T ∈ S'.powerset, |ratio S'.card T.card - 1| =
      ∑ u ∈ range (S'.card + 1), (S'.card.choose u : ℝ) * |ratio S'.card u - 1| := by
    rw [sum_powerset_apply_card (fun u => |ratio S'.card u - 1|)]
    simp [nsmul_eq_mul]
  have hA := sum_choose_abs_ratio_sub_one_le S.card
  have hB := sum_choose_mul_ratio_le S'.card
  have hC := sum_choose_abs_ratio_sub_one_le S'.card
  rw [← e1] at hA
  rw [← e2] at hB
  rw [← e3] at hC
  have hA0 : 0 ≤ ∑ T ∈ S.powerset, |ratio S.card T.card - 1| :=
    sum_nonneg fun _ _ => abs_nonneg _
  have hB0 : 0 ≤ ∑ T ∈ S'.powerset, ratio S'.card T.card :=
    sum_nonneg fun _ _ => ratio_nonneg _ _
  calc ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S'.powerset,
        |ratio S.card T₁.card * ratio S'.card T₂.card - 1|
      ≤ ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S'.powerset,
        (|ratio S.card T₁.card - 1| * ratio S'.card T₂.card + |ratio S'.card T₂.card - 1|) := by
        gcongr with T₁ _ T₂ _
        exact hpt _ _ (ratio_nonneg _ _)
    _ = (∑ T₁ ∈ S.powerset, |ratio S.card T₁.card - 1|) *
          (∑ T₂ ∈ S'.powerset, ratio S'.card T₂.card) +
        (2 : ℝ) ^ S.card * ∑ T₂ ∈ S'.powerset, |ratio S'.card T₂.card - 1| := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_powerset, nsmul_eq_mul, sum_mul]
        push_cast
        ring
    _ ≤ (2 * S.card.choose (S.card / 2)) * 2 ^ S'.card +
        2 ^ S.card * (2 * S'.card.choose (S'.card / 2)) := by
        gcongr

/-! ## The sum over the fiber -/

/-- `R = n₁₁ n₀₀ / ((n₁₀ + 1)(n₀₁ + 1))` for the quarters of `G'` at `(x, y)`. -/
noncomputable def Rq (G' : Finset (Fin k)) (x y : BVec k) : ℝ :=
  ((JuntaCount.quarter G' x y 1 1).card * (JuntaCount.quarter G' x y 0 0).card : ℝ) /
    (((JuntaCount.quarter G' x y 1 0).card + 1) * ((JuntaCount.quarter G' x y 0 1).card + 1))

theorem Rq_eq (G' : Finset (Fin k)) (x y : BVec k) :
    Rq G' x y = ratio (G'.filter fun i => x i = 1).card
        ((G'.filter fun i => x i = 1).filter fun i => y i = 1).card *
      ratio (G'.filter fun i => x i = 0).card
        ((G'.filter fun i => x i = 0).filter fun i => y i = 0).card := by
  have e11 : JuntaCount.quarter G' x y 1 1 =
      (G'.filter fun i => x i = 1).filter fun i => y i = 1 := by
    ext i; simp [JuntaCount.mem_quarter, and_assoc]
  have e00 : JuntaCount.quarter G' x y 0 0 =
      (G'.filter fun i => x i = 0).filter fun i => y i = 0 := by
    ext i; simp [JuntaCount.mem_quarter, and_assoc]
  have e10 : JuntaCount.quarter G' x y 1 0 =
      (G'.filter fun i => x i = 1).filter fun i => ¬ y i = 1 := by
    ext i; simp only [JuntaCount.mem_quarter, mem_filter, fin2_ne_one, and_assoc]
  have e01 : JuntaCount.quarter G' x y 0 1 =
      (G'.filter fun i => x i = 0).filter fun i => ¬ y i = 0 := by
    ext i; simp only [JuntaCount.mem_quarter, mem_filter, fin2_ne_zero, and_assoc]
  have c1 := card_filter_add_card_filter_not (s := G'.filter fun i => x i = 1) (fun i => y i = 1)
  have c0 := card_filter_add_card_filter_not (s := G'.filter fun i => x i = 0) (fun i => y i = 0)
  have h1 : (G'.filter fun i => x i = 1).card -
      ((G'.filter fun i => x i = 1).filter fun i => y i = 1).card =
      ((G'.filter fun i => x i = 1).filter fun i => ¬ y i = 1).card := by omega
  have h0 : (G'.filter fun i => x i = 0).card -
      ((G'.filter fun i => x i = 0).filter fun i => y i = 0).card =
      ((G'.filter fun i => x i = 0).filter fun i => ¬ y i = 0).card := by omega
  unfold Rq ratio
  rw [e11, e00, e10, e01, h1, h0, div_mul_div_comm]

theorem fiber_eq_product (G' : Finset (Fin k)) (x₀ y₀ : BVec k) :
    JuntaFiber.fiber G' x₀ y₀ = (univ.filter fun x : BVec k => ∀ i, i ∉ G' → x i = x₀ i) ×ˢ
      (univ.filter fun y : BVec k => ∀ i, i ∉ G' → y i = y₀ i) := by
  ext ⟨x, y⟩
  simp only [JuntaFiber.mem_fiber, agreeOut, mem_product, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
  · rintro ⟨h1, h2⟩ i hi
    exact ⟨h1 i hi, h2 i hi⟩

/-- `∑_{fiber} |R − 1| ≤ 4 √2 · 4^{|G'|} / √(|G'| + 1)`. -/
theorem sum_fiber_abs_Rq_sub_one_le (G' : Finset (Fin k)) (x₀ y₀ : BVec k) :
    ∑ z ∈ JuntaFiber.fiber G' x₀ y₀, |Rq G' z.1 z.2 - 1| ≤
      4 * (4 ^ G'.card * Real.sqrt 2 / Real.sqrt (G'.card + 1)) := by
  rw [fiber_eq_product, sum_product]
  have hx : ∀ x : BVec k,
      ∑ y ∈ (univ.filter fun y : BVec k => ∀ i, i ∉ G' → y i = y₀ i), |Rq G' x y - 1| ≤
        bndR G'.card (G'.filter fun i => x i = 1).card := by
    intro x
    have hd : Disjoint (G'.filter fun i => x i = 1) (G'.filter fun i => x i = 0) := by
      rw [disjoint_left]
      intro i hi hi'
      rw [mem_filter] at hi hi'
      rw [hi.2] at hi'
      exact absurd hi'.2 (by decide)
    have hu : (G'.filter fun i => x i = 1) ∪ (G'.filter fun i => x i = 0) = G' := by
      ext i
      simp only [mem_union, mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        rcases FrameBasic.fin2_cases (x i) with h' | h'
        · exact Or.inr ⟨h, h'⟩
        · exact Or.inl ⟨h, h'⟩
    have hc : (G'.filter fun i => x i = 0).card = G'.card - (G'.filter fun i => x i = 1).card := by
      have := card_union_of_disjoint hd
      rw [hu] at this
      omega
    have h := sum_split_bound hd hu y₀
    rw [hc] at h
    simp_rw [Rq_eq]
    rw [hc]
    unfold bndR
    exact h
  calc ∑ x ∈ (univ.filter fun x : BVec k => ∀ i, i ∉ G' → x i = x₀ i),
        ∑ y ∈ (univ.filter fun y : BVec k => ∀ i, i ∉ G' → y i = y₀ i), |Rq G' (x, y).1 (x, y).2 - 1|
      ≤ ∑ x ∈ (univ.filter fun x : BVec k => ∀ i, i ∉ G' → x i = x₀ i),
        bndR G'.card (G'.filter fun i => x i = 1).card := sum_le_sum fun x _ => hx x
    _ = ∑ T ∈ G'.powerset, bndR G'.card T.card := by
        have h := sum_split (G := G') (S := G') (S' := ∅) (disjoint_empty_right _) (union_empty _) x₀
          (fun T₁ _ => bndR G'.card T₁.card)
        rw [h]
        simp
    _ = ∑ m ∈ range (G'.card + 1), (G'.card.choose m : ℝ) * bndR G'.card m := by
        rw [sum_powerset_apply_card (bndR G'.card)]
        simp only [nsmul_eq_mul]
    _ ≤ 4 * (4 ^ G'.card * Real.sqrt 2 / Real.sqrt (G'.card + 1)) := sum_bnd_le G'.card

end JuntaBinom

end EpRigidity
