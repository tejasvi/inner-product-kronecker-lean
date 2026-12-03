import EpRigidity.Proofs.V4.HTDefP
import EpRigidity.Proofs.V4.FlatLO

/-!
# Lemma 7.28 (light gates on power-law bodies)

* `skipHead π hd n₁`: the coordinates of `π`-rank `1, …, n₁` (`n₁ < k`), skipping the head: the
  `m`-th of them (`m = 0, 1, …`) is `π(j)` with `j ∈ {m, m + 1}`. For a body that is a two-sided
  power law, its weight lies between `c₀2^{−α}s(m + 1)^{−α}` and `c₁s(m + 1)^{−α}`
  (`skipHead_bounds`).
* The range: `ρ_{T∖{h(g)}}(w_g) ≤ 2 max_{i∈T∖{h(g)}} |w°_g(i)| ≤ 2c₁ε₀^{−α}s^x_gk^{−α}` by (23) of Section 7.6,
  and it is `0` if `w°_g = 0`.
* The small ball: `d_g = (θ_g − ⟨v_g,y⟩) − ⟨w_g,x⟩`, and Lemma 7.15 with `n₁ = k − 1` (the
  coordinates of the `x`-body in `π_g`-order, skipping `h(g)`), constants `c₀2^{−α}, c₁` and the
  scale `2h₀c₁ε₀^{−α}s^x_gk^{−α} + (c₁/π)(4/(k − 1))^α s^x_g` gives
  `Pr[|d_g| ≤ 2h₀c₁ε₀^{−α}s^x_gk^{−α}] ≤ C_ES(2h₀c₁ε₀^{−α} + (c₁/π)8^α)k^{−α}` for `k ≥ 5`; for
  `k ≤ 4` the bound `4^αk^{−α} ≥ 1` is trivial.
-/

open Finset

namespace EpRigidity

namespace HTLight

open TP Classical FlatBasic

variable {k : ℕ}

/-- The rank index of the head (`n₁` if there is none). -/
def headIdx (π : Equiv.Perm (Fin k)) (hd : Option (Fin k)) (n₁ : ℕ) : ℕ :=
  hd.elim n₁ fun h => (π.symm h : ℕ)

/-- The index `j(m) ∈ {m, m + 1}` of the `m`-th coordinate skipping the head. -/
def skipIdx (π : Equiv.Perm (Fin k)) (hd : Option (Fin k)) (n₁ m : ℕ) : ℕ :=
  if m < headIdx π hd n₁ then m else m + 1

theorem skipIdx_lt {π : Equiv.Perm (Fin k)} {hd : Option (Fin k)} {n₁ : ℕ} (hn : n₁ < k)
    (m : Fin n₁) : skipIdx π hd n₁ m < k := by
  unfold skipIdx
  have := m.isLt
  split_ifs <;> omega

/-- The coordinates of `π`-rank `1, …, n₁`, skipping the head. -/
def skipHead (π : Equiv.Perm (Fin k)) (hd : Option (Fin k)) (n₁ : ℕ) (hn : n₁ < k) :
    Fin n₁ → Fin k :=
  fun m => π ⟨skipIdx π hd n₁ m, skipIdx_lt hn m⟩

theorem skipIdx_mono (π : Equiv.Perm (Fin k)) (hd : Option (Fin k)) (n₁ : ℕ) {a b : ℕ}
    (hab : a < b) : skipIdx π hd n₁ a < skipIdx π hd n₁ b := by
  unfold skipIdx
  split_ifs <;> omega

theorem skipHead_injective (π : Equiv.Perm (Fin k)) (hd : Option (Fin k)) (n₁ : ℕ)
    (hn : n₁ < k) : Function.Injective (skipHead π hd n₁ hn) := by
  intro a b hab
  have h1 := π.injective hab
  simp only [Fin.mk.injEq] at h1
  rcases lt_trichotomy (a : ℕ) b with h | h | h
  · exact absurd h1 (skipIdx_mono π hd n₁ h).ne
  · exact Fin.ext h
  · exact absurd h1 (skipIdx_mono π hd n₁ h).ne'

theorem skipHead_ne (π : Equiv.Perm (Fin k)) (hd : Option (Fin k)) (n₁ : ℕ) (hn : n₁ < k)
    (m : Fin n₁) : hd ≠ some (skipHead π hd n₁ hn m) := by
  rcases hd with _ | h
  · simp
  · have hj : skipIdx π (some h) n₁ m ≠ (π.symm h : ℕ) := by
      by_cases hc : (m : ℕ) < (π.symm h : ℕ)
      · have : skipIdx π (some h) n₁ m = m := by simp [skipIdx, headIdx, hc]
        omega
      · have : skipIdx π (some h) n₁ m = m + 1 := by simp [skipIdx, headIdx, hc]
        omega
    intro heq
    have h1 : h = π ⟨skipIdx π (some h) n₁ m, skipIdx_lt hn m⟩ := Option.some.inj heq
    have h2 : π.symm h = ⟨skipIdx π (some h) n₁ m, skipIdx_lt hn m⟩ := by
      rw [Equiv.symm_apply_eq]
      exact h1
    exact hj (congrArg Fin.val h2).symm

theorem skipIdx_bounds (π : Equiv.Perm (Fin k)) (hd : Option (Fin k)) (n₁ m : ℕ) :
    m ≤ skipIdx π hd n₁ m ∧ skipIdx π hd n₁ m ≤ m + 1 := by
  unfold skipIdx
  split_ifs <;> omega

/-- The weights along `skipHead` of a two-sided power-law body. -/
theorem skipHead_bounds {a c₀ c₁ s : ℝ} (ha : 0 < a) {hd : Option (Fin k)}
    {π : Equiv.Perm (Fin k)} {u : Fin k → ℝ}
    (hb : ∀ n : Fin k, hd ≠ some (π n) →
      c₀ * s * (((n : ℕ) : ℝ) + 1) ^ (-a) ≤ |u (π n)| ∧
        |u (π n)| ≤ c₁ * s * (((n : ℕ) : ℝ) + 1) ^ (-a))
    (hs : 0 < s) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) (n₁ : ℕ) (hn : n₁ < k) (m : Fin n₁) :
    c₀ * (2 : ℝ) ^ (-a) * s * (((m : ℕ) : ℝ) + 1) ^ (-a) ≤ |u (skipHead π hd n₁ hn m)| ∧
      |u (skipHead π hd n₁ hn m)| ≤ c₁ * s * (((m : ℕ) : ℝ) + 1) ^ (-a) := by
  set j : Fin k := ⟨skipIdx π hd n₁ m, skipIdx_lt hn m⟩ with hj
  have hne : hd ≠ some (π j) := skipHead_ne π hd n₁ hn m
  obtain ⟨hlo, hhi⟩ := hb j hne
  obtain ⟨hj1, hj2⟩ := skipIdx_bounds π hd n₁ m
  have hj1r : ((m : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) + 1 := by
    have : (m : ℕ) ≤ (j : ℕ) := hj1
    exact_mod_cast Nat.add_le_add_right this 1
  have hj2r : ((j : ℕ) : ℝ) + 1 ≤ 2 * (((m : ℕ) : ℝ) + 1) := by
    have : (j : ℕ) ≤ (m : ℕ) + 1 := hj2
    have : ((j : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) + 1 := by exact_mod_cast this
    have : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hm0 : (0 : ℝ) < ((m : ℕ) : ℝ) + 1 := by positivity
  change c₀ * (2 : ℝ) ^ (-a) * s * (((m : ℕ) : ℝ) + 1) ^ (-a) ≤ |u (π j)| ∧
    |u (π j)| ≤ c₁ * s * (((m : ℕ) : ℝ) + 1) ^ (-a)
  constructor
  · refine le_trans ?_ hlo
    have h1 : (2 * (((m : ℕ) : ℝ) + 1)) ^ (-a) ≤ (((j : ℕ) : ℝ) + 1) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hj2r (by linarith)
    rw [Real.mul_rpow (by norm_num) hm0.le] at h1
    calc c₀ * (2 : ℝ) ^ (-a) * s * (((m : ℕ) : ℝ) + 1) ^ (-a)
        = c₀ * s * ((2 : ℝ) ^ (-a) * (((m : ℕ) : ℝ) + 1) ^ (-a)) := by ring
      _ ≤ c₀ * s * (((j : ℕ) : ℝ) + 1) ^ (-a) := mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine le_trans hhi ?_
    have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm0 hj1r (by linarith))
      (by positivity)

/-- `w_g(i) = w°_g(i)` off the head. -/
theorem w_eq_wo {G : PGate k} {i : Fin k} (hi : G.head ≠ some i) : G.g.w i = G.wo i := by
  simp [PGate.wo, zeroAt, hi]

theorem v_eq_vo {G : PGate k} {i : Fin k} (hi : G.head ≠ some i) : G.g.v i = G.vo i := by
  simp [PGate.vo, zeroAt, hi]

theorem not_mem_head_toFinset {hd : Option (Fin k)} {i : Fin k} :
    i ∉ hd.toFinset ↔ hd ≠ some i := by
  rw [Option.mem_toFinset, Option.mem_def]

theorem sx_nonneg {α c₀ c₁ : ℝ} {G : PGate k} (h : PowerBody α c₀ c₁ G.head G.π G.sx G.wo) :
    0 ≤ G.sx := by
  rcases h with ⟨_, h⟩ | ⟨_, h, _⟩
  · rw [h]
  · exact h.le

theorem sy_nonneg {β c₀ c₁ : ℝ} {G : PGate k} (h : PowerBody β c₀ c₁ G.head G.ϱ G.sy G.vo) :
    0 ≤ G.sy := by
  rcases h with ⟨_, h⟩ | ⟨_, h, _⟩
  · rw [h]
  · exact h.le

/-- The small ball of Lemma 7.28. -/
theorem small_ball {α c₀ c₁ ε₀ : ℝ} (hα : 1 / 2 < α) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁)
    (hε₀ : 0 < ε₀) (h₀ : ℕ) :
    ∃ CA : ℝ, ∀ (k : ℕ) (G : PGate k), PowerBody α c₀ c₁ G.head G.π G.sx G.wo → G.wo ≠ 0 →
      prXY (fun x y => |thrCut G.g x y| ≤ 2 * h₀ * c₁ * ε₀ ^ (-α) * G.sx * (k : ℝ) ^ (-α)) ≤
        CA * (k : ℝ) ^ (-α) := by
  have hα0 : 0 < α := by linarith
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  have hc₀' : 0 < c₀ * (2 : ℝ) ^ (-α) := by positivity
  have hc₀₁' : c₀ * (2 : ℝ) ^ (-α) ≤ c₁ := by
    have : (2 : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    nlinarith
  obtain ⟨CES, hCES0, hCES⟩ := FlatLO.prXY_window hα hc₀' hc₀₁'
  refine ⟨4 ^ α + CES * (2 * h₀ * c₁ * ε₀ ^ (-α) + c₁ / Real.pi * 8 ^ α), ?_⟩
  intro k G hP hwo
  rcases hP with ⟨h0, _⟩ | ⟨_, hs, hb⟩
  · exact absurd h0 hwo
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      exact absurd (funext fun i => Fin.elim0 i) hwo
    · exact h
  rcases Nat.lt_or_ge k 5 with hk | hk
  · -- small `k`
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
    have h3 : (4 : ℝ) ^ (-α) ≤ (k : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hk4 (by linarith)
    have h44 : (4 : ℝ) ^ α * (4 : ℝ) ^ (-α) = 1 := by
      rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ (by positivity)]
    have hge1 : 1 ≤ 4 ^ α * (k : ℝ) ^ (-α) := by
      rw [← h44]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have : 0 ≤ CES * (2 * h₀ * c₁ * ε₀ ^ (-α) + c₁ / Real.pi * 8 ^ α) * (k : ℝ) ^ (-α) := by
      positivity
    calc _ ≤ 1 := prXY_le_one _
      _ ≤ (4 ^ α + CES * (2 * h₀ * c₁ * ε₀ ^ (-α) + c₁ / Real.pi * 8 ^ α)) * (k : ℝ) ^ (-α) := by
          nlinarith
  · -- `k ≥ 5`: Lemma 7.15 with `n₁ = k − 1`
    have hkr : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < k := by linarith
    have hn : k - 1 < k := by omega
    have hn4 : 4 ≤ k - 1 := by omega
    have hk1r : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hbw : ∀ m : Fin (k - 1),
        c₀ * (2 : ℝ) ^ (-α) * G.sx * (((m : ℕ) : ℝ) + 1) ^ (-α) ≤
            |G.g.w (skipHead G.π G.head (k - 1) hn m)| ∧
          |G.g.w (skipHead G.π G.head (k - 1) hn m)| ≤ c₁ * G.sx * (((m : ℕ) : ℝ) + 1) ^ (-α) := by
      intro m
      rw [w_eq_wo (skipHead_ne G.π G.head (k - 1) hn m)]
      exact skipHead_bounds hα0 hb hs hc₀ hc₀₁ (k - 1) hn m
    set ε : ℝ := 2 * h₀ * c₁ * ε₀ ^ (-α) * G.sx * (k : ℝ) ^ (-α) +
      c₁ / Real.pi * (4 / ((k - 1 : ℕ) : ℝ)) ^ α * G.sx with hε
    have hε1 : c₁ / Real.pi * (4 / ((k - 1 : ℕ) : ℝ)) ^ α * G.sx ≤ ε := by
      have : 0 ≤ 2 * h₀ * c₁ * ε₀ ^ (-α) * G.sx * (k : ℝ) ^ (-α) := by positivity
      linarith
    have hw := hCES G.sx (k - 1) k hs hn4 G.g.w (skipHead G.π G.head (k - 1) hn)
      (skipHead_injective _ _ _ hn) hbw (fun _ y => G.g.θ - ∑ i, G.g.v i * bval y i)
      (fun _ _ _ _ => rfl) ε hε1
    have hmono : ∀ x y, |thrCut G.g x y| ≤ 2 * h₀ * c₁ * ε₀ ^ (-α) * G.sx * (k : ℝ) ^ (-α) →
        |∑ j, G.g.w j * bval x j - (G.g.θ - ∑ i, G.g.v i * bval y i)| ≤ ε := by
      intro x y h
      have he : ∑ j, G.g.w j * bval x j - (G.g.θ - ∑ i, G.g.v i * bval y i) =
          -thrCut G.g x y := by
        unfold thrCut
        ring
      rw [he, abs_neg]
      have : 0 ≤ c₁ / Real.pi * (4 / ((k - 1 : ℕ) : ℝ)) ^ α * G.sx := by positivity
      linarith
    have h8 : (4 / ((k - 1 : ℕ) : ℝ)) ^ α ≤ 8 ^ α * (k : ℝ) ^ (-α) := by
      have h1 : 4 / ((k - 1 : ℕ) : ℝ) ≤ 8 / k := by
        rw [hk1r, div_le_div_iff₀ (by linarith) hkpos]
        linarith
      have h2 : (4 / ((k - 1 : ℕ) : ℝ)) ^ α ≤ (8 / k) ^ α :=
        Real.rpow_le_rpow (by rw [hk1r]; exact div_nonneg (by norm_num) (by linarith)) h1 hα0.le
      rw [Real.div_rpow (by norm_num) hkpos.le] at h2
      calc (4 / ((k - 1 : ℕ) : ℝ)) ^ α ≤ 8 ^ α / (k : ℝ) ^ α := h2
        _ = 8 ^ α * (k : ℝ) ^ (-α) := by rw [Real.rpow_neg hkpos.le, div_eq_mul_inv]
    calc prXY (fun x y => |thrCut G.g x y| ≤ 2 * h₀ * c₁ * ε₀ ^ (-α) * G.sx * (k : ℝ) ^ (-α))
        ≤ prXY (fun x y =>
            |∑ j, G.g.w j * bval x j - (G.g.θ - ∑ i, G.g.v i * bval y i)| ≤ ε) :=
          prXY_mono hmono
      _ ≤ CES * ε / G.sx := hw
      _ = CES * (2 * h₀ * c₁ * ε₀ ^ (-α) * (k : ℝ) ^ (-α) +
            c₁ / Real.pi * (4 / ((k - 1 : ℕ) : ℝ)) ^ α) := by
          rw [hε]
          field_simp
      _ ≤ CES * (2 * h₀ * c₁ * ε₀ ^ (-α) * (k : ℝ) ^ (-α) +
            c₁ / Real.pi * (8 ^ α * (k : ℝ) ^ (-α))) := by
          refine mul_le_mul_of_nonneg_left ?_ hCES0
          have : c₁ / Real.pi * (4 / ((k - 1 : ℕ) : ℝ)) ^ α ≤
              c₁ / Real.pi * (8 ^ α * (k : ℝ) ^ (-α)) :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
          linarith
      _ = CES * (2 * h₀ * c₁ * ε₀ ^ (-α) + c₁ / Real.pi * 8 ^ α) * (k : ℝ) ^ (-α) := by ring
      _ ≤ (4 ^ α + CES * (2 * h₀ * c₁ * ε₀ ^ (-α) + c₁ / Real.pi * 8 ^ α)) * (k : ℝ) ^ (-α) := by
          have : 0 ≤ (4 : ℝ) ^ α * (k : ℝ) ^ (-α) := by positivity
          nlinarith

end HTLight

open HTLight in
/-- **Lemma 7.28.** -/
theorem tp_lem_ht_light_holds : tp_lem_ht_light := by
  intro α c₀ c₁ ε₀ h₀ hα hc₀ hc₀₁ hε₀ hε₀1
  obtain ⟨CA, hCA⟩ := small_ball hα hc₀ hc₀₁ hε₀ h₀
  refine ⟨CA, fun q hq hqh β k N G B T hβ hP hTB l => ⟨?_, ?_, ?_⟩⟩
  · have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
    have hsx := sx_nonneg (hP.1 l).1
    have hB0 : 0 ≤ c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α) := by positivity
    have hwB : ∀ i ∈ T \ (G l).head.toFinset,
        |(G l).g.w i| ≤ c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α) := by
      intro i hi
      rw [mem_sdiff, not_mem_head_toFinset] at hi
      rw [w_eq_wo hi.2]
      exact (HTDefP.part_ii α β c₀ c₁ ε₀ k B G hα hβ hc₀ hc₀₁ hε₀ hP l i (hTB hi.1) hi.2).1.2
    calc _ ≤ 2 * (c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α)) :=
          FlatLO.rho_le_two_mul _ _ hB0 hwB
      _ = _ := by ring
  · intro hwo
    refine FlatLO.rho_eq_zero_of _ _ fun i hi => ?_
    rw [mem_sdiff, not_mem_head_toFinset] at hi
    rw [w_eq_wo hi.2, hwo]
    rfl
  · intro hwo
    exact hCA k (G l) (hP.1 l).1 hwo

end EpRigidity
