import EpRigidity.Proofs.V4.HTRem2
import EpRigidity.Proofs.V4.HTThm2

/-!
# Remark 7.31(c) (added regular gates), given Lemma 7.19

With `τ = C'/√k`, `Q = Nk^{−α} + N_r k^{−1/2}` and `t = ⌈λ(Q + 1) ln k⌉`, the expected number of
active gates is at most `(C_A + 20.5h₀C')Q`, so the light term is handled as in Theorem 7.27.
The gated term gains `N√(2λN_rk^{−1/2}) ln k·k^{−1−α*} ≤ √(2λ)√δ` from
`N²N_r ≤ δk^{5/2+2α*}(ln k)^{−2}`, and `t ≤ 4λk^{2/3} ln k + 2λδk ≤ ε₀k` uses
`N_r ≤ δk^{3/2}/ln k`.
-/

open Finset Filter

namespace EpRigidity

namespace HTRem

open TP Classical HTInner HTAvg HTThm

/-- The gated term with added regular gates. -/
theorem gated_le2 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {k N Nr lam δ t : ℝ} (hk : 1 < k)
    (hlk : 1 ≤ Real.log k) (hlam : 1 ≤ lam) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hN0 : 0 ≤ N)
    (hNr0 : 0 ≤ Nr)
    (hN1 : N ≤ δ * (k ^ ((2 + α + 2 * min α β) / 3) / Real.log k ^ (2 / 3 : ℝ)))
    (hN2 : N ≤ δ * (k ^ (1 + min α β) / Real.log k))
    (hN3 : N ^ 2 * Nr ≤ δ * k ^ (5 / 2 + 2 * min α β) / Real.log k ^ 2) (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * lam * (N * k ^ (-α) + Nr * k ^ (-(1 / 2 : ℝ)) + 1) * Real.log k) :
    N * Real.sqrt (t * Real.log k) * k ^ (-min α β) / k ≤ 3 * Real.sqrt (2 * lam) * Real.sqrt δ := by
  have hk0 : 0 < k := by linarith
  set L := Real.log k with hL
  have hl0 : 0 < L := by linarith
  set m := min α β with hm
  set t' : ℝ := 2 * lam * (N * k ^ (-α) + 1) * L with ht'
  have ht'0 : 0 ≤ t' := by positivity
  have hg := gated_le hα hβ (k := k) (N := N) (lam := lam) (δ := δ) (t := t') hk hlk hlam hδ0 hδ1
    hN0 hN1 hN2 ht'0 le_rfl
  set R : ℝ := Nr * k ^ (-(1 / 2 : ℝ)) with hR
  have hR0 : 0 ≤ R := by positivity
  -- `√(t L) ≤ √(t' L) + √(2λR) L`
  have hs : Real.sqrt (t * L) ≤ Real.sqrt (t' * L) + Real.sqrt (2 * lam * R) * L := by
    have h1 : t * L ≤ t' * L + 2 * lam * R * L ^ 2 := by
      have : t ≤ t' + 2 * lam * R * L := by rw [ht']; nlinarith
      nlinarith
    have h2 : Real.sqrt (t' * L + 2 * lam * R * L ^ 2) ≤
        Real.sqrt (t' * L) + Real.sqrt (2 * lam * R) * L := by
      rw [Real.sqrt_le_left (by positivity)]
      have e1 := Real.sq_sqrt (show 0 ≤ t' * L by positivity)
      have e2 := Real.sq_sqrt (show 0 ≤ 2 * lam * R by positivity)
      have : 0 ≤ Real.sqrt (t' * L) * (Real.sqrt (2 * lam * R) * L) := by positivity
      nlinarith
    exact le_trans (Real.sqrt_le_sqrt h1) h2
  -- the regular part
  have hreg : N * (Real.sqrt (2 * lam * R) * L) * k ^ (-m) / k ≤ Real.sqrt (2 * lam) * Real.sqrt δ := by
    have e : N * (Real.sqrt (2 * lam * R) * L) * k ^ (-m) / k =
        Real.sqrt (2 * lam) * (Real.sqrt (N ^ 2 * R) * L * k ^ (-m) / k) := by
      rw [Real.sqrt_mul (by positivity) R, Real.sqrt_mul (sq_nonneg N) R, Real.sqrt_sq hN0]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h1 : N ^ 2 * R ≤ δ * (k ^ (1 + m) / L) ^ 2 := by
      have e3 : k ^ (5 / 2 + 2 * m) * k ^ (-(1 / 2 : ℝ)) = (k ^ (1 + m)) ^ 2 := by
        rw [← Real.rpow_add hk0, ← Real.rpow_natCast (k ^ (1 + m)) 2, ← Real.rpow_mul hk0.le]
        congr 1
        push_cast
        ring
      have e2 : δ * (k ^ (1 + m) / L) ^ 2 = δ * k ^ (5 / 2 + 2 * m) / L ^ 2 * k ^ (-(1 / 2 : ℝ)) := by
        rw [div_pow, ← e3]
        ring
      rw [e2, hR]
      have := mul_le_mul_of_nonneg_right hN3 (show 0 ≤ k ^ (-(1 / 2 : ℝ)) by positivity)
      linarith
    have h2 : Real.sqrt (N ^ 2 * R) ≤ Real.sqrt δ * (k ^ (1 + m) / L) := by
      rw [← Real.sqrt_sq (show 0 ≤ k ^ (1 + m) / L by positivity), ← Real.sqrt_mul hδ0]
      exact Real.sqrt_le_sqrt h1
    have hid : (k ^ (1 + m) / L) * L * k ^ (-m) / k = 1 := by
      field_simp
      rw [← Real.rpow_add hk0]
      have : 1 + m + -m = 1 := by ring
      rw [this, Real.rpow_one]
    calc Real.sqrt (N ^ 2 * R) * L * k ^ (-m) / k ≤ Real.sqrt δ * (k ^ (1 + m) / L) * L * k ^ (-m) / k := by
          have : 0 ≤ L * k ^ (-m) / k := by positivity
          have := mul_le_mul_of_nonneg_right h2 this
          calc Real.sqrt (N ^ 2 * R) * L * k ^ (-m) / k = Real.sqrt (N ^ 2 * R) * (L * k ^ (-m) / k) := by
                ring
            _ ≤ Real.sqrt δ * (k ^ (1 + m) / L) * (L * k ^ (-m) / k) := this
            _ = _ := by ring
      _ = Real.sqrt δ * ((k ^ (1 + m) / L) * L * k ^ (-m) / k) := by ring
      _ = Real.sqrt δ := by rw [hid, mul_one]
  have hδs : δ ≤ Real.sqrt δ := by
    have h1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
    have h2 := Real.sq_sqrt hδ0
    nlinarith [Real.sqrt_nonneg δ]
  have hs2 : 0 ≤ Real.sqrt (2 * lam) := Real.sqrt_nonneg _
  calc N * Real.sqrt (t * L) * k ^ (-m) / k
      ≤ N * (Real.sqrt (t' * L) + Real.sqrt (2 * lam * R) * L) * k ^ (-m) / k := by
        have : 0 ≤ N * k ^ (-m) / k := by positivity
        have := mul_le_mul_of_nonneg_left hs this
        calc N * Real.sqrt (t * L) * k ^ (-m) / k = (N * k ^ (-m) / k) * Real.sqrt (t * L) := by ring
          _ ≤ (N * k ^ (-m) / k) * (Real.sqrt (t' * L) + Real.sqrt (2 * lam * R) * L) := this
          _ = _ := by ring
    _ = N * Real.sqrt (t' * L) * k ^ (-m) / k + N * (Real.sqrt (2 * lam * R) * L) * k ^ (-m) / k := by
        ring
    _ ≤ 2 * Real.sqrt (2 * lam) * δ + Real.sqrt (2 * lam) * Real.sqrt δ := add_le_add hg hreg
    _ ≤ 3 * Real.sqrt (2 * lam) * Real.sqrt δ := by
        have := mul_le_mul_of_nonneg_left hδs hs2
        nlinarith

set_option maxHeartbeats 6000000 in
/-- **Remark 7.31(c)**, given Lemma 7.19. -/
theorem core_R (hJ : tp_lem_swap_junta) (q : ℕ) (hq : 2 ≤ q) (p : ℕ) (hp : p.Prime)
    (hpq : ¬ p ∣ q) (α β c₀ c₁ ε₀ C₁ C' : ℝ) (hα : 1 / 2 < α) (hβ : 1 / 2 < β) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ c₁) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hC₁ : 1 ≤ C₁) (η : ℝ) (hη : 0 < η) :
    ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧
    ∀ (k N Nr : ℕ) (G : Fin N → PGate k) (B : Finset (Fin k)) (gr : Fin Nr → DirGate k)
      (c : Fin N → ZMod p) (cr : Fin Nr → ZMod p) (r : ZMod q), k₁ ≤ k →
      InP α β c₀ c₁ ε₀ B G → (N : ℝ) ≤ (k : ℝ) ^ C₁ → (N : ℝ) ≤ δ * htRate α β α k →
      (∀ j, IsFlat (C' / Real.sqrt k) (gr j).u) →
      (Nr : ℝ) ≤ δ * (k : ℝ) ^ (3 / 2 : ℝ) / Real.log k →
      (N : ℝ) ^ 2 * Nr ≤ δ * (k : ℝ) ^ (5 / 2 + 2 * min α β) / (Real.log k) ^ 2 →
      VanishesOn q r (fun x y => combo c (fun l x y => (G l).g.fires x y) x y +
        combo cr (fun j x y => (gr j).fires x y) x y) →
      prXY (fun x y => combo c (fun l x y => (G l).g.fires x y) x y +
        combo cr (fun j x y => (gr j).fires x y) x y ≠ 0) ≤ η := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  set h₀ : ℕ := q / 2 with hh₀
  have hh₀1 : 1 ≤ h₀ := by omega
  obtain ⟨g₀, Cq₀, cq, _, hJC⟩ := hJ q hq
  set Cq : ℝ := max Cq₀ 1 with hCqdef
  have hCq1 : 1 ≤ Cq := le_max_right _ _
  have hCq0 : 0 ≤ Cq := by linarith
  have hJC' : JuntaConst q g₀ Cq cq := Heads.juntaConst_mono hJC le_rfl (le_max_left _ _)
  obtain ⟨g₁, hg₁⟩ := Heads.exists_level_threshold hq
  set C : ℝ := Real.sqrt (2 * C₁ + 4) with hCdef
  have hC : 0 < C := Real.sqrt_pos.mpr (by linarith)
  have hC2 : C ^ 2 = 2 * C₁ + 4 := Real.sq_sqrt (by linarith)
  obtain ⟨k₀f, hfixL⟩ := tp_lem_ht_fixed_holds α c₀ c₁ ε₀ h₀ C hα hc₀ hc₀₁ hε₀ hε₀1 hC
  obtain ⟨CC, k₀g, hgatL⟩ := tp_lem_ht_gated_holds α β c₀ c₁ ε₀ C hα hβ hc₀ hc₀₁ hε₀ hε₀1 hC
  obtain ⟨CA₀, hlightL⟩ := tp_lem_ht_light_holds α c₀ c₁ ε₀ h₀ hα hc₀ hc₀₁ hε₀ hε₀1
  set CA : ℝ := max CA₀ 0 with hCA
  have hCA0 : 0 ≤ CA := le_max_right _ _
  set CC' : ℝ := max CC 0 with hCC'
  have hCC'0 : 0 ≤ CC' := le_max_right _ _
  set ε : ℝ := min (η / (10 * Cq)) (1 / 2) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεCq : Cq * ε ≤ η / 10 := by
    have : ε ≤ η / (10 * Cq) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hεη : ε ≤ η / 10 := le_trans (le_mul_of_one_le_left hε0.le hCq1) hεCq
  set Cp : ℝ := max C' 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  set CR : ℝ := CA + 20.5 * h₀ * Cp with hCR
  have hCR0 : 0 ≤ CR := by positivity
  set DL : ℝ := 4 * h₀ + (C₁ + 3) + 4 with hDL
  have hDL0 : 0 ≤ DL := by positivity
  set K₁ : ℝ := 2 * h₀ * 16 ^ h₀ * DL * (4 * q ^ 2 * CR / ε ^ 2 + 1) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set lam : ℝ := max 1 (10 * Cq * K₁ / η) with hlamdef
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlamK : Cq * K₁ / lam ≤ η / 10 := by
    rw [div_le_iff₀ (by linarith)]
    have : 10 * Cq * K₁ / η ≤ lam := le_max_right _ _
    rw [div_le_iff₀ hη] at this
    linarith
  set K₀ : ℝ := 2 * h₀ * (16 ^ h₀ * |Real.log (2 * q * p / ε)| + 1) + Real.log p with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    positivity
  have hs2 : 0 < Real.sqrt (2 * lam) := Real.sqrt_pos.mpr (by linarith)
  set D₀ : ℝ := η * ε₀ / (60 * (CC' + 1) * Real.sqrt (2 * lam)) with hD₀
  have hD₀pos : 0 < D₀ := by positivity
  set δ : ℝ := min 1 (min (ε₀ / (4 * lam)) (D₀ ^ 2)) with hδdef
  have hδ0 : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε₀ / (4 * lam) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδD : δ ≤ D₀ ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hδη : (2 * CC' / ε₀) * (3 * Real.sqrt (2 * lam) * Real.sqrt δ) ≤ η / 10 := by
    have h1 : Real.sqrt δ ≤ D₀ := by
      rw [show D₀ = Real.sqrt (D₀ ^ 2) by rw [Real.sqrt_sq hD₀pos.le]]
      exact Real.sqrt_le_sqrt hδD
    rw [hD₀, le_div_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hε₀]
    have h2 : 2 * CC' * (3 * Real.sqrt (2 * lam) * Real.sqrt δ) ≤
        (CC' + 1) * (6 * Real.sqrt (2 * lam) * Real.sqrt δ) := by
      have : 0 ≤ 6 * Real.sqrt (2 * lam) * Real.sqrt δ := by positivity
      have := mul_le_mul_of_nonneg_right (show CC' ≤ CC' + 1 by linarith) this
      linarith
    have h3 : (CC' + 1) * (6 * Real.sqrt (2 * lam) * Real.sqrt δ) = Real.sqrt δ * (60 * (CC' + 1) *
        Real.sqrt (2 * lam)) / 10 := by ring
    linarith
  -- the large-`k` conditions
  set M : ℝ := max (max (g₀ : ℝ) (g₁ : ℝ)) (max 2 (max (10 * Cq * K₀ / η)
    (max ((10 * Cq / η) ^ 2) 1))) with hM
  obtain ⟨k₁, hk₁⟩ := eventually_conds M (max k₀f k₀g) hε0 (by linarith : (0 : ℝ) ≤ lam)
    (half_pos hε₀) q
  refine ⟨δ, k₁, hδ0, fun k N Nr G B gr c cr r hk hP hNC hNδ hflat hNr hN2Nr hvan' => ?_⟩
  have hvan : VanishesOn q r (FPR c G cr gr) := hvan'
  change prXY (fun x y => FPR c G cr gr x y ≠ 0) ≤ η
  obtain ⟨hk3, hkK, hkM, hk4, hk5⟩ := hk₁ k hk
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  set Lk : ℝ := Real.log k with hLk
  have hMg₀ : (g₀ : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMg₁ : (g₁ : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM2 : (2 : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMK : 10 * Cq * K₀ / η ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hMC : (10 * Cq / η) ^ 2 ≤ M := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hLk1 : 1 ≤ Lk := by linarith
  have hLk0 : 0 < Lk := by linarith
  -- `N ≤ δ A₁` and `N ≤ δ A₂`
  have hNA : (N : ℝ) ≤ δ * ((k : ℝ) ^ ((2 + α + 2 * min α β) / 3) / Lk ^ (2 / 3 : ℝ)) ∧
      (N : ℝ) ≤ δ * ((k : ℝ) ^ (1 + min α β) / Lk) := by
    unfold htRate at hNδ
    exact ⟨le_trans hNδ (mul_le_mul_of_nonneg_left (min_le_left _ _) hδ0.le),
      le_trans hNδ (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ0.le)⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- `N k^{−α} ≤ k^{2/3}`
  have hNk : (N : ℝ) * (k : ℝ) ^ (-α) ≤ (k : ℝ) ^ (2 / 3 : ℝ) := by
    have hl23 : 1 ≤ Lk ^ (2 / 3 : ℝ) := Real.one_le_rpow hLk1 (by norm_num)
    have h1 : (N : ℝ) ≤ (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) := by
      refine le_trans hNA.1 ?_
      have h2 : (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) / Lk ^ (2 / 3 : ℝ) ≤
          (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) := div_le_self (by positivity) hl23
      have h3 : 0 ≤ (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) / Lk ^ (2 / 3 : ℝ) := by positivity
      calc δ * ((k : ℝ) ^ ((2 + α + 2 * min α β) / 3) / Lk ^ (2 / 3 : ℝ))
          ≤ 1 * ((k : ℝ) ^ ((2 + α + 2 * min α β) / 3) / Lk ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hδ1 h3
        _ ≤ (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) := by rw [one_mul]; exact h2
    calc (N : ℝ) * (k : ℝ) ^ (-α) ≤ (k : ℝ) ^ ((2 + α + 2 * min α β) / 3) * (k : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (k : ℝ) ^ ((2 + α + 2 * min α β) / 3 + -α) := (Real.rpow_add hk0 _ _).symm
      _ ≤ (k : ℝ) ^ (2 / 3 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
          have := min_le_left α β
          linarith
  -- the restriction size
  set Qr : ℝ := (N : ℝ) * (k : ℝ) ^ (-α) + (Nr : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) with hQr
  have hNr0 : (0 : ℝ) ≤ Nr := Nat.cast_nonneg Nr
  have hQr0 : 0 ≤ Qr := by positivity
  have hQrN : (N : ℝ) * (k : ℝ) ^ (-α) ≤ Qr := by
    have : 0 ≤ (Nr : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    linarith
  set t : ℕ := ⌈lam * (Qr + 1) * Lk⌉₊ with ht
  have htlo : lam * (Qr + 1) * Lk ≤ t := Nat.le_ceil _
  have hX0 : 0 ≤ lam * (Qr + 1) * Lk := by positivity
  have hthi : (t : ℝ) ≤ 2 * lam * (Qr + 1) * Lk := by
    have h1 : (t : ℝ) < lam * (Qr + 1) * Lk + 1 := Nat.ceil_lt_add_one hX0
    have h2 : 1 ≤ lam * (Qr + 1) * Lk := by
      have : 1 ≤ Qr + 1 := by
        have : 0 ≤ (N : ℝ) * (k : ℝ) ^ (-α) := by positivity
        linarith
      have := mul_le_mul (mul_le_mul hlam1 this zero_le_one (by linarith)) hLk1 zero_le_one
        (by positivity)
      linarith
    linarith
  have htLk : Lk ≤ t := by
    have : Lk ≤ lam * (Qr + 1) * Lk := by
      have h1 : 1 ≤ lam * (Qr + 1) := by
        have : 1 ≤ Qr + 1 := by
          have : 0 ≤ (N : ℝ) * (k : ℝ) ^ (-α) := by positivity
          linarith
        exact one_le_mul_of_one_le_of_one_le hlam1 this
      exact le_mul_of_one_le_left hLk0.le h1
    linarith
  have htM : M ≤ t := le_trans hkM htLk
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have htg₀ : g₀ ≤ t := by
    have : (g₀ : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have htg₁ : g₁ ≤ t := by
    have : (g₁ : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have hBk : ε₀ * k ≤ B.card := hP.2.1
  have hBk' : (B.card : ℝ) ≤ k := by
    have := Finset.card_le_univ B
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have htB : t ≤ B.card := by
    have hk23 : 1 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    have hNrk : (Nr : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) * Lk ≤ δ * k := by
      have h1 : (Nr : ℝ) * Lk ≤ δ * (k : ℝ) ^ (3 / 2 : ℝ) := by
        rw [le_div_iff₀ hLk0] at hNr
        linarith
      have e : (k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) = k := by
        rw [← Real.rpow_add hk0]
        norm_num
      calc (Nr : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) * Lk = ((Nr : ℝ) * Lk) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
            ring
        _ ≤ δ * (k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = δ * k := by rw [mul_assoc, e]
    have h1 : (t : ℝ) ≤ 4 * lam * (k : ℝ) ^ (2 / 3 : ℝ) * Lk + 2 * lam * (δ * k) := by
      calc (t : ℝ) ≤ 2 * lam * (Qr + 1) * Lk := hthi
        _ = 2 * lam * ((N : ℝ) * (k : ℝ) ^ (-α) + 1) * Lk +
            2 * lam * ((Nr : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) * Lk) := by rw [hQr]; ring
        _ ≤ 2 * lam * ((k : ℝ) ^ (2 / 3 : ℝ) + (k : ℝ) ^ (2 / 3 : ℝ)) * Lk + 2 * lam * (δ * k) := by
            gcongr
        _ = 4 * lam * (k : ℝ) ^ (2 / 3 : ℝ) * Lk + 2 * lam * (δ * k) := by ring
    have h2 : 4 * lam * (k : ℝ) ^ (2 / 3 : ℝ) * Lk ≤ (4 * lam + 1) * (k : ℝ) ^ (2 / 3 : ℝ) * Lk := by
      have : 0 ≤ (k : ℝ) ^ (2 / 3 : ℝ) * Lk := by positivity
      have e1 : 4 * lam * (k : ℝ) ^ (2 / 3 : ℝ) * Lk = 4 * lam * ((k : ℝ) ^ (2 / 3 : ℝ) * Lk) := by
        ring
      have e2 : (4 * lam + 1) * (k : ℝ) ^ (2 / 3 : ℝ) * Lk =
          4 * lam * ((k : ℝ) ^ (2 / 3 : ℝ) * Lk) + (k : ℝ) ^ (2 / 3 : ℝ) * Lk := by ring
      rw [e1, e2]
      linarith
    have h3 : 2 * lam * (δ * k) ≤ ε₀ / 2 * k := by
      have h4 : 2 * lam * δ ≤ ε₀ / 2 := by
        rw [le_div_iff₀ (by positivity)] at hδε
        linarith
      calc 2 * lam * (δ * k) = (2 * lam * δ) * k := by ring
        _ ≤ ε₀ / 2 * k := mul_le_mul_of_nonneg_right h4 hk0.le
    have : (t : ℝ) ≤ B.card := by linarith
    exact_mod_cast this
  have htk : (t : ℝ) ≤ k := by
    have : (t : ℝ) ≤ B.card := by exact_mod_cast htB
    linarith
  -- the hypotheses of the averaged bound
  have hfix : ∀ T ⊆ B, T.card = t → ∀ x₀ y₀ l h, (G l).head = some h → h ∈ T →
      (G l).FixedRegime C T h x₀ y₀ → FixedConcl q C G T l h x₀ y₀ := by
    intro T hTB hTc x₀ y₀ l h hh hhT hfr
    exact hfixL q hq rfl β k N G B T l h x₀ y₀ hβ (le_trans (le_max_left _ _) hkK) hP hTB
      (by omega) hh hhT hfr
  set βg : ℝ := CC' * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β) with hβgdef
  have hβg0 : 0 ≤ βg := by positivity
  have hβg : ∀ T ⊆ B, T.card = t → ∀ l h, (G l).head = some h → h ∈ T →
      prXY (fun x y => ¬ (G l).FixedRegime C T h x y) ≤ βg := by
    intro T hTB hTc l h hh hhT
    have := hgatL k N G B T l h (le_trans (le_max_right _ _) hkK) hP hTB (by omega) hh hhT
    rw [hTc] at this
    refine le_trans this ?_
    have : 0 ≤ Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β) := by positivity
    calc CC * Real.sqrt (t * Real.log k) * (k : ℝ) ^ (-min α β)
        = CC * (Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) := by ring
      _ ≤ CC' * (Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ = βg := by ring
  have hCAg : ∀ l, (G l).wo ≠ 0 →
      prXY (fun x y => |thrCut (G l).g x y| ≤ winP (q / 2) c₁ ε₀ α (G l)) ≤ CA * (k : ℝ) ^ (-α) := by
    intro l hwo
    have := (hlightL q hq rfl β k N G B ∅ hβ hP (empty_subset _) l).2.2 hwo
    refine le_trans (le_of_eq ?_) (le_trans this (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)))
    unfold winP
    rfl
  set a : ℕ := ⌈4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) / ε ^ 2⌉₊ with ha
  have ha1 : 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) / ε ^ 2 ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) < 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) / ε ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  obtain ⟨hm1, hm⟩ := Heads.mprime_cond (N := N + Nr) (a := a) (t := t) hq hp.two_le hε0 hε1
    (M := t) (by have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith)
  set m' : ℕ := mPrime q p (2 * t) (N + Nr) a ε with hm'
  have hXε : 2 * q * (N * (2 * (k : ℝ) ^ (-(C ^ 2 / 2)))) ≤ ε := by
    have h1 : (k : ℝ) ^ (-(C ^ 2 / 2)) = (k : ℝ) ^ (-C₁) * (k : ℝ) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hk0, hC2]
      ring_nf
    have h2 : (N : ℝ) * (k : ℝ) ^ (-C₁) ≤ 1 := by
      have : (k : ℝ) ^ C₁ * (k : ℝ) ^ (-C₁) = 1 := by
        rw [← Real.rpow_add hk0]
        simp
      have := mul_le_mul_of_nonneg_right hNC (show 0 ≤ (k : ℝ) ^ (-C₁) by positivity)
      linarith
    rw [h1]
    have h3 : 0 ≤ (k : ℝ) ^ (-(2 : ℝ)) := by positivity
    calc 2 * q * (N * (2 * ((k : ℝ) ^ (-C₁) * (k : ℝ) ^ (-(2 : ℝ)))))
        = 4 * q * ((N * (k : ℝ) ^ (-C₁)) * (k : ℝ) ^ (-(2 : ℝ))) := by ring
      _ ≤ 4 * q * (1 * (k : ℝ) ^ (-(2 : ℝ))) := by
          have := mul_le_mul_of_nonneg_right h2 h3
          have hq0 : (0 : ℝ) ≤ 4 * q := by positivity
          exact mul_le_mul_of_nonneg_left this hq0
      _ ≤ ε := by linarith
  have hlev : lamQ q ^ t ≤ 1 / (2 * q) := hg₁ t htg₁
  have hfl' : ∀ j, IsFlat (Cp / Real.sqrt k) (gr j).u := by
    intro j
    obtain ⟨hne, hb⟩ := hflat j
    refine ⟨hne, fun i => le_trans (hb i) ?_⟩
    have hsk : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hsk)
      (Real.sqrt_nonneg _)
  have havg := avg_bound_R hJC' hCq0 hp hpq hq hα hβ hc₀ hc₀₁ hε₀ G B hP c r gr hfl' cr hvan t ht1
    htB htg₀ hlev hfix βg hβg0 hβg CA hCA0 hCAg ε a m' hε0 hε1 hm1 hm hXε
  -- the four terms
  have hv : (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) ≤ K₁ * t / lam + K₀ := by
    set L := Real.log (1 + 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * ((N + Nr : ℕ) : ℝ)) with hL
    have hL0 : 0 ≤ L := Real.log_nonneg (by
      have : 0 ≤ 3 * (2 * (t : ℝ)) ^ (2 * (q / 2)) * ((N + Nr : ℕ) : ℝ) := by positivity
      linarith)
    have hNNr : ((N + Nr : ℕ) : ℝ) ≤ (k : ℝ) ^ (C₁ + 3) := by
      have h1 : (Nr : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) := by
        refine le_trans hNr ?_
        rw [div_le_iff₀ hLk0]
        have h0 : 0 ≤ (k : ℝ) ^ (3 / 2 : ℝ) := by positivity
        calc δ * (k : ℝ) ^ (3 / 2 : ℝ) ≤ 1 * (k : ℝ) ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hδ1 h0
          _ ≤ (k : ℝ) ^ (3 / 2 : ℝ) * Lk := by rw [one_mul]; exact le_mul_of_one_le_right h0 hLk1
      have h2 : (k : ℝ) ^ (3 / 2 : ℝ) ≤ (k : ℝ) ^ (C₁ + 2) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      have h3 : (k : ℝ) ^ C₁ ≤ (k : ℝ) ^ (C₁ + 2) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      have h4 : (k : ℝ) ^ (C₁ + 3) = (k : ℝ) ^ (C₁ + 2) * k := by
        rw [show C₁ + 3 = (C₁ + 2) + 1 by ring, Real.rpow_add hk0, Real.rpow_one]
      have h5 : 0 ≤ (k : ℝ) ^ (C₁ + 2) := by positivity
      have h6 : (N : ℝ) + Nr ≤ 2 * (k : ℝ) ^ (C₁ + 2) := by linarith
      have h7 : 2 * (k : ℝ) ^ (C₁ + 2) ≤ (k : ℝ) ^ (C₁ + 2) * k := by
        have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ k by linarith) h5
        linarith
      push_cast
      rw [h4]
      linarith
    have hLb : L ≤ DL * Lk := logL_le h₀ hk1 hLk1 (Nat.cast_nonneg t) htk (Nat.cast_nonneg _) hNNr
      (by linarith)
    have hm'b : (m' : ℝ) ≤ 16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|) + 1 := by
      have h1 : 16 ^ (q / 2) * (a * L + Real.log (2 * q * p / ε)) ≤
          16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|) := by
        have h3 : Real.log (2 * q * p / ε) ≤ |Real.log (2 * q * p / ε)| := le_abs_self _
        rw [hh₀]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 0 ≤ 16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|) := by positivity
      calc (m' : ℝ) = ⌈16 ^ (q / 2) * (a * L + Real.log (2 * q * p / ε))⌉₊ := by
            rw [hm']
            unfold mPrime
            rfl
        _ ≤ ⌈16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|)⌉₊ := by
            exact_mod_cast Nat.ceil_mono h1
        _ ≤ 16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|) + 1 := (Nat.ceil_lt_add_one h2).le
    have haL : (a : ℝ) * L ≤ DL * (4 * q ^ 2 * CR / ε ^ 2 + 1) * t / lam := by
      have h1 : (a : ℝ) * L ≤ (4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) / ε ^ 2 + 1) * (DL * Lk) :=
        mul_le_mul ha2.le hLb hL0 (by positivity)
      have hlam0 : 0 ≤ lam := by linarith
      have hab : (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) ≤ CR * Qr := by
        have e1 : Cp / Real.sqrt k = Cp * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_neg hk0.le, div_eq_mul_inv]
        rw [e1, hCR, hQr]
        have hx : 0 ≤ (N : ℝ) * (k : ℝ) ^ (-α) := by positivity
        have hy : 0 ≤ (Nr : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        have h20 : 0 ≤ 20.5 * (h₀ : ℝ) * Cp := by positivity
        have e2 : (N : ℝ) * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) *
            (Cp * (k : ℝ) ^ (-(1 / 2 : ℝ)))) = CA * ((N : ℝ) * (k : ℝ) ^ (-α)) +
            20.5 * (h₀ : ℝ) * Cp * ((Nr : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [hh₀]
          ring
        rw [e2]
        have e3 : (CA + 20.5 * (h₀ : ℝ) * Cp) * ((N : ℝ) * (k : ℝ) ^ (-α) +
            (Nr : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) = CA * ((N : ℝ) * (k : ℝ) ^ (-α)) +
            20.5 * (h₀ : ℝ) * Cp * ((Nr : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) +
            (CA * ((Nr : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) + 20.5 * (h₀ : ℝ) * Cp *
              ((N : ℝ) * (k : ℝ) ^ (-α))) := by ring
        rw [e3]
        have := mul_nonneg hCA0 hy
        have := mul_nonneg h20 hx
        linarith
      have h2 : Qr * Lk ≤ t / lam := by
        rw [le_div_iff₀ (by linarith)]
        have h4 : Qr * Lk ≤ (Qr + 1) * Lk := mul_le_mul_of_nonneg_right (by linarith) hLk0.le
        calc Qr * Lk * lam ≤ (Qr + 1) * Lk * lam := mul_le_mul_of_nonneg_right h4 hlam0
          _ = lam * (Qr + 1) * Lk := by ring
          _ ≤ t := htlo
      have h3 : Lk ≤ t / lam := by
        rw [le_div_iff₀ (by linarith)]
        have h4 : Lk ≤ (Qr + 1) * Lk := le_mul_of_one_le_left hLk0.le (by linarith)
        calc Lk * lam ≤ (Qr + 1) * Lk * lam := mul_le_mul_of_nonneg_right h4 hlam0
          _ = lam * (Qr + 1) * Lk := by ring
          _ ≤ t := htlo
      have hc : 0 ≤ 4 * (q : ℝ) ^ 2 / ε ^ 2 := by positivity
      calc (a : ℝ) * L ≤ (4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) / ε ^ 2 + 1) * (DL * Lk) := h1
        _ ≤ (4 * q ^ 2 / ε ^ 2 * (CR * Qr) + 1) * (DL * Lk) := by
            have h5 : 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) / ε ^ 2 ≤ 4 * q ^ 2 / ε ^ 2 * (CR * Qr) := by
              rw [mul_div_right_comm]
              exact mul_le_mul_of_nonneg_left hab hc
            have h6 : 0 ≤ DL * Lk := by positivity
            exact mul_le_mul_of_nonneg_right (by linarith) h6
        _ = DL * ((4 * q ^ 2 * CR / ε ^ 2) * (Qr * Lk) + Lk) := by ring
        _ ≤ DL * ((4 * q ^ 2 * CR / ε ^ 2) * (t / lam) + t / lam) := by
            have : 0 ≤ 4 * (q : ℝ) ^ 2 * CR / ε ^ 2 := by positivity
            gcongr
        _ = DL * (4 * q ^ 2 * CR / ε ^ 2 + 1) * t / lam := by ring
    have hcast : (((2 * (q / 2) * m' : ℕ) : ℝ)) = 2 * h₀ * m' := by
      rw [hh₀]
      push_cast
      ring
    rw [hcast]
    have h16 : (0 : ℝ) ≤ 16 ^ h₀ := by positivity
    calc 2 * (h₀ : ℝ) * m' + Real.log p
        ≤ 2 * h₀ * (16 ^ h₀ * (a * L + |Real.log (2 * q * p / ε)|) + 1) + Real.log p := by
          have h4 : (0 : ℝ) ≤ 2 * h₀ := by positivity
          have := mul_le_mul_of_nonneg_left hm'b h4
          linarith
      _ ≤ 2 * h₀ * (16 ^ h₀ * (DL * (4 * q ^ 2 * CR / ε ^ 2 + 1) * t / lam +
            |Real.log (2 * q * p / ε)|) + 1) + Real.log p := by
          have h4 : (0 : ℝ) ≤ 2 * h₀ * 16 ^ h₀ := by positivity
          have := mul_le_mul_of_nonneg_left haL h4
          linarith
      _ = K₁ * t / lam + K₀ := by
          rw [hK₁, hK₀]
          ring
  have htr : (0 : ℝ) < t := by linarith
  have hT1 : Cq * ((((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / t) ≤ η / 10 + η / 10 := by
    have h1 : Cq * ((((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / t) ≤ Cq * K₁ / lam + Cq * K₀ / t := by
      rw [mul_div_assoc', div_le_iff₀ htr]
      have := mul_le_mul_of_nonneg_left hv hCq0
      calc Cq * (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) ≤ Cq * (K₁ * t / lam + K₀) := this
        _ = (Cq * K₁ / lam + Cq * K₀ / t) * t := by field_simp
    have h2 : Cq * K₀ / t ≤ η / 10 := by
      rw [div_le_iff₀ htr]
      have : 10 * Cq * K₀ / η ≤ t := le_trans hMK htM
      rw [div_le_iff₀ hη] at this
      linarith
    linarith
  have hT2 : Cq * (1 / Real.sqrt t) ≤ η / 10 := by
    have h1 : 10 * Cq / η ≤ Real.sqrt t := by
      rw [show 10 * Cq / η = Real.sqrt ((10 * Cq / η) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (le_trans hMC htM)
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr htr
    rw [mul_one_div, div_le_iff₀ hst]
    rw [div_le_iff₀ hη] at h1
    linarith
  have hT3 : 2 * N * βg / B.card ≤ η / 10 := by
    have hBpos : (0 : ℝ) < B.card := by
      have : (0 : ℝ) < ε₀ * k := by positivity
      linarith
    have hg := gated_le2 hα0 hβ0 (k := (k : ℝ)) (N := (N : ℝ)) (Nr := (Nr : ℝ)) (lam := lam)
      (δ := δ) (t := (t : ℝ)) (by linarith) hLk1 hlam1 hδ0.le hδ1 hN0 hNr0 hNA.1 hNA.2 hN2Nr
      (Nat.cast_nonneg t) (by rw [hQr] at hthi; linarith)
    have h1 : 2 * N * βg / B.card ≤ (2 * CC' / ε₀) * ((N : ℝ) * Real.sqrt (t * Lk) *
        (k : ℝ) ^ (-min α β) / k) := by
      rw [hβgdef, div_le_iff₀ hBpos]
      have hkey : 0 ≤ 2 * CC' * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) :=
        by positivity
      have e : (2 * CC' / ε₀) * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β) / k) * B.card =
          2 * CC' * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) * (B.card / (ε₀ * k)) := by
        field_simp
      rw [e]
      have h5 : 1 ≤ (B.card : ℝ) / (ε₀ * k) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc 2 * (N : ℝ) * (CC' * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β))
          = 2 * CC' * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) := by ring
        _ ≤ 2 * CC' * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β)) *
            ((B.card : ℝ) / (ε₀ * k)) := le_mul_of_one_le_right hkey h5
    have h2 : (2 * CC' / ε₀) * ((N : ℝ) * Real.sqrt (t * Lk) * (k : ℝ) ^ (-min α β) / k) ≤
        (2 * CC' / ε₀) * (3 * Real.sqrt (2 * lam) * Real.sqrt δ) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    linarith
  have hT4 : 2 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) / (ε * (a + 1)) ≤ ε / 2 := by
    have ha3 : 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) ≤ ε ^ 2 * (a + 1) := by
      rw [div_le_iff₀ (by positivity)] at ha1
      have : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
      calc 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) ≤ a * ε ^ 2 := ha1
        _ ≤ ε ^ 2 * (a + 1) := by rw [mul_add, mul_one, mul_comm]; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have e1 : 2 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) * 2 = 4 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α)) + Nr * (20.5 * ((q / 2 : ℕ) : ℝ) * (Cp / Real.sqrt k))) := by
      ring
    have e2 : ε * (ε * (a + 1)) = ε ^ 2 * (a + 1) := by ring
    rw [e1, e2]
    exact ha3
  have hfin : Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / t + 1 / Real.sqrt t) =
      Cq * ε + Cq * ((((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / t) + Cq * (1 / Real.sqrt t) := by
    ring
  rw [hfin] at havg
  linarith

end HTRem

open HTRem in
/-- **Remark 7.31(c)**, given Lemma 7.19. -/
theorem tp_rem_ht_of (hJ : tp_lem_swap_junta) : tp_rem_ht :=
  fun q hq p hp hpq α β c₀ c₁ ε₀ C₁ C' hα hβ hc₀ hc₀₁ hε₀ hε₀1 hC₁ η hη =>
    core_R hJ q hq p hp hpq α β c₀ c₁ ε₀ C₁ C' hα hβ hc₀ hc₀₁ hε₀ hε₀1 hC₁ η hη

end EpRigidity
