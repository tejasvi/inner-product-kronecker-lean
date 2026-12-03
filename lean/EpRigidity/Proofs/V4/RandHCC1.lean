import EpRigidity.Proofs.V4.FrameReduction
import EpRigidity.Proofs.V4.RemHCPi

/-!
# Corollary 7.51: `π_q ≥ 1/(2q)` for `2 ≤ q ≤ √k/2`

With `ω = e^{2πi/q}`, `q·#{q ∣ ⟨x,y⟩ + c} = ∑_{j<q} ω^{jc}(3 + ω^j)^k`. For `1 ≤ j < q`,
`(|3 + ω^j|/4)² = 1 − (3/4) sin²(πj/q)` and `sin(πj/q) ≥ 2m/q` with `m = min(j, q − j)`, so
`(|3 + ω^j|/4)^k ≤ ρ^j + ρ^{q−j}` with `ρ = e^{−3k/(2q²)}` (`norm_div4_le`). Hence
`q·Pr[q ∣ ⟨x,y⟩ + c] ≥ 1 − ∑_{1≤j<q}(ρ^j + ρ^{q−j}) ≥ 1 − 4ρ` once `ρ ≤ 1/2`
(`card_level_rel`, `geom_erase`). Unbalanced inputs have probability at most
`2e^{−k/18} + 4e^{−k/162}`, and `q ≤ √k/2` gives `ρ ≤ e^{−6}` (`piQ_ge`).
-/

open Finset Filter Topology

namespace EpRigidity

namespace RandHC

open TP FrameReduction Classical

variable {k q : ℕ}

theorem norm_div4_le (hq : 2 ≤ q) {j : ℕ} (hj1 : 1 ≤ j) (hjq : j < q) :
    (‖(3 : ℂ) + ω q ^ j‖ / 4) ^ k ≤
      Real.exp (-(3 * k / (2 * q ^ 2))) ^ j + Real.exp (-(3 * k / (2 * q ^ 2))) ^ (q - j) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set s := Real.sin (Real.pi * j / q) with hs
  have hnorm : ‖(3 : ℂ) + ω q ^ j‖ ^ 2 = 16 - 12 * s ^ 2 := by
    rw [omega_pow_eq, ← Complex.normSq_eq_norm_sq, normSq_three_add]
    have hc : Real.cos (2 * Real.pi * j / q) = 1 - 2 * s ^ 2 := by
      rw [show 2 * Real.pi * j / q = 2 * (Real.pi * j / q) by ring, Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq (Real.pi * j / q)
      rw [hs]
      linarith
    rw [hc]
    ring
  have ha0 : 0 ≤ ‖(3 : ℂ) + ω q ^ j‖ / 4 := by positivity
  have ha : ‖(3 : ℂ) + ω q ^ j‖ / 4 ≤ Real.exp (-(3 / 8) * s ^ 2) := by
    have h2 : (‖(3 : ℂ) + ω q ^ j‖ / 4) ^ 2 ≤ Real.exp (-(3 / 8) * s ^ 2) ^ 2 := by
      rw [← Real.exp_nat_mul, div_pow, hnorm]
      have e1 : (16 - 12 * s ^ 2) / (4 : ℝ) ^ 2 = -(3 / 4) * s ^ 2 + 1 := by ring
      have e2 : ((2 : ℕ) : ℝ) * (-(3 / 8) * s ^ 2) = -(3 / 4) * s ^ 2 := by push_cast; ring
      rw [e1, e2]
      exact Real.add_one_le_exp _
    exact (pow_le_pow_iff_left₀ ha0 (Real.exp_pos _).le two_ne_zero).mp h2
  have hak : (‖(3 : ℂ) + ω q ^ j‖ / 4) ^ k ≤ Real.exp (k * (-(3 / 8) * s ^ 2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ ha0 ha k
  have hsm : ∀ m : ℕ, (m = j ∨ m = q - j) → 2 * m ≤ q → 2 * (m : ℝ) / q ≤ s := by
    intro m hm h2m
    have hsin : s = Real.sin (Real.pi * m / q) := by
      rcases hm with h | h
      · rw [h, hs]
      · rw [h, hs, Nat.cast_sub hjq.le]
        have e : Real.pi * ((q : ℝ) - j) / q = Real.pi - Real.pi * j / q := by
          rw [eq_sub_iff_add_eq, ← add_div, ← mul_add, sub_add_cancel, mul_div_assoc,
            div_self hqr.ne', mul_one]
        rw [e, Real.sin_pi_sub]
    rw [hsin]
    have h0 : 0 ≤ Real.pi * m / q := by positivity
    have h1 : Real.pi * m / q ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hqr (by norm_num)]
      have : (2 * m : ℝ) ≤ q := by exact_mod_cast h2m
      nlinarith [Real.pi_pos]
    have := Real.mul_le_sin h0 h1
    calc 2 * (m : ℝ) / q = 2 / Real.pi * (Real.pi * m / q) := by
          field_simp
      _ ≤ _ := this
  have hρ : ∀ m : ℕ, (m = j ∨ m = q - j) → 1 ≤ m → 2 * m ≤ q →
      (‖(3 : ℂ) + ω q ^ j‖ / 4) ^ k ≤ Real.exp (-(3 * k / (2 * q ^ 2))) ^ m := by
    intro m hm hm1 h2m
    refine hak.trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 := hsm m hm h2m
    have hm0 : (0 : ℝ) ≤ 2 * m / q := by positivity
    have h2 : (2 * (m : ℝ) / q) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hm0 h1 2
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have e : (m : ℝ) * (-(3 * k / (2 * q ^ 2))) = -(3 / 8) * k * (4 * m / q ^ 2) := by
      field_simp
      ring
    rw [e]
    have h3 : 4 * (m : ℝ) / q ^ 2 ≤ s ^ 2 := by
      calc 4 * (m : ℝ) / q ^ 2 ≤ 4 * (m : ℝ) ^ 2 / q ^ 2 := by gcongr; nlinarith
        _ = (2 * (m : ℝ) / q) ^ 2 := by ring
        _ ≤ s ^ 2 := h2
    nlinarith
  by_cases h2j : 2 * j ≤ q
  · exact (hρ j (Or.inl rfl) hj1 h2j).trans (le_add_of_nonneg_right (by positivity))
  · exact (hρ (q - j) (Or.inr rfl) (by omega) (by omega)).trans
      (le_add_of_nonneg_left (by positivity))

theorem card_level_rel (hq : 2 ≤ q) (c : ℕ) {b : ℕ → ℝ}
    (hb : ∀ j, 1 ≤ j → j < q → (‖(3 : ℂ) + ω q ^ j‖ / 4) ^ k ≤ b j) :
    (4 : ℝ) ^ k * (1 - ∑ j ∈ (range q).erase 0, b j) ≤
      q * ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + c).card : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  set S := ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + c).card : ℝ) with hS
  have hmain := card_mul_q (k := k) hq0 c
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < q))] at hmain
  simp only [zero_mul, pow_zero, one_mul] at hmain
  have hbound : ‖∑ j ∈ (range q).erase 0, ω q ^ (j * c) * (3 + ω q ^ j) ^ k‖ ≤
      (4 : ℝ) ^ k * ∑ j ∈ (range q).erase 0, b j := by
    calc ‖∑ j ∈ (range q).erase 0, ω q ^ (j * c) * (3 + ω q ^ j) ^ k‖
        ≤ ∑ j ∈ (range q).erase 0, ‖ω q ^ (j * c) * (3 + ω q ^ j) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ (range q).erase 0, (4 : ℝ) ^ k * b j := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_erase, mem_range] at hj
          rw [norm_mul, norm_omega_pow, one_mul, norm_pow]
          have h := hb j (by omega) hj.2
          rw [div_pow, div_le_iff₀ (by positivity)] at h
          linarith
      _ = (4 : ℝ) ^ k * ∑ j ∈ (range q).erase 0, b j := by rw [mul_sum]
  have hreal : ((q : ℝ) * S : ℝ) - 4 ^ k =
      ((∑ j ∈ (range q).erase 0, ω q ^ (j * c) * (3 + ω q ^ j) ^ k : ℂ)).re := by
    have := congrArg Complex.re hmain
    simp only [Complex.add_re] at this
    have e1 : ((q : ℂ) * (S : ℂ)).re = (q : ℝ) * S := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have e2 : ((3 + 1 : ℂ) ^ k).re = 4 ^ k := by
      rw [show (3 + 1 : ℂ) = ((4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hS] at e1
    push_cast at e1 this ⊢
    rw [e1] at this
    have e2' : ((3 + 1 : ℂ) ^ k).re = 4 ^ k := e2
    linarith [this, e2']
  have hre := Complex.abs_re_le_norm
    (∑ j ∈ (range q).erase 0, ω q ^ (j * c) * (3 + ω q ^ j) ^ k)
  rw [← hreal] at hre
  have := neg_abs_le ((q : ℝ) * S - 4 ^ k)
  have e : (4 : ℝ) ^ k * (1 - ∑ j ∈ (range q).erase 0, b j) =
      4 ^ k - (4 : ℝ) ^ k * ∑ j ∈ (range q).erase 0, b j := by ring
  rw [e]
  linarith

theorem geom_erase {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (q : ℕ) :
    ∑ j ∈ (range q).erase 0, ρ ^ j ≤ 2 * ρ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [range_zero, erase_empty, sum_empty]
    linarith
  have h := Finset.add_sum_erase (range q) (fun j => ρ ^ j) (mem_range.mpr hq)
  simp only [pow_zero] at h
  have hgm := geom_sum_mul ρ q
  have hρq : 0 ≤ ρ ^ q := pow_nonneg hρ0 q
  have hT0 : 0 ≤ ∑ j ∈ (range q).erase 0, ρ ^ j := sum_nonneg fun _ _ => pow_nonneg hρ0 _
  rw [← h] at hgm
  nlinarith [mul_nonneg hT0 (by linarith : (0 : ℝ) ≤ 1 / 2 - ρ)]

theorem sum_erase_reflect (f : ℕ → ℝ) (q : ℕ) :
    ∑ j ∈ (range q).erase 0, f (q - j) = ∑ j ∈ (range q).erase 0, f j := by
  apply Finset.sum_nbij' (fun j => q - j) (fun j => q - j)
  · intro j hj
    simp only [mem_coe, mem_erase, mem_range, ne_eq] at hj ⊢
    omega
  · intro j hj
    simp only [mem_coe, mem_erase, mem_range, ne_eq] at hj ⊢
    omega
  · intro j hj
    simp only [mem_coe, mem_erase, mem_range, ne_eq] at hj
    omega
  · intro j hj
    simp only [mem_coe, mem_erase, mem_range, ne_eq] at hj
    omega
  · intro j _
    rfl

theorem onLevel_iff (hq : 1 ≤ q) (x y : BVec k) : OnLevel q 1 x y ↔ q ∣ ip x y + (q - 1) := by
  unfold OnLevel
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hq, ZMod.natCast_self, Nat.cast_one,
    zero_sub, ← sub_eq_add_neg, sub_eq_zero]

theorem card_unbal_pairs (hk : 0 < k) :
    ((univ.filter fun p : BVec k × BVec k => ¬ Balanced p.1 p.2).card : ℝ) ≤
      4 ^ k * (2 * Real.exp (-((k : ℝ) / 18)) + 4 * Real.exp (-((k : ℝ) / 162))) := by
  rw [show (univ.filter fun p : BVec k × BVec k => ¬ Balanced p.1 p.2).card =
      ∑ x, (univ.filter fun y => ¬ Balanced x y).card from
    ThmM.count_prod_filter (fun x y : BVec k => ¬ Balanced x y)]
  push_cast
  rw [← sum_filter_add_sum_filter_not univ (fun x : BVec k => RemHC.GoodX x)]
  have hcu : ∀ s : Finset (BVec k), (s.card : ℝ) ≤ 2 ^ k := fun s => by
    have := card_le_univ s
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast this
  have h1 : ∑ x ∈ univ.filter (fun x : BVec k => RemHC.GoodX x),
      ((univ.filter fun y => ¬ Balanced x y).card : ℝ) ≤
        2 ^ k * (4 * (2 ^ k * Real.exp (-((k : ℝ) / 162)))) := by
    calc ∑ x ∈ univ.filter (fun x : BVec k => RemHC.GoodX x),
          ((univ.filter fun y => ¬ Balanced x y).card : ℝ)
        ≤ ∑ _x ∈ univ.filter (fun x : BVec k => RemHC.GoodX x),
            (4 * (2 ^ k * Real.exp (-((k : ℝ) / 162)))) := by
          refine sum_le_sum fun x hx => ?_
          have hx' := (mem_filter.mp hx).2
          refine le_trans ?_ (RemHC.card_not_goodY x hx' hk)
          exact_mod_cast card_le_card fun y hy => by
            rw [mem_filter] at hy ⊢
            exact ⟨hy.1, fun hg => hy.2 ((RemHC.balanced_iff x y).mpr ⟨hx', hg⟩)⟩
      _ = ((univ.filter fun x : BVec k => RemHC.GoodX x).card : ℝ) *
            (4 * (2 ^ k * Real.exp (-((k : ℝ) / 162)))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ k * (4 * (2 ^ k * Real.exp (-((k : ℝ) / 162)))) :=
          mul_le_mul_of_nonneg_right (hcu _) (by positivity)
  have h2 : ∑ x ∈ univ.filter (fun x : BVec k => ¬ RemHC.GoodX x),
      ((univ.filter fun y => ¬ Balanced x y).card : ℝ) ≤
        (2 * 2 ^ k * Real.exp (-((k : ℝ) / 18))) * 2 ^ k := by
    calc ∑ x ∈ univ.filter (fun x : BVec k => ¬ RemHC.GoodX x),
          ((univ.filter fun y => ¬ Balanced x y).card : ℝ)
        ≤ ∑ _x ∈ univ.filter (fun x : BVec k => ¬ RemHC.GoodX x), (2 : ℝ) ^ k :=
          sum_le_sum fun x _ => hcu _
      _ = ((univ.filter fun x : BVec k => ¬ RemHC.GoodX x).card : ℝ) * 2 ^ k := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * 2 ^ k * Real.exp (-((k : ℝ) / 18))) * 2 ^ k :=
          mul_le_mul_of_nonneg_right (RemHC.card_not_goodX hk) (by positivity)
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [h4]
  nlinarith [h1, h2]

theorem exp_six_ge : (400 : ℝ) ≤ Real.exp 6 := by
  have h := Real.exp_one_gt_d9
  have h6 : (2.7182818283 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) h.le 6
  rw [← Real.exp_nat_mul] at h6
  norm_num at h6 ⊢
  linarith

/-- The second part of Corollary 7.51: `π_q ≥ 1/(2q)` for `2 ≤ q ≤ √k/2` and large `k`. -/
theorem piQ_ge : ∃ (δ : ℝ) (k₁ : ℕ), 0 < δ ∧ ∀ (q k : ℕ), k₁ ≤ k → 2 ≤ q →
    (q : ℝ) ≤ δ * Real.sqrt k → 1 / (2 * (q : ℝ)) ≤ piQ q k := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (1 / 162)
    (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds
    (show (0 : ℝ) < 0.16 by norm_num)))
  refine ⟨1 / 2, max k₁ 1, by norm_num, fun q k hk hq hqk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have htl := hk₁ k (le_trans (le_max_left _ _) hk)
  simp only [Function.comp] at htl
  rw [← Real.sqrt_eq_rpow] at htl
  have hsq : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hsq2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  -- `ρ ≤ e^{−6}`
  set ρ := Real.exp (-(3 * k / (2 * q ^ 2))) with hρdef
  have hq2 : 4 * (q : ℝ) ^ 2 ≤ k := by nlinarith
  have hρ6 : ρ ≤ Real.exp (-6) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρs : ρ ≤ 1 / 400 := by
    have := exp_six_ge
    have h' : Real.exp (-6) = 1 / Real.exp 6 := by rw [Real.exp_neg, one_div]
    rw [h'] at hρ6
    calc ρ ≤ 1 / Real.exp 6 := hρ6
      _ ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) this
  -- the level density
  have hlev := card_level_rel (k := k) hq (q - 1) (b := fun j => ρ ^ j + ρ ^ (q - j))
    (fun j hj1 hjq => norm_div4_le hq hj1 hjq)
  have hsumb : ∑ j ∈ (range q).erase 0, (ρ ^ j + ρ ^ (q - j)) ≤ 1 / 100 := by
    rw [sum_add_distrib, sum_erase_reflect (fun j => ρ ^ j) q]
    have := geom_erase hρ0 (by linarith) q
    linarith
  have hF : (0 : ℝ) < 4 ^ k := by positivity
  have hlev' : (4 : ℝ) ^ k * (99 / 100) ≤
      q * ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + (q - 1)).card : ℝ) := by
    refine le_trans ?_ hlev
    apply mul_le_mul_of_nonneg_left _ hF.le
    linarith
  have hP : ((univ.filter fun p : BVec k × BVec k => Balanced p.1 p.2 ∧ OnLevel q 1 p.1 p.2).card :
      ℝ) = piQ q k * 4 ^ k := by
    unfold piQ prXY
    rw [div_mul_cancel₀ _ hF.ne']
    congr
  have hsplit : ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + (q - 1)).card : ℝ) ≤
      piQ q k * 4 ^ k + ((univ.filter fun p : BVec k × BVec k => ¬ Balanced p.1 p.2).card : ℝ) := by
    rw [← hP]
    have hu := card_union_le
      (univ.filter fun p : BVec k × BVec k => Balanced p.1 p.2 ∧ OnLevel q 1 p.1 p.2)
      (univ.filter fun p : BVec k × BVec k => ¬ Balanced p.1 p.2)
    have hs : (univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + (q - 1)) ⊆
        (univ.filter fun p : BVec k × BVec k => Balanced p.1 p.2 ∧ OnLevel q 1 p.1 p.2) ∪
          (univ.filter fun p : BVec k × BVec k => ¬ Balanced p.1 p.2) := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_union, mem_filter, mem_filter]
      by_cases hb : Balanced p.1 p.2
      · exact Or.inl ⟨mem_univ _, hb, (onLevel_iff (by omega) p.1 p.2).mpr hp.2⟩
      · exact Or.inr ⟨mem_univ _, hb⟩
    exact_mod_cast (card_le_card hs).trans hu
  have hbal := card_unbal_pairs (k := k) (by omega)
  have hE : Real.exp (-((k : ℝ) / 18)) ≤ Real.exp (-((k : ℝ) / 162)) := by
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ k := hk0.le
    linarith
  set E := Real.exp (-((k : ℝ) / 162)) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hexpeq : Real.exp (-(1 / 162) * (k : ℝ)) = E := by
    rw [hEdef]
    congr 1
    ring
  rw [hexpeq] at htl
  have hqE : (q : ℝ) * E ≤ 8 / 100 := by
    have h1 : (q : ℝ) * E ≤ 1 / 2 * Real.sqrt k * E := mul_le_mul_of_nonneg_right hqk hE0
    linarith
  set B := ((univ.filter fun p : BVec k × BVec k => ¬ Balanced p.1 p.2).card : ℝ)
  set L := ((univ.filter fun p : BVec k × BVec k => q ∣ ip p.1 p.2 + (q - 1)).card : ℝ)
  have hB6 : B ≤ 4 ^ k * (6 * E) := by
    have : (2 * Real.exp (-((k : ℝ) / 18)) + 4 * E) ≤ 6 * E := by linarith
    exact hbal.trans (mul_le_mul_of_nonneg_left this hF.le)
  have hqB : (q : ℝ) * B ≤ 4 ^ k * (48 / 100) := by
    have h1 : (q : ℝ) * B ≤ q * (4 ^ k * (6 * E)) :=
      mul_le_mul_of_nonneg_left hB6 (by positivity)
    have h2 : (q : ℝ) * (4 ^ k * (6 * E)) = 4 ^ k * (6 * (q * E)) := by ring
    have h3 : (4 : ℝ) ^ k * (6 * (q * E)) ≤ 4 ^ k * (48 / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) hF.le
    linarith
  have hqL : (q : ℝ) * L ≤ q * (piQ q k * 4 ^ k) + q * B := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hsplit (by positivity)
  have hkey : (4 : ℝ) ^ k * (51 / 100) ≤ (q * piQ q k) * 4 ^ k := by
    have : (q : ℝ) * (piQ q k * 4 ^ k) = (q * piQ q k) * 4 ^ k := by ring
    linarith
  have hqp : (51 / 100 : ℝ) ≤ q * piQ q k := by
    rw [mul_comm ((4 : ℝ) ^ k)] at hkey
    exact le_of_mul_le_mul_right hkey hF
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end RandHC

end EpRigidity
