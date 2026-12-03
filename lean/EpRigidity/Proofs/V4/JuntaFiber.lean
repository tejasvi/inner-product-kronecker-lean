import EpRigidity.Statements.S7Junta
import EpRigidity.Proofs.V4.FrameGrid
import EpRigidity.Proofs.V4.FrameReduction
import EpRigidity.Proofs.V4.MwOSL

/-!
# Fibers with a fixed outside: product formula, level densities and binomial tails

For `G ⊆ [k]` and a point `(x₀, y₀)`, the fiber is the set of `(x, y)` that agree with `(x₀, y₀)`
outside `G`; it has `4^{|G|}` points.

* `sum_fiber_prod`: for functions `φ_i : {0,1}² → R`,
  `∑_{(x,y) in the fiber} ∏_i φ_i(x_i, y_i) = ∏_{i∈G} ∑_{a,b} φ_i(a, b) · ∏_{i∉G} φ_i(x₀ᵢ, y₀ᵢ)`.
* `level_card_bound`: with `ω = e^{2πi/q}`, `∑_{fiber} ω^{j⟨x,y⟩} = ω^{j c₀}(3 + ω^j)^{|G|}`, so the
  level `b` has `|q · #(L_b ∩ fiber) − 4^{|G|}| ≤ (q − 1)(4λ_q)^{|G|}`; `exists_level_lower`: for
  `|G| ≥ g₀(q)` every level has at least `4^{|G|}/(2q)` points of the fiber.
* `card_fiber_count_lt`: for `D ⊆ G` and a pattern `(a, b)`, the count `#{i ∈ D : x_i = a, y_i = b}`
  is `Bin(|D|, 1/4)` on the fiber and is below `|D|/8` for at most `e^{−|D|/32} 4^{|G|}` points.
* `tp_lem_swap_junta_A_holds`: for `h ≤ h₀` the active set for `h`-moves is contained in the one for
  `h₀`-moves, and the extra gates do not jump on `h`-moves (since `|δ_w(ω)| ≤ h ρ_S(w)`).
-/

open Finset

namespace EpRigidity

namespace JuntaFiber

open TP Classical

variable {k : ℕ}

/-! ## The product formula -/

theorem sum_prod_cube {R : Type*} [CommSemiring R] (ψ : Fin k → Fin 2 → Fin 2 → R) :
    ∑ z : BVec k × BVec k, ∏ i, ψ i (z.1 i) (z.2 i) = ∏ i, ∑ a, ∑ b, ψ i a b := by
  rw [Fintype.sum_prod_type]
  simp only [← Fintype.prod_sum]
  rw [← Fintype.prod_sum (fun i b => ∑ j, ψ i b j)]

/-- The fiber of `(x₀, y₀)` over `G`. -/
noncomputable def fiber (G : Finset (Fin k)) (x₀ y₀ : BVec k) : Finset (BVec k × BVec k) :=
  univ.filter fun z => agreeOut G x₀ y₀ z.1 z.2

theorem mem_fiber {G : Finset (Fin k)} {x₀ y₀ : BVec k} {z : BVec k × BVec k} :
    z ∈ fiber G x₀ y₀ ↔ agreeOut G x₀ y₀ z.1 z.2 := by
  simp [fiber]

theorem sum_fiber_prod {R : Type*} [CommSemiring R] (G : Finset (Fin k)) (x₀ y₀ : BVec k)
    (φ : Fin k → Fin 2 → Fin 2 → R) :
    ∑ z ∈ fiber G x₀ y₀, ∏ i, φ i (z.1 i) (z.2 i) =
      (∏ i ∈ G, ∑ a, ∑ b, φ i a b) * ∏ i ∈ Gᶜ, φ i (x₀ i) (y₀ i) := by
  set ψ : Fin k → Fin 2 → Fin 2 → R := fun i a b =>
    if i ∈ G ∨ (a = x₀ i ∧ b = y₀ i) then φ i a b else 0 with hψ
  have h1 : ∀ z : BVec k × BVec k,
      (if agreeOut G x₀ y₀ z.1 z.2 then ∏ i, φ i (z.1 i) (z.2 i) else 0) =
        ∏ i, ψ i (z.1 i) (z.2 i) := by
    intro z
    split_ifs with hz
    · refine prod_congr rfl fun i _ => ?_
      simp only [hψ]
      rw [if_pos]
      by_cases hi : i ∈ G
      · exact Or.inl hi
      · exact Or.inr (hz i hi)
    · unfold agreeOut at hz
      push Not at hz
      obtain ⟨i, hi, hne⟩ := hz
      symm
      refine prod_eq_zero (mem_univ i) ?_
      simp only [hψ]
      rw [if_neg]
      push Not
      exact ⟨hi, hne⟩
  rw [fiber, sum_filter]
  simp only [h1]
  rw [sum_prod_cube, ← prod_mul_prod_compl G]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    simp [hψ, hi]
  · refine prod_congr rfl fun i hi => ?_
    rw [mem_compl] at hi
    simp only [hψ, hi, false_or]
    rw [Fintype.sum_eq_single (x₀ i)]
    · rw [Fintype.sum_eq_single (y₀ i)]
      · simp
      · intro b hb
        simp [hb]
    · intro a ha
      refine sum_eq_zero fun b _ => ?_
      simp [ha]

theorem card_fiber (G : Finset (Fin k)) (x₀ y₀ : BVec k) :
    (fiber G x₀ y₀).card = 4 ^ G.card := by
  have h := sum_fiber_prod (R := ℕ) G x₀ y₀ (fun _ _ _ => 1)
  simp only [prod_const_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [h, prod_const]

theorem card_fiber_real (G : Finset (Fin k)) (x₀ y₀ : BVec k) :
    ((fiber G x₀ y₀).card : ℝ) = 4 ^ G.card := by
  rw [card_fiber]
  push_cast
  ring

/-! ## Level densities on a fiber -/

open FrameReduction in
theorem sum_fiber_pow_ip (G : Finset (Fin k)) (x₀ y₀ : BVec k) (z : ℂ) :
    ∑ p ∈ fiber G x₀ y₀, z ^ (ip p.1 p.2) =
      (3 + z) ^ G.card * z ^ (∑ i ∈ Gᶜ, (x₀ i : ℕ) * (y₀ i : ℕ)) := by
  have h1 : ∀ p : BVec k × BVec k, z ^ (ip p.1 p.2) =
      ∏ i, (fun (_ : Fin k) (a b : Fin 2) => z ^ ((a : ℕ) * (b : ℕ))) i (p.1 i) (p.2 i) := by
    intro p
    rw [ip, Finset.prod_pow_eq_pow_sum]
  have h2 := sum_fiber_prod G x₀ y₀ (fun (_ : Fin k) (a b : Fin 2) => z ^ ((a : ℕ) * (b : ℕ)))
  simp only [h1]
  rw [h2, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [prod_const]
  congr 1
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_mul, mul_zero, one_mul,
    pow_zero, pow_one]
  ring

open FrameReduction in
theorem card_mul_q_fiber {q : ℕ} (hq : q ≠ 0) (G : Finset (Fin k)) (x₀ y₀ : BVec k) (c : ℕ) :
    (q : ℂ) * (((fiber G x₀ y₀).filter fun p => q ∣ ip p.1 p.2 + c).card : ℂ) =
      ∑ j ∈ range q, ω q ^ (j * (c + ∑ i ∈ Gᶜ, (x₀ i : ℕ) * (y₀ i : ℕ))) *
        (3 + ω q ^ j) ^ G.card := by
  have h1 : (q : ℂ) * (((fiber G x₀ y₀).filter fun p => q ∣ ip p.1 p.2 + c).card : ℂ) =
      ∑ p ∈ fiber G x₀ y₀, ∑ j ∈ range q, ω q ^ (j * (ip p.1 p.2 + c)) := by
    simp only [geom_root hq]
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e : ∀ p : BVec k × BVec k, ω q ^ (j * (ip p.1 p.2 + c)) =
      ω q ^ (j * c) * (ω q ^ j) ^ (ip p.1 p.2) := fun p => by
    rw [← pow_mul, ← pow_add]
    ring_nf
  simp only [e]
  rw [← mul_sum, sum_fiber_pow_ip, ← pow_mul]
  rw [mul_comm ((3 + ω q ^ j) ^ G.card), ← mul_assoc, ← pow_add]
  ring_nf

theorem onLevel_iff_dvd {q : ℕ} [NeZero q] (b : ZMod q) (x y : BVec k) :
    OnLevel q b x y ↔ q ∣ ip x y + (-b).val := by
  unfold OnLevel
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← sub_eq_add_neg, sub_eq_zero]

/-- The number of points of the level `b` in the fiber is within `(q − 1)(4λ_q)^{|G|}/q` of
`4^{|G|}/q`. -/
theorem level_card_bound {q : ℕ} (hq : 2 ≤ q) (G : Finset (Fin k)) (x₀ y₀ : BVec k) (b : ZMod q) :
    |(q : ℝ) * ((levelSet q b G x₀ y₀).card : ℝ) - 4 ^ G.card| ≤
      (q - 1) * (4 ^ G.card * lamQ q ^ G.card) := by
  open FrameReduction in
  have hq0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hq0⟩
  set c := (-b).val
  set c₀ := ∑ i ∈ Gᶜ, (x₀ i : ℕ) * (y₀ i : ℕ)
  have hset : levelSet q b G x₀ y₀ = (fiber G x₀ y₀).filter fun p => q ∣ ip p.1 p.2 + c := by
    ext z
    simp only [levelSet, fiber, mem_filter, mem_univ, true_and, onLevel_iff_dvd]
    exact Iff.rfl
  set S := ((levelSet q b G x₀ y₀).card : ℝ) with hS
  have hmain := card_mul_q_fiber hq0 G x₀ y₀ c
  rw [← hset, ← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < q))] at hmain
  simp only [zero_mul, pow_zero, one_mul] at hmain
  have hlam0 : 0 ≤ lamQ q := by unfold lamQ; positivity
  have hbound : ‖∑ j ∈ (range q).erase 0, ω q ^ (j * (c + c₀)) * (3 + ω q ^ j) ^ G.card‖ ≤
      (q - 1) * (4 * lamQ q) ^ G.card := by
    calc ‖∑ j ∈ (range q).erase 0, ω q ^ (j * (c + c₀)) * (3 + ω q ^ j) ^ G.card‖
        ≤ ∑ j ∈ (range q).erase 0, ‖ω q ^ (j * (c + c₀)) * (3 + ω q ^ j) ^ G.card‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ (range q).erase 0, (4 * lamQ q) ^ G.card := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_erase, mem_range] at hj
          rw [norm_mul, norm_omega_pow, one_mul, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le hq (by omega) hj.2) _
      _ = (q - 1) * (4 * lamQ q) ^ G.card := by
          rw [sum_const, card_erase_of_mem (mem_range.mpr (by omega)), card_range, nsmul_eq_mul]
          push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
          ring
  have hreal : ((q : ℝ) * S : ℝ) - 4 ^ G.card =
      ((∑ j ∈ (range q).erase 0, ω q ^ (j * (c + c₀)) * (3 + ω q ^ j) ^ G.card : ℂ)).re := by
    have := congrArg Complex.re hmain
    simp only [Complex.add_re] at this
    have e1 : ((q : ℂ) * (S : ℂ)).re = (q : ℝ) * S := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have e2 : ((3 + 1 : ℂ) ^ G.card).re = 4 ^ G.card := by
      rw [show (3 + 1 : ℂ) = ((4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hS] at e1
    push_cast at e1 this ⊢
    rw [e1] at this
    have e2' : ((3 + 1 : ℂ) ^ G.card).re = 4 ^ G.card := e2
    linarith [this, e2']
  have hre := Complex.abs_re_le_norm
    (∑ j ∈ (range q).erase 0, ω q ^ (j * (c + c₀)) * (3 + ω q ^ j) ^ G.card)
  rw [← hreal] at hre
  rw [mul_pow] at hbound
  linarith

/-- For `|G| ≥ g₀(q)` every level has at least `4^{|G|}/(2q)` points of the fiber. -/
theorem exists_level_lower {q : ℕ} (hq : 2 ≤ q) :
    ∃ g₀ : ℕ, ∀ (k : ℕ) (G : Finset (Fin k)) (x₀ y₀ : BVec k) (b : ZMod q), g₀ ≤ G.card →
      (4 : ℝ) ^ G.card / (2 * q) ≤ ((levelSet q b G x₀ y₀).card : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlam1 := MwOSL.lamQ_lt_one hq
  have hlam0 : 0 ≤ lamQ q := by unfold lamQ; positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * q) by positivity) hlam1
  refine ⟨n, fun k G x₀ y₀ b hG => ?_⟩
  have hb := level_card_bound hq G x₀ y₀ b
  have hpow : lamQ q ^ G.card ≤ lamQ q ^ n := pow_le_pow_of_le_one hlam0 hlam1.le hG
  have h4 : (0 : ℝ) < 4 ^ G.card := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hl : (q - 1) * (4 ^ G.card * lamQ q ^ G.card) ≤ 4 ^ G.card / 2 := by
    have : lamQ q ^ G.card ≤ 1 / (2 * q) := hpow.trans hn.le
    calc (q - 1) * (4 ^ G.card * lamQ q ^ G.card) ≤ q * (4 ^ G.card * (1 / (2 * q))) := by
          gcongr
          linarith
      _ = 4 ^ G.card / 2 := by field_simp
  have := neg_abs_le ((q : ℝ) * ((levelSet q b G x₀ y₀).card : ℝ) - 4 ^ G.card)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ## Binomial tails on a fiber -/

theorem sum_exp_neg_count_fiber (G D : Finset (Fin k)) (hD : D ⊆ G) (x₀ y₀ : BVec k)
    (a b : Fin 2) :
    ∑ z ∈ fiber G x₀ y₀, Real.exp (-((D.filter fun i => z.1 i = a ∧ z.2 i = b).card : ℝ)) =
      4 ^ G.card * ((3 + Real.exp (-1)) / 4) ^ D.card := by
  set φ : Fin k → Fin 2 → Fin 2 → ℝ := fun i a' b' =>
    if i ∈ D ∧ a' = a ∧ b' = b then Real.exp (-1) else 1 with hφ
  have h1 : ∀ z : BVec k × BVec k,
      Real.exp (-((D.filter fun i => z.1 i = a ∧ z.2 i = b).card : ℝ)) =
        ∏ i, φ i (z.1 i) (z.2 i) := by
    intro z
    have hc : ((D.filter fun i => z.1 i = a ∧ z.2 i = b).card : ℝ) =
        ∑ i, if i ∈ D ∧ z.1 i = a ∧ z.2 i = b then (1 : ℝ) else 0 := by
      rw [sum_boole]
      congr 2
      ext i
      simp
    rw [hc, ← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    simp only [hφ]
    split_ifs <;> simp
  simp only [h1]
  rw [sum_fiber_prod]
  have h2 : ∀ i ∈ G, ∑ a' : Fin 2, ∑ b' : Fin 2, φ i a' b' =
      if i ∈ D then 3 + Real.exp (-1) else 4 := by
    intro i _
    simp only [hφ, Fin.sum_univ_two]
    by_cases hi : i ∈ D
    · rcases FrameBasic.fin2_cases a with ha | ha <;> subst ha <;>
        rcases FrameBasic.fin2_cases b with hb | hb <;> subst hb <;> simp [hi] <;> ring
    · simp [hi]
      norm_num
  have h3 : ∀ i ∈ Gᶜ, φ i (x₀ i) (y₀ i) = 1 := by
    intro i hi
    have : i ∉ D := fun h => (mem_compl.mp hi) (hD h)
    simp [hφ, this]
  rw [prod_congr rfl h2, prod_congr rfl h3, prod_const_one, mul_one, prod_ite, prod_const,
    prod_const, filter_mem_eq_inter, inter_eq_right.mpr hD]
  have hcard : (G.filter fun i => i ∉ D).card = G.card - D.card := by
    rw [filter_not, filter_mem_eq_inter, inter_eq_right.mpr hD, card_sdiff_of_subset hD]
  rw [hcard]
  have hDG : D.card ≤ G.card := card_le_card hD
  have e : (4 : ℝ) ^ G.card = 4 ^ (G.card - D.card) * 4 ^ D.card := by
    rw [← pow_add, Nat.sub_add_cancel hDG]
  rw [e, div_pow, mul_comm ((3 + Real.exp (-1)) ^ D.card)]
  field_simp

theorem card_fiber_count_lt (G D : Finset (Fin k)) (hD : D ⊆ G) (x₀ y₀ : BVec k) (a b : Fin 2) :
    (((fiber G x₀ y₀).filter fun z =>
        ((D.filter fun i => z.1 i = a ∧ z.2 i = b).card : ℝ) < D.card / 8).card : ℝ) ≤
      4 ^ G.card * Real.exp (-(D.card : ℝ) / 32) := by
  set S := (fiber G x₀ y₀).filter fun z =>
    ((D.filter fun i => z.1 i = a ∧ z.2 i = b).card : ℝ) < D.card / 8 with hS
  have hmk : (S.card : ℝ) * Real.exp (-(D.card / 8 : ℝ)) ≤
      ∑ z ∈ fiber G x₀ y₀, Real.exp (-((D.filter fun i => z.1 i = a ∧ z.2 i = b).card : ℝ)) := by
    calc (S.card : ℝ) * Real.exp (-(D.card / 8 : ℝ)) = ∑ _z ∈ S, Real.exp (-(D.card / 8 : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, Real.exp (-((D.filter fun i => z.1 i = a ∧ z.2 i = b).card : ℝ)) := by
          refine sum_le_sum fun z hz => ?_
          rw [hS, mem_filter] at hz
          exact Real.exp_le_exp.mpr (by linarith [hz.2])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          (Real.exp_pos _).le
  rw [sum_exp_neg_count_fiber G D hD] at hmk
  have hpow : ((3 + Real.exp (-1)) / 4) ^ D.card ≤ Real.exp (-(5 / 32)) ^ D.card :=
    pow_le_pow_left₀ (by positivity) FrameGrid.exp_bound _
  rw [← Real.exp_nat_mul] at hpow
  have hpos : 0 < Real.exp (-(D.card / 8 : ℝ)) := Real.exp_pos _
  have : (S.card : ℝ) ≤ 4 ^ G.card * Real.exp (D.card * -(5 / 32)) /
      Real.exp (-(D.card / 8 : ℝ)) := by
    rw [le_div_iff₀ hpos]
    calc (S.card : ℝ) * Real.exp (-(D.card / 8 : ℝ)) ≤
          4 ^ G.card * ((3 + Real.exp (-1)) / 4) ^ D.card := hmk
      _ ≤ 4 ^ G.card * Real.exp (D.card * -(5 / 32)) := by gcongr
  refine this.trans (le_of_eq ?_)
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

end JuntaFiber

/-! ## The claim inside Lemma 7.19 -/

open TP Classical in
theorem tp_lem_swap_junta_A_holds : tp_lem_swap_junta_A := by
  intro k N p h h₀ S w c d x y hh hhh
  have hhR : (h : ℝ) ≤ h₀ := by exact_mod_cast hhh
  refine ⟨fun l hl => ?_, fun l hl I J hm hIJ => ?_⟩
  · simp only [closureActive, mem_filter, mem_univ, true_and] at hl ⊢
    obtain ⟨hc, h1, h2⟩ := hl
    have hρ := FrameGrid.rho_nonneg S (w l)
    refine ⟨hc, ?_, ?_⟩
    · have : (h : ℝ) * rho S (w l) ≤ h₀ * rho S (w l) := mul_le_mul_of_nonneg_right hhR hρ
      linarith
    · have : (h : ℝ) * rho S (w l) ≤ h₀ * rho S (w l) := mul_le_mul_of_nonneg_right hhR hρ
      linarith
  · rw [mem_sdiff] at hl
    obtain ⟨hl1, hl2⟩ := hl
    simp only [closureActive, mem_filter, mem_univ, true_and] at hl1 hl2
    refine FrameGrid.jumpT_eq_zero_of_inactive hm hIJ (w l) fun hact => hl2 ⟨hl1.1, hact⟩

end EpRigidity
