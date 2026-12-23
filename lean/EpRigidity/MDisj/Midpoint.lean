import EpRigidity.MDisj.PriceDefs

/-!
# The graph of [Williams, Lemma 3.2] at `s = 16`, its tensor powers, and `WilliamsDisjSpr`

The combinatorial half of the cited input of Theorem 6.14 of arXiv:2612.00720v7. On the grid
`V = {0, …, 2^16 - 1}^16` (`K₀ = 2^256` points per side) let `G₀` join `x` and `z` when
`‖x - z‖² = D`, for a most frequent value `D` of the squared distance (`exists_dist`). Since
`‖x - z‖² < 2^36`, `G₀` has at least `2^{-36} K₀²` edges. Colour an edge by the sum `x + z` (`mid`),
with `2^{17·16} = K₀ 2^16` colours. A colour class is an induced matching (`mid_induced`): for edges
`(x, z) ≠ (x', z')` with `x + z = x' + z'`, the parallelogram identity gives
`4‖x - z'‖² = 4D - ‖(x - z) - (x' - z')‖² < 4D`.

The `ν`-fold tensor power `G₀^{⊗ν}` has `N = 2^{256ν}` vertices per side, at least `2^{-36ν} N²`
edges (`card_pow`) and `2^{272ν} = N 2^{16ν}` induced matchings (`pow_induced`). It is a pullback of
`DISJ_{ν U₀}` with `U₀ = K₀ = 2^256` (`disjP`): a vertex `x` of `G₀` goes to the indicator of its
non-neighbours and `z` to the indicator of `{z}`. The cited lemma embeds `G₀` into a smaller
universe, `U₀ = ∑_{t=2}^{64} t^16 ≈ 2^{98.1}`, by residues modulo `t ≤ 64`; Theorem 6.14 holds with
any constant `U₀`, and only the constants `c_m` and `k₀` depend on `U₀`.

* `williamsDisjSpr_of_priceBound`: `WilliamsPriceBound → WilliamsDisjSpr`.
-/

open Finset

namespace EpRigidity

namespace MDisj

open Classical

/-! ## The graph `G₀` -/

/-- The grid `{0, …, 2^16 - 1}^16`, with `2^256` points. -/
abbrev Grid := Fin 16 → Fin (2 ^ 16)

/-- The squared distance `‖x - z‖²`. -/
def sqd (x z : Grid) : ℤ := ∑ i, (((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ)) ^ 2

theorem sqd_nonneg (x z : Grid) : 0 ≤ sqd x z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coord_le (x : Grid) (i : Fin 16) : ((x i : ℕ) : ℤ) ≤ 65535 := by
  have h := (x i).isLt
  norm_num at h
  omega

theorem sqd_lt (x z : Grid) : sqd x z < 2 ^ 36 := by
  have h : ∀ i, (((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ)) ^ 2 ≤ 65535 ^ 2 := by
    intro i
    have h1 := coord_le x i
    have h2 := coord_le z i
    have h3 : (0 : ℤ) ≤ (x i : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ (z i : ℕ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2), mul_nonneg h3 h4,
      mul_nonneg (sub_nonneg.mpr h1) h3, mul_nonneg (sub_nonneg.mpr h2) h4]
  calc sqd x z ≤ ∑ _i : Fin 16, (65535 : ℤ) ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ < 2 ^ 36 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num

theorem card_grid : Fintype.card Grid = 2 ^ 256 := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul]

/-- Some squared distance `D` occurs for at least `2^{-36} K₀² = 2^476` pairs. -/
theorem exists_dist :
    ∃ D : ℤ, 2 ^ 476 ≤ (univ.filter fun q : Grid × Grid => sqd q.1 q.2 = D).card := by
  have hmaps : ∀ q ∈ (univ : Finset (Grid × Grid)),
      (sqd q.1 q.2).toNat ∈ Finset.range (2 ^ 36) := by
    intro q _
    rw [Finset.mem_range]
    have h1 := sqd_lt q.1 q.2
    have h0 := sqd_nonneg q.1 q.2
    norm_num at h1 ⊢
    omega
  have hcard : (Finset.range (2 ^ 36)).card * 2 ^ 476 ≤ (univ : Finset (Grid × Grid)).card := by
    rw [Finset.card_range, Finset.card_univ, Fintype.card_prod, card_grid, ← pow_add, ← pow_add]
  obtain ⟨D, _, hD⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    (Finset.nonempty_range_iff.mpr (by positivity)) hcard
  refine ⟨D, hD.trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun q _ => ?_)))⟩
  have := sqd_nonneg q.1 q.2
  omega

/-- The colour of a pair: the sum `x + z`, with coordinates below `2^17`. -/
def mid (x z : Grid) : Fin 16 → Fin (2 ^ 17) := fun i =>
  ⟨(x i : ℕ) + (z i : ℕ), by
    have h1 := (x i).isLt
    have h2 := (z i).isLt
    norm_num at h1 h2 ⊢
    omega⟩

/-- **Induced matchings.** Two different edges of `G₀` with the same colour share no endpoint and
span no further edge. -/
theorem mid_induced {D : ℤ} {x z x' z' : Grid} (h1 : sqd x z = D) (h2 : sqd x' z' = D)
    (hc : mid x z = mid x' z') (hne : (x, z) ≠ (x', z')) :
    x ≠ x' ∧ z ≠ z' ∧ sqd x z' ≠ D := by
  have hsum : ∀ i, ((x i : ℕ) : ℤ) + (z i : ℕ) = (x' i : ℕ) + (z' i : ℕ) := by
    intro i
    have h := congrArg (fun f => ((f i : Fin (2 ^ 17)) : ℕ)) hc
    simp only [mid] at h
    exact_mod_cast h
  have hxx : x ≠ x' := by
    intro hx
    apply hne
    have hz : z = z' := funext fun i => Fin.ext (by
      have h := hsum i
      rw [hx] at h
      omega)
    rw [hx, hz]
  have hzz : z ≠ z' := by
    intro hz
    apply hne
    have hx : x = x' := funext fun i => Fin.ext (by
      have h := hsum i
      rw [hz] at h
      omega)
    rw [hx, hz]
  refine ⟨hxx, hzz, fun h3 => ?_⟩
  -- the parallelogram identity, coordinatewise
  have hpar : ∀ i, 4 * (((x i : ℕ) : ℤ) - (z' i : ℕ)) ^ 2 +
      (2 * (((x i : ℕ) : ℤ) - (x' i : ℕ))) ^ 2 =
        2 * (((x i : ℕ) : ℤ) - (z i : ℕ)) ^ 2 + 2 * (((x' i : ℕ) : ℤ) - (z' i : ℕ)) ^ 2 := by
    intro i
    have hb : ((z' i : ℕ) : ℤ) = (x i : ℕ) + (z i : ℕ) - (x' i : ℕ) := by linarith [hsum i]
    rw [hb]
    ring
  have hsumpar : 4 * sqd x z' + ∑ i, (2 * (((x i : ℕ) : ℤ) - (x' i : ℕ))) ^ 2 =
      2 * sqd x z + 2 * sqd x' z' := by
    unfold sqd
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hpar i
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ x' i := by
    by_contra hcon
    push Not at hcon
    exact hxx (funext hcon)
  have hi' : ((x i : ℕ) : ℤ) ≠ (x' i : ℕ) := fun h => hi (Fin.ext (by exact_mod_cast h))
  have h2i : (2 : ℤ) * (((x i : ℕ) : ℤ) - (x' i : ℕ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (sub_ne_zero.mpr hi')
  have hpos : 0 < ∑ i, (2 * (((x i : ℕ) : ℤ) - (x' i : ℕ))) ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h2i).symm)
      (Finset.single_le_sum (fun j _ => sq_nonneg (2 * (((x j : ℕ) : ℤ) - (x' j : ℕ))))
        (Finset.mem_univ i))
  rw [h3, h1, h2] at hsumpar
  linarith

/-! ## Tensor powers -/

theorem card_pow (D : ℤ) (ν : ℕ) :
    (univ.filter fun q : (Fin ν → Grid) × (Fin ν → Grid) =>
        ∀ j, sqd (q.1 j) (q.2 j) = D).card =
      (univ.filter fun q : Grid × Grid => sqd q.1 q.2 = D).card ^ ν := by
  rw [← Fintype.card_piFinset_const]
  refine Finset.card_nbij' (fun q j => (q.1 j, q.2 j))
    (fun f => (fun j => (f j).1, fun j => (f j).2)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset] at hq ⊢
    exact hq
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset] at hf ⊢
    exact hf
  · intro q _
    rfl
  · intro f _
    rfl

theorem pow_induced (D : ℤ) {ν : ℕ} {x z x' z' : Fin ν → Grid} (h1 : ∀ j, sqd (x j) (z j) = D)
    (h2 : ∀ j, sqd (x' j) (z' j) = D) (hc : ∀ j, mid (x j) (z j) = mid (x' j) (z' j))
    (hne : (x, z) ≠ (x', z')) :
    x ≠ x' ∧ z ≠ z' ∧ ¬ ∀ j, sqd (x j) (z' j) = D := by
  obtain ⟨j, hj⟩ : ∃ j, (x j, z j) ≠ (x' j, z' j) := by
    by_contra hcon
    push Not at hcon
    apply hne
    have hx : x = x' := funext fun j => (Prod.mk.inj (hcon j)).1
    have hz : z = z' := funext fun j => (Prod.mk.inj (hcon j)).2
    rw [hx, hz]
  obtain ⟨hxj, hzj, hxz⟩ := mid_induced (h1 j) (h2 j) (hc j) hj
  exact ⟨fun h => hxj (congrFun h j), fun h => hzj (congrFun h j), fun h => hxz (h j)⟩

/-! ## The pullback of disjointness -/

/-- An indexing of the grid. -/
noncomputable def eV : Grid ≃ Fin (2 ^ 256) := Fintype.equivFinOfCardEq card_grid

/-- A vertex `x` of `G₀` as the indicator of its non-neighbours. -/
noncomputable def phi0 (D : ℤ) (x : Grid) : BVec (2 ^ 256) :=
  fun w => if sqd x (eV.symm w) = D then 0 else 1

/-- A vertex `z` of `G₀` as the indicator of `{z}`. -/
noncomputable def psi0 (z : Grid) : BVec (2 ^ 256) := fun w => if eV.symm w = z then 1 else 0

theorem disj0 (D : ℤ) (x z : Grid) : DISJ (phi0 D x) (psi0 z) ↔ sqd x z = D := by
  constructor
  · intro h
    by_contra hne
    apply h (eV z)
    refine ⟨?_, ?_⟩
    · show (if sqd x (eV.symm (eV z)) = D then (0 : Fin 2) else 1) = 1
      rw [Equiv.symm_apply_apply]
      exact ite_eq_right hne
    · show (if eV.symm (eV z) = z then (1 : Fin 2) else 0) = 1
      rw [Equiv.symm_apply_apply]
      exact ite_eq_left rfl
  · intro h w hw
    by_cases hw' : eV.symm w = z
    · have h0 : phi0 D x w = 0 := by
        show (if sqd x (eV.symm w) = D then (0 : Fin 2) else 1) = 0
        rw [hw']
        exact ite_eq_left h
      rw [h0] at hw
      exact absurd hw.1 (by decide)
    · have h0 : psi0 z w = 0 := ite_eq_right hw'
      rw [h0] at hw
      exact absurd hw.2 (by decide)

/-- A vertex of `G₀^{⊗ν}` as `ν` blocks of `2^256` bits. -/
noncomputable def phiP (D : ℤ) {ν : ℕ} (x : Fin ν → Grid) : BVec (ν * 2 ^ 256) :=
  fun i => phi0 D (x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

/-- The column vertices of `G₀^{⊗ν}`. -/
noncomputable def psiP {ν : ℕ} (z : Fin ν → Grid) : BVec (ν * 2 ^ 256) :=
  fun i => psi0 (z (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

theorem disjP (D : ℤ) {ν : ℕ} (x z : Fin ν → Grid) :
    DISJ (phiP D x) (psiP z) ↔ ∀ j, sqd (x j) (z j) = D := by
  constructor
  · intro h j
    rw [← disj0]
    intro w hw
    apply h (finProdFinEquiv (j, w))
    simp only [phiP, psiP, Equiv.symm_apply_apply]
    exact hw
  · intro h i hi
    exact (disj0 D _ _).mpr (h (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 hi

theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → β → Prop) :
    (univ.filter fun q : α × α => P (e q.1) (e q.2)).card =
      (univ.filter fun q : β × β => P q.1 q.2).card := by
  refine Finset.card_nbij' (fun q => (e q.1, e q.2)) (fun q => (e.symm q.1, e.symm q.2))
    ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, hq.2⟩
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact hq.2
  · intro q _
    simp only [Equiv.symm_apply_apply]
  · intro q _
    simp only [Equiv.apply_symm_apply]

/-- An indexing of the vertices of `G₀^{⊗ν}` by `Fin (2^{256ν})`. -/
noncomputable def eN (ν : ℕ) : Fin (2 ^ (256 * ν)) ≃ (Fin ν → Grid) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, card_grid, Fintype.card_fin, ← pow_mul])).symm

/-- An indexing of the colours of `G₀^{⊗ν}` by `Fin (2^{272ν})`. -/
noncomputable def eC (ν : ℕ) : (Fin ν → Fin 16 → Fin (2 ^ 17)) ≃ Fin (2 ^ (272 * ν)) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, show 17 * (16 * ν) = 272 * ν by ring])

/-! ## `WilliamsDisjSpr` from the price bound -/

/-- **The combinatorial half of the cited input.** `WilliamsPriceBound` implies `WilliamsDisjSpr`,
with `U₀ = 2^256`, the maps `φ, ψ` of `disjP` and `C = 2^{272ν}` colours. -/
theorem williamsDisjSpr_of_priceBound (hP : WilliamsPriceBound) : WilliamsDisjSpr := by
  obtain ⟨D, hD⟩ := exists_dist
  refine ⟨2 ^ 256, Nat.one_le_two_pow, fun ν _ => ⟨fun u => phiP D (eN ν u),
    fun u => psiP (eN ν u), 2 ^ (272 * ν), ?_, ?_, ?_, ?_⟩⟩
  · -- at least `2^{-36ν} N²` edges
    beta_reduce
    have hcardE : (univ.filter fun q : Fin (2 ^ (256 * ν)) × Fin (2 ^ (256 * ν)) =>
        DISJ (phiP D (eN ν q.1)) (psiP (eN ν q.2))).card =
          (univ.filter fun q : Grid × Grid => sqd q.1 q.2 = D).card ^ ν := by
      rw [card_filter_equiv (eN ν) (fun x z => DISJ (phiP D x) (psiP z)),
        Finset.filter_congr (fun q _ => disjP D q.1 q.2), card_pow]
    rw [hcardE]
    have h1 : ((2 : ℕ) ^ 476) ^ ν ≤ (univ.filter fun q : Grid × Grid => sqd q.1 q.2 = D).card ^ ν :=
      Nat.pow_le_pow_left hD ν
    have h2 : ((2 : ℝ) ^ 476) ^ ν ≤
        ((univ.filter fun q : Grid × Grid => sqd q.1 q.2 = D).card : ℝ) ^ ν := by
      exact_mod_cast h1
    have h3 : ((2 : ℝ) ^ (256 * ν)) ^ 2 = 2 ^ (36 * ν) * ((2 : ℝ) ^ 476) ^ ν := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      ring_nf
    push_cast
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · -- `2^{272ν}` induced matchings
    refine ⟨fun u v => eC ν (fun j => mid (eN ν u j) (eN ν v j)),
      fun u v u' v' h1 h2 hc hne => ?_⟩
    have h1' := (disjP D _ _).mp h1
    have h2' := (disjP D _ _).mp h2
    have hc' : ∀ j, mid (eN ν u j) (eN ν v j) = mid (eN ν u' j) (eN ν v' j) :=
      fun j => congrFun ((eC ν).injective hc) j
    have hne' : (eN ν u, eN ν v) ≠ (eN ν u', eN ν v') := fun h => hne (by
      obtain ⟨hu, hv⟩ := Prod.mk.inj h
      rw [(eN ν).injective hu, (eN ν).injective hv])
    obtain ⟨hx, hz, hxz⟩ := pow_induced D h1' h2' hc' hne'
    exact ⟨fun h => hx (by rw [h]), fun h => hz (by rw [h]), fun h => hxz ((disjP D _ _).mp h)⟩
  · -- `C = N 2^{16ν}`
    push_cast
    rw [← pow_add]
    exact le_of_eq (by ring_nf)
  · -- the price bound at `n = 256ν`
    intro p _ M C' r _ hne hcol hspr
    exact hP ν p M C' r hne hcol hspr

end MDisj

end EpRigidity
