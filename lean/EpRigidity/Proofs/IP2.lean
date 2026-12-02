import EpRigidity.Proofs.ModPoly

/-!
# I.13: inner product mod 2 against depth-2 threshold circuits, items (1)–(4)

`H_k = J - 2 M_{IP2}`; every SUM∘G / MOD_p∘G / polynomial-of-THR representation of `IP2` gives a
depth-2 decomposition of `H_k` (via I.11, I.12 and multilinearization), and I.5 for `H_k` bounds
its cost from below by `N^{E₂} = N · 2^{γk}`.
-/

open Matrix

namespace EpRigidity

/-! ## `H_k = J - 2 M_{IP2}` and `N^{E₂} = N · 2^{γ k}` -/

section Hadamard
variable {R : Type*} [CommRing R]

theorem matH1_apply_pow (a b : Fin 2) : matH1 R a b = (-1) ^ ((a : ℕ) * (b : ℕ)) := by
  fin_cases a <;> fin_cases b <;> simp [matH1]

theorem hadamardMat_apply_ip (m : ℕ) (x y : BVec m) : hadamardMat R m x y = (-1) ^ ip x y := by
  simp only [hadamardMat, kronPow, kronProd, Matrix.of_apply, matH1_apply_pow, ip]
  rw [Finset.prod_pow_eq_pow_sum]

theorem hadamard_eq_ones_sub (m : ℕ) :
    hadamardMat R m = onesMat R (BVec m) (BVec m) - (2 : R) • commMat R (@IP2b m) := by
  ext x y
  rw [hadamardMat_apply_ip]
  simp only [onesMat, commMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rcases Nat.even_or_odd (ip x y) with h | h
  · rw [h.neg_one_pow, if_neg (by unfold IP2b; rw [Nat.even_iff] at h; omega)]
    ring
  · rw [h.neg_one_pow, if_pos (by unfold IP2b; exact Nat.odd_iff.mp h)]
    ring

end Hadamard

theorem Ed_two : Ed 2 = 1 + gam2 := by
  have h : (((2 : ℕ) : ℝ) - 1) ^ 2 + 1 = 2 := by norm_num
  unfold Ed gam2
  rw [h]
  push_cast
  ring

theorem rpow_Ed2 (k : ℕ) : ((2 : ℝ) ^ k) ^ (Ed 2) = 2 ^ k * (2 : ℝ) ^ (gam2 * k) := by
  rw [Ed_two, Real.rpow_add (by positivity), Real.rpow_one, ← Real.rpow_natCast 2 k,
    ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) gam2]

theorem two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')

theorem ones_cost_BVec {R : Type*} [CommRing R] (k : ℕ) :
    (Depth2.ones : Depth2 R (BVec k) (BVec k)).cost ≤ 2 ^ k := by
  refine (Depth2.ones_cost).trans (le_of_eq ?_)
  rw [card_BVec]
  push_cast
  exact Real.sqrt_mul_self (by positivity)

/-- I.5 for `H_k`, divided by `N = 2^k`. -/
theorem hadamard_lower (hP : PlanarPricesHyp) (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ)
    (C : ℝ) (D : Depth2 K (BVec k) (BVec k)) (hD : D.matrix = hadamardMat K k)
    (hC : D.cost ≤ 2 ^ k * C) : (2 : ℝ) ^ (gam2 * k) ≤ C := by
  have h1 := I_5_hadamard_holds hP K h2 k D hD
  rw [rpow_Ed2] at h1
  exact le_of_mul_le_mul_left (h1.trans hC) (by positivity)

theorem commMat_congr (R : Type*) [CommRing R] {m : ℕ} {f g : BVec m → BVec m → Prop}
    (h : ∀ x y, f x y ↔ g x y) : commMat R f = commMat R g := by
  have : f = g := funext fun x => funext fun y => propext (h x y)
  subst this
  rfl

/-! ## ANDs of gates (I.11 (iv)) indexed by a finset -/

theorem and_thr_depth2 (R : Type) [CommRing R] {k s : ℕ} (L : Fin s → AffForm k)
    (T : Finset (Fin s)) :
    ∃ D' : Depth2 R (BVec k) (BVec k),
      D'.matrix = commMat R (fun x y => ∀ j ∈ T, (L j).THR x y) ∧
      D'.cost ≤ 2 ^ k * ((k : ℝ) + 2) ^ T.card := by
  obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.2.2.2.1 R k T.card (fun i => L (T.equivFin.symm i))
  refine ⟨D, ?_, hc⟩
  rw [hm]
  apply commMat_congr
  intro x y
  constructor
  · intro h j hj
    have := h (T.equivFin ⟨j, hj⟩)
    simpa using this
  · intro h i
    exact h _ (T.equivFin.symm i).2

theorem and_ethr_depth2 (R : Type) [CommRing R] {k s : ℕ} (L : Fin s → AffForm k)
    (T : Finset (Fin s)) :
    ∃ D' : Depth2 R (BVec k) (BVec k),
      D'.matrix = commMat R (fun x y => ∀ j ∈ T, (L j).ETHR x y) ∧ D'.cost ≤ 2 ^ k := by
  obtain ⟨D, -, hm, hc, -⟩ := I_11_holds.2.2.2.2 R k T.card (fun i => L (T.equivFin.symm i))
  refine ⟨D, ?_, hc⟩
  rw [hm]
  apply commMat_congr
  intro x y
  constructor
  · intro h j hj
    have := h (T.equivFin ⟨j, hj⟩)
    simpa using this
  · intro h i
    exact h _ (T.equivFin.symm i).2

theorem and_thr_depth2_le (R : Type) [CommRing R] {k s D : ℕ} (L : Fin s → AffForm k)
    (T : Finset (Fin s)) (hT : T.card ≤ D) :
    ∃ D' : Depth2 R (BVec k) (BVec k),
      D'.matrix = commMat R (fun x y => ∀ j ∈ T, (L j).THR x y) ∧
      D'.cost ≤ 2 ^ k * ((k : ℝ) + 2) ^ D := by
  obtain ⟨D', hm, hc⟩ := and_thr_depth2 R L T
  refine ⟨D', hm, hc.trans ?_⟩
  have : ((k : ℝ) + 2) ^ T.card ≤ ((k : ℝ) + 2) ^ D :=
    pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hT
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-! ## Multilinear polynomials in gates → depth-2 decompositions -/

theorem poly_depth2 {F : Type*} [CommRing F] {k s : ℕ} (G : Fin s → BVec k → BVec k → Prop)
    (B : ℝ) (D : ℕ)
    (hB : ∀ T : Finset (Fin s), T.card ≤ D → ∃ D' : Depth2 F (BVec k) (BVec k),
        D'.matrix = commMat F (fun x y => ∀ j ∈ T, G j x y) ∧ D'.cost ≤ B)
    (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ D) (hml : ∀ μ ∈ P.support, ∀ j, μ j ≤ 1) :
    ∃ D' : Depth2 F (BVec k) (BVec k),
      D'.matrix = Matrix.of (fun x y => MvPolynomial.eval
        (fun j => by classical exact if G j x y then (1 : F) else 0) P) ∧
      D'.cost ≤ P.support.card * B := by
  classical
  have hμ : ∀ μ ∈ P.support, ∃ D' : Depth2 F (BVec k) (BVec k),
      D'.matrix = P.coeff μ • commMat F (fun x y => ∀ j ∈ μ.support, G j x y) ∧ D'.cost ≤ B := by
    intro μ hμ
    have hcard : μ.support.card ≤ D := by
      calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
        _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        _ = μ.sum (fun _ e => e) := rfl
        _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
        _ ≤ D := hP
    obtain ⟨D', hm, hc⟩ := hB μ.support hcard
    exact ⟨D'.smul (P.coeff μ), by rw [Depth2.smul_matrix, hm], (Depth2.smul_cost _ _).trans hc⟩
  haveI : Nonempty (Depth2 F (BVec k) (BVec k)) := ⟨Depth2.zero⟩
  choose! Dμ hDm hDc using hμ
  obtain ⟨D', hm, hc⟩ := Depth2.exists_sum P.support Dμ
  refine ⟨D', ?_, ?_⟩
  · rw [hm]
    ext x y
    rw [Matrix.sum_apply, Matrix.of_apply, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun μ hμ' => ?_
    rw [hDm μ hμ', Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp only [commMat, Matrix.of_apply]
    have hμ1 : ∀ j ∈ μ.support, μ j = 1 := fun j hj =>
      le_antisymm (hml μ hμ' j) (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
    by_cases h : ∀ j ∈ μ.support, G j x y
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one fun j hj => ?_
      try dsimp only
      rw [hμ1 j hj, pow_one, if_pos (h j hj)]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨j, hj, hGj⟩ := h
      symm
      refine Finset.prod_eq_zero hj ?_
      try dsimp only
      rw [hμ1 j hj, pow_one, if_neg hGj]
  · calc D'.cost ≤ ∑ μ ∈ P.support, (Dμ μ).cost := hc
      _ ≤ ∑ _μ ∈ P.support, B := Finset.sum_le_sum fun μ hμ => hDc μ hμ
      _ = P.support.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A multilinear polynomial representation of `IP2` in gates `G_j` (each AND of `≤ D` of them of
cost `≤ N·Bm`) gives `2^{γk} ≤ 1 + (s+1)^D · Bm`. -/
theorem poly_hadamard_bound (hP : PlanarPricesHyp) (K : Type) [Field K] (h2 : (2 : K) ≠ 0)
    {k s D : ℕ} (G : Fin s → BVec k → BVec k → Prop) (Bm : ℝ) (hBm : 0 ≤ Bm)
    (hB : ∀ T : Finset (Fin s), T.card ≤ D → ∃ D' : Depth2 K (BVec k) (BVec k),
        D'.matrix = commMat K (fun x y => ∀ j ∈ T, G j x y) ∧ D'.cost ≤ 2 ^ k * Bm)
    (P : MvPolynomial (Fin s) K) (hPd : P.totalDegree ≤ D) (hml : ∀ μ ∈ P.support, ∀ j, μ j ≤ 1)
    (hcard : P.support.card ≤ (s + 1) ^ D)
    (hIP : ∀ x y, commMat K (@IP2b k) x y =
      MvPolynomial.eval (fun j => by classical exact if G j x y then (1 : K) else 0) P) :
    (2 : ℝ) ^ (gam2 * k) ≤ 1 + ((s : ℝ) + 1) ^ D * Bm := by
  obtain ⟨DM, hDm, hDc⟩ := poly_depth2 G (2 ^ k * Bm) D hB P hPd hml
  refine hadamard_lower hP K h2 k _ ((Depth2.ones : Depth2 K (BVec k) (BVec k)).add
    (DM.smul (-2))) ?_ ?_
  · rw [Depth2.add_matrix, Depth2.smul_matrix, Depth2.ones_matrix, hadamard_eq_ones_sub,
      neg_smul, ← sub_eq_add_neg]
    congr 2
    rw [hDm]
    ext x y
    rw [Matrix.of_apply, hIP]
  · have hc1 := ones_cost_BVec (R := K) k
    have hc2 := Depth2.smul_cost (-2 : K) DM
    have hc3 := Depth2.add_cost (Depth2.ones : Depth2 K (BVec k) (BVec k)) (DM.smul (-2))
    have hcard' : (P.support.card : ℝ) ≤ ((s : ℝ) + 1) ^ D := by exact_mod_cast hcard
    have h4 : (P.support.card : ℝ) * (2 ^ k * Bm) ≤ ((s : ℝ) + 1) ^ D * (2 ^ k * Bm) :=
      mul_le_mul_of_nonneg_right hcard' (mul_nonneg (by positivity) hBm)
    calc _ ≤ 2 ^ k + (P.support.card : ℝ) * (2 ^ k * Bm) := by linarith
      _ ≤ 2 ^ k + ((s : ℝ) + 1) ^ D * (2 ^ k * Bm) := by linarith
      _ = 2 ^ k * (1 + ((s : ℝ) + 1) ^ D * Bm) := by ring

/-- SUM∘G representations of `IP2` with gates of cost `≤ N·B` give `2^{γk} ≤ 1 + s·B`. -/
theorem sum_hadamard_bound (hP : PlanarPricesHyp) {k s : ℕ} (ks : Set GateKind) (B : ℝ)
    (hB : ∀ g ∈ ks, ∀ L : AffForm k, ∃ D : Depth2 ℝ (BVec k) (BVec k),
        D.matrix = Matrix.of (fun x y => g.eval L x y) ∧ D.cost ≤ 2 ^ k * B)
    (h : SumComputes ks s (boolToReal (@IP2b k))) : (2 : ℝ) ^ (gam2 * k) ≤ 1 + s * B := by
  obtain ⟨c₀, c, g, L, hg, hf⟩ := h
  have hDj : ∀ j, ∃ D : Depth2 ℝ (BVec k) (BVec k),
      D.matrix = (-2 * c j) • Matrix.of (fun x y => (g j).eval (L j) x y) ∧
        D.cost ≤ 2 ^ k * B := by
    intro j
    obtain ⟨D, hm, hc⟩ := hB (g j) (hg j) (L j)
    exact ⟨D.smul (-2 * c j), by rw [Depth2.smul_matrix, hm], (Depth2.smul_cost _ _).trans hc⟩
  choose Dj hDm hDc using hDj
  obtain ⟨DS, hSm, hSc⟩ := Depth2.exists_sum Finset.univ Dj
  refine hadamard_lower hP ℝ two_ne_zero k _
    (((Depth2.ones : Depth2 ℝ (BVec k) (BVec k)).smul (1 - 2 * c₀)).add DS) ?_ ?_
  · rw [Depth2.add_matrix, Depth2.smul_matrix, Depth2.ones_matrix, hSm, hadamard_eq_ones_sub]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, hDm,
      onesMat, Matrix.of_apply, smul_eq_mul]
    have hx := hf x y
    simp only [boolToReal] at hx
    simp only [commMat, Matrix.of_apply]
    rw [hx, mul_add, Finset.mul_sum]
    have : ∀ j, (-2 * c j) * (g j).eval (L j) x y = -(2 * (c j * (g j).eval (L j) x y)) :=
      fun j => by ring
    simp only [this, Finset.sum_neg_distrib]
    ring
  · have hc1 := ones_cost_BVec (R := ℝ) k
    have hc2 := Depth2.smul_cost (1 - 2 * c₀) (Depth2.ones : Depth2 ℝ (BVec k) (BVec k))
    have hc3 := Depth2.add_cost ((Depth2.ones : Depth2 ℝ (BVec k) (BVec k)).smul (1 - 2 * c₀)) DS
    have hc4 : ∑ j ∈ Finset.univ, (Dj j).cost ≤ ∑ _j : Fin s, 2 ^ k * B :=
      Finset.sum_le_sum fun j _ => hDc j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc4
    calc _ ≤ 2 ^ k + s * (2 ^ k * B) := by linarith
      _ = 2 ^ k * (1 + s * B) := by ring

/-- MOD_p∘G representations of `IP2` (`p` odd) give `2^{γk} ≤ 1 + (s+1)^{p-1} · Bm`. -/
theorem mod_hadamard_bound (hP : PlanarPricesHyp) {k s p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (bk : BKind) (Bm : ℝ) (hBm : 0 ≤ Bm)
    (hB : ∀ (L : Fin s → AffForm k) (T : Finset (Fin s)), T.card ≤ p - 1 →
      ∃ D' : Depth2 (ZMod p) (BVec k) (BVec k),
        D'.matrix = commMat (ZMod p) (fun x y => ∀ j ∈ T, bk.gate (L j) x y) ∧
        D'.cost ≤ 2 ^ k * Bm)
    (h : ModComputes p bk s (@IP2b k)) :
    (2 : ℝ) ^ (gam2 * k) ≤ 1 + ((s : ℝ) + 1) ^ (p - 1) * Bm := by
  haveI := Fact.mk hp
  obtain ⟨a, A, L, hf⟩ := h
  obtain ⟨P, hdeg, hml, hcard, hev⟩ := I_12_holds p s a A
  refine poly_hadamard_bound hP (ZMod p) (two_ne_zero_zmod hp hp2) (fun j => bk.gate (L j)) Bm
    hBm (fun T hT => hB L T hT) P hdeg hml hcard ?_
  intro x y
  classical
  have key : ∀ j, (if bk.gate (L j) x y then (1 : ZMod p) else 0) =
      (((if bk.gate (L j) x y then (1 : Fin 2) else 0 : Fin 2) : ℕ) : ZMod p) := fun j => by
    split_ifs <;> simp
  have hfx := hf x y
  simp only [key] at hfx ⊢
  rw [← hev (fun j => if bk.gate (L j) x y then 1 else 0)]
  simp only [commMat, Matrix.of_apply]
  by_cases hI : IP2b x y
  · rw [if_pos hI, if_pos (hfx.mp hI)]
  · rw [if_neg hI, if_neg (fun h => hI (hfx.mpr h))]

/-- **I.13 (1)–(4) hold** (from `PlanarPricesHyp`, through I.5 for `H_k`). -/
theorem I_13_holds : I_13 := by
  intro hPP k _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) SUM∘{THR, ReLU}
    intro s hs
    have hB : ∀ g ∈ ({GateKind.thr, GateKind.relu} : Set GateKind), ∀ L : AffForm k,
        ∃ D : Depth2 ℝ (BVec k) (BVec k), D.matrix = Matrix.of (fun x y => g.eval L x y) ∧
          D.cost ≤ 2 ^ k * (2 * ((k : ℝ) + 2)) := by
      intro g hg L
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      have hpos : (0 : ℝ) ≤ 2 ^ k * ((k : ℝ) + 2) := by positivity
      rcases hg with rfl | rfl
      · obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.1 ℝ k L
        exact ⟨D, hm, by linarith⟩
      · obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.2.2.1 k L
        exact ⟨D, hm, by linarith⟩
    have := sum_hadamard_bound hPP _ _ hB hs
    rw [div_le_iff₀ (by positivity)]
    linarith
  · -- (2) SUM∘ETHR
    intro s hs
    have hB : ∀ g ∈ ({GateKind.ethr} : Set GateKind), ∀ L : AffForm k,
        ∃ D : Depth2 ℝ (BVec k) (BVec k), D.matrix = Matrix.of (fun x y => g.eval L x y) ∧
          D.cost ≤ 2 ^ k * 1 := by
      intro g hg L
      rw [Set.mem_singleton_iff] at hg
      subst hg
      obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.2.1 ℝ k L
      exact ⟨D, hm, by linarith⟩
    have := sum_hadamard_bound hPP _ _ hB hs
    linarith
  · -- (3) MOD_p∘THR
    intro p hp hp2 s hs
    have := mod_hadamard_bound hPP hp hp2 BKind.thr (((k : ℝ) + 2) ^ (p - 1)) (by positivity)
      (fun L T hT => and_thr_depth2_le (ZMod p) L T hT) hs
    linarith
  · -- (4) MOD_p∘ETHR
    intro p hp hp2 s hs
    have := mod_hadamard_bound hPP hp hp2 BKind.ethr 1 zero_le_one
      (fun L T _ => by
        obtain ⟨D', hm, hc⟩ := and_ethr_depth2 (ZMod p) L T
        exact ⟨D', hm, by linarith⟩) hs
    linarith
  · -- polynomials of THR gates over a field of characteristic ≠ 2
    intro F _ hF2 D s hpoly
    obtain ⟨P, L, hdeg, hP⟩ := hpoly
    obtain ⟨P', hdeg', hml', hcard', hev'⟩ := multilinearize P hdeg
    have := poly_hadamard_bound hPP F hF2 (fun j => (L j).THR) (((k : ℝ) + 2) ^ D)
      (by positivity) (fun T hT => and_thr_depth2_le F L T hT) P' hdeg' hml' hcard' ?_
    · linarith
    intro x y
    classical
    have key : ∀ j, (if (L j).THR x y then (1 : F) else 0) =
        (((if (L j).THR x y then (1 : Fin 2) else 0 : Fin 2) : ℕ) : F) := fun j => by
      split_ifs <;> simp
    have h1 := hP x y
    simp only [key] at h1 ⊢
    rw [hev' (fun j => if (L j).THR x y then 1 else 0)]
    simp only [commMat, Matrix.of_apply]
    exact h1

end EpRigidity
