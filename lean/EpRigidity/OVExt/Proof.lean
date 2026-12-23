import EpRigidity.OVExt.Statements
import EpRigidity.Proofs.Final
import EpRigidity.MAcc.ProdCover
import EpRigidity.Proofs.Sep

/-!
# Proofs: Theorems 6.8 and 6.12, Remark 6.9 and Corollary 6.13 of arXiv:2612.00720v7

Lemma 6.6 of the paper (`ml_affine`, `transfer_disj`, `transfer_hadamard`): a degree-`D` polynomial
`P` of `s` gates computing `f` gives, for all `λ, λ'`, the multilinear form of `λ + λ'P`, which has
at most `(s+1)^D` monomials and represents `λJ + λ'M_f`. Each monomial is an AND of at most `D`
gates, whose cost and size the record bounds (`and_thr_depth2_le`, `and_thr_size`, ...). Applied
to `R_k = J - M_{BIP}` and `H_k = J - 2M_{IP⊕}`, this puts `J` into the constant term of the
polynomial. The record adds `J` separately, which costs the `-1` in Theorem 6.8(b),(c) and the
constant `32(2k+5)^6` in Theorem 6.12(d); in Theorem 6.12(b) the record applies `OV.disj_bound` with
`b = 2`, while `thm612_b_holds` uses `b = 1` with `τ = κ(s+1)`, as the paper does (Lemmas 6.7 and
6.11). The lower bounds then come from the record's
`OV.disj_bound` with `b = 1` (Lemma 6.11 of the paper) and `hadamard_lower` (Proposition 6.1(a)).
For `MOD_{p^r}` the top gate is the polynomial `1 - P` over `𝔽_p` of degree at most `p^r - 1`,
where `P` is the polynomial of Lemma 3.8 for an arbitrary set of residues (`MAcc.pp_poly_gen`).
-/

open Finset

namespace EpRigidity

namespace OVExt

open Classical OV

/-- A polynomial of gates representing `f` can be taken multilinear, with the same degree bound and
at most `(s+1)^D` monomials. -/
theorem ml_of_poly {F : Type} [Field F] {k s D : ℕ} {f : BVec k → BVec k → Prop}
    (G : Fin s → BVec k → BVec k → Prop)
    (P : MvPolynomial (Fin s) F) (hdeg : P.totalDegree ≤ D)
    (hP : ∀ x y, (if f x y then (1 : F) else 0) =
      MvPolynomial.eval (fun j => if G j x y then (1 : F) else 0) P) :
    ∃ P' : MvPolynomial (Fin s) F, P'.totalDegree ≤ D ∧ (∀ μ ∈ P'.support, ∀ j, μ j ≤ 1) ∧
      P'.support.card ≤ (s + 1) ^ D ∧
      ∀ x y, commMat F f x y =
        MvPolynomial.eval (fun j => if G j x y then (1 : F) else 0) P' := by
  obtain ⟨P', hdeg', hml', hcard', hev'⟩ := multilinearize P hdeg
  refine ⟨P', hdeg', hml', hcard', fun x y => ?_⟩
  let z : Fin s → Fin 2 := fun j => if G j x y then 1 else 0
  have hz : (fun j => if G j x y then (1 : F) else 0) = fun j => ((z j : ℕ) : F) := by
    funext j
    simp only [z]
    split_ifs <;> simp
  rw [hz, hev' z, ← hz, ← hP x y]
  simp only [commMat, Matrix.of_apply]

/-- **Lemma 6.6, first step**: a polynomial of gates of degree at most `D` computing `f` gives, for
all `λ, λ'`, a multilinear polynomial of degree at most `D` with at most `(s+1)^D` monomials that
represents `λJ + λ'M_f`. -/
theorem ml_affine {F : Type} [Field F] {k s D : ℕ} {f : BVec k → BVec k → Prop}
    (G : Fin s → BVec k → BVec k → Prop) (P : MvPolynomial (Fin s) F) (hdeg : P.totalDegree ≤ D)
    (hP : ∀ x y, (if f x y then (1 : F) else 0) =
      MvPolynomial.eval (fun j => if G j x y then (1 : F) else 0) P) (l l' : F) :
    ∃ Q : MvPolynomial (Fin s) F, Q.totalDegree ≤ D ∧ (∀ μ ∈ Q.support, ∀ j, μ j ≤ 1) ∧
      Q.support.card ≤ (s + 1) ^ D ∧
      ∀ x y, (l • onesMat F (BVec k) (BVec k) + l' • commMat F f) x y =
        MvPolynomial.eval (fun j => if G j x y then (1 : F) else 0) Q := by
  have hdeg' : (MvPolynomial.C l + MvPolynomial.C l' * P).totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hdeg
  obtain ⟨Q, hQd, hQml, hQcard, hQev⟩ := multilinearize _ hdeg'
  refine ⟨Q, hQd, hQml, hQcard, fun x y => ?_⟩
  let z : Fin s → Fin 2 := fun j => if G j x y then 1 else 0
  have hz : (fun j => if G j x y then (1 : F) else 0) = fun j => ((z j : ℕ) : F) := by
    funext j
    simp only [z]
    split_ifs <;> simp
  rw [hz, hQev z, ← hz, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, ← hP x y]
  simp only [Matrix.add_apply, Matrix.smul_apply, onesMat, commMat, Matrix.of_apply, smul_eq_mul,
    mul_one]

/-- **Lemma 6.6 for `R_k = J - M_{BIP}`, sizes**: a polynomial of degree at most `D` in `s` gates
computing `BIP_k`, whose ANDs of at most `D` gates have decompositions of size at most `2^k Bs`,
gives a decomposition of `R_k` of size at most `(s+1)^D 2^k Bs`. -/
theorem transfer_disj {F : Type} [Field F] {k s D : ℕ} (G : Fin s → BVec k → BVec k → Prop)
    (Bs : ℝ) (hBs : 0 ≤ Bs)
    (hB : ∀ T : Finset (Fin s), T.card ≤ D → ∃ D' : Depth2 F (BVec k) (BVec k),
        D'.matrix = commMat F (fun x y => ∀ j ∈ T, G j x y) ∧ (D'.size : ℝ) ≤ 2 ^ k * Bs)
    (P : MvPolynomial (Fin s) F) (hdeg : P.totalDegree ≤ D)
    (hP : ∀ x y, (if IPb x y then (1 : F) else 0) =
      MvPolynomial.eval (fun j => if G j x y then (1 : F) else 0) P) :
    ∃ Dc : Depth2 F (BVec k) (BVec k), Dc.matrix = disjMat F k ∧
      (Dc.size : ℝ) ≤ ((s : ℝ) + 1) ^ D * (2 ^ k * Bs) := by
  obtain ⟨Q, hQd, hQml, hQcard, hQ⟩ := ml_affine G P hdeg hP 1 (-1)
  obtain ⟨DM, hDm, hDs⟩ := poly_depth2_size G (2 ^ k * Bs) D hB Q hQd hQml
  refine ⟨DM, ?_, ?_⟩
  · rw [hDm, disjMat_eq_ones_sub]
    ext x y
    rw [Matrix.of_apply]
    refine (hQ x y).symm.trans ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · have hcard : (Q.support.card : ℝ) ≤ ((s : ℝ) + 1) ^ D := by exact_mod_cast hQcard
    calc (DM.size : ℝ) ≤ Q.support.card * (2 ^ k * Bs) := hDs
      _ ≤ ((s : ℝ) + 1) ^ D * (2 ^ k * Bs) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hBs)

/-- **Lemma 6.6 for `H_k = J - 2M_{IP⊕}`, costs**: a polynomial of degree at most `D` in `s` gates
computing `IP⊕_k`, whose ANDs of at most `D` gates have decompositions of cost at most `2^k Bc`,
gives a decomposition of `H_k` of cost at most `2^k (s+1)^D Bc`. -/
theorem transfer_hadamard {F : Type} [Field F] {k s D : ℕ} (G : Fin s → BVec k → BVec k → Prop)
    (Bc : ℝ) (hBc : 0 ≤ Bc)
    (hB : ∀ T : Finset (Fin s), T.card ≤ D → ∃ D' : Depth2 F (BVec k) (BVec k),
        D'.matrix = commMat F (fun x y => ∀ j ∈ T, G j x y) ∧ D'.cost ≤ 2 ^ k * Bc)
    (P : MvPolynomial (Fin s) F) (hdeg : P.totalDegree ≤ D)
    (hP : ∀ x y, (if IP2b x y then (1 : F) else 0) =
      MvPolynomial.eval (fun j => if G j x y then (1 : F) else 0) P) :
    ∃ Dc : Depth2 F (BVec k) (BVec k), Dc.matrix = hadamardMat F k ∧
      Dc.cost ≤ 2 ^ k * (((s : ℝ) + 1) ^ D * Bc) := by
  obtain ⟨Q, hQd, hQml, hQcard, hQ⟩ := ml_affine G P hdeg hP 1 (-2)
  obtain ⟨DM, hDm, hDc⟩ := poly_depth2 G (2 ^ k * Bc) D hB Q hQd hQml
  refine ⟨DM, ?_, ?_⟩
  · rw [hDm, hadamard_eq_ones_sub]
    ext x y
    rw [Matrix.of_apply]
    refine (hQ x y).symm.trans ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · have hcard : (Q.support.card : ℝ) ≤ ((s : ℝ) + 1) ^ D := by exact_mod_cast hQcard
    calc DM.cost ≤ Q.support.card * (2 ^ k * Bc) := hDc
      _ ≤ ((s : ℝ) + 1) ^ D * (2 ^ k * Bc) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hBc)
      _ = 2 ^ k * (((s : ℝ) + 1) ^ D * Bc) := by ring

/-- **Lemma 6.11** (the record's `OV.disj_bound` with `b = 1`): a decomposition of `R_k` of size
at most `2 · 2^k X` gives `X ≥ 2^{γk}/(16(2k+4)^6)`. -/
theorem bound_of_size1 (hPP : PlanarPricesHyp) (F : Type) [Field F] (k : ℕ)
    (Dc : Depth2 F (BVec k) (BVec k)) (hDm : Dc.matrix = disjMat F k) (X : ℝ)
    (hDs : (Dc.size : ℝ) ≤ 2 * 2 ^ k * X) :
    (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤ X := by
  have hS : (Dc.size : ℝ) ≤ 2 ^ 1 * 2 ^ k * X := by
    rw [pow_one]
    exact hDs
  have := disj_bound hPP I_9_holds F k 1 Dc hDm X hS
  rw [div_le_iff₀ (by positivity)]
  calc (2 : ℝ) ^ (gam4 * k) ≤ 8 * 2 ^ 1 * (2 * (k : ℝ) + ((1 : ℕ) : ℝ) + 3) ^ 6 * X := this
    _ = X * (16 * (2 * (k : ℝ) + 4) ^ 6) := by push_cast; ring

/-- **Theorem 6.12(c)**, from `PlanarPricesHyp`. -/
theorem thm612_c_holds : thm612_c := by
  intro hPP k _ F _ D s
  constructor
  · rintro ⟨P, L, hdeg, hP⟩
    obtain ⟨Dc, hDm, hDs⟩ := transfer_disj (fun j => (L j).THR) (2 * ((k : ℝ) + 2) ^ D)
      (by positivity) (fun T hT => and_thr_size F L T hT) P hdeg hP
    refine bound_of_size1 hPP F k Dc hDm _ ?_
    calc (Dc.size : ℝ) ≤ ((s : ℝ) + 1) ^ D * (2 ^ k * (2 * ((k : ℝ) + 2) ^ D)) := hDs
      _ = 2 * 2 ^ k * (((s : ℝ) + 1) ^ D * ((k : ℝ) + 2) ^ D) := by ring
  · rintro ⟨P, L, hdeg, hP⟩
    obtain ⟨Dc, hDm, hDs⟩ := transfer_disj (fun j => (L j).ETHR) 2 (by norm_num)
      (fun T _ => and_ethr_size F L T) P hdeg hP
    refine bound_of_size1 hPP F k Dc hDm _ ?_
    calc (Dc.size : ℝ) ≤ ((s : ℝ) + 1) ^ D * (2 ^ k * 2) := hDs
      _ = 2 * 2 ^ k * ((s : ℝ) + 1) ^ D := by ring

/-- **Lemma 6.5(b)** for every `r`: a `MOD_{p^r}` gate on `s` gates computing `f` is a polynomial
over `𝔽_p` of degree at most `p^r - 1` in the gates, namely `1 - P` with `P` from Lemma 3.8 for an
arbitrary set of residues. -/
theorem poly_of_mod {k s p r : ℕ} [Fact p.Prime] {f : BVec k → BVec k → Prop} (bk : BKind)
    (h : ModComputes (p ^ r) bk s f) :
    ∃ (P : MvPolynomial (Fin s) (ZMod p)) (L : Fin s → AffForm k), P.totalDegree ≤ p ^ r - 1 ∧
      ∀ x y, (if f x y then (1 : ZMod p) else 0) =
        MvPolynomial.eval (fun j => if bk.gate (L j) x y then (1 : ZMod p) else 0) P := by
  obtain ⟨a, A, L, hf⟩ := h
  obtain ⟨P, hPd, -, -, hev⟩ := MAcc.pp_poly_gen (p := p) r a A
  refine ⟨1 - P, L, ?_, fun x y => ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hPd)
    rw [MvPolynomial.totalDegree_one]
    exact Nat.zero_le _
  · let g : Fin s → Fin 2 := fun j => if bk.gate (L j) x y then 1 else 0
    have hpt : (fun j => if bk.gate (L j) x y then (1 : ZMod p) else 0) = ThmM.pt01 g := by
      funext j
      simp only [ThmM.pt01, g]
      split_ifs <;> simp
    rw [hpt, map_sub, map_one, hev g]
    have hsum : (((∑ j, a j * ((g j : ℕ) : ℤ) : ℤ)) : ZMod (p ^ r)) =
        ∑ j, (a j : ZMod (p ^ r)) * (if bk.gate (L j) x y then 1 else 0) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [g]
      split_ifs <;> simp
    rw [hsum]
    by_cases hI : f x y
    · rw [ite_eq_left hI, ite_eq_left ((hf x y).mp hI), sub_zero]
    · rw [ite_eq_right hI, ite_eq_right (fun h' => hI ((hf x y).mpr h')), sub_self]

/-- **Theorem 6.12(d) for prime powers**, from `PlanarPricesHyp`. -/
theorem thm612_d_primePow_holds : thm612_d_primePow := by
  intro hPP k hk p r hp _ s
  have : Fact p.Prime := ⟨hp⟩
  have H := thm612_c_holds hPP k hk (ZMod p) (p ^ r - 1) s
  exact ⟨fun h => H.1 (poly_of_mod BKind.thr h), fun h => H.2 (poly_of_mod BKind.ethr h)⟩

/-- **Theorem 6.12(d), first sentence**, from `PlanarPricesHyp`. -/
theorem thm612_d_holds : thm612_d := by
  intro hPP k hk p hp s h
  have H := (thm612_d_primePow_holds hPP k hk p 1 hp le_rfl s).1
  rw [pow_one] at H
  exact H h

/-- The bound of Theorem 6.12(c),(d) in the form used for the asymptotics:
`2^{γk} ≤ 16 · 6^6 · 3^D k^{6+D} (s+1)^D` for `k ≥ 1`. -/
theorem poly_bound_aux {k s D : ℕ} (hk : 1 ≤ k)
    (h : (2 : ℝ) ^ (gam4 * k) / (16 * (2 * (k : ℝ) + 4) ^ 6) ≤
      ((s : ℝ) + 1) ^ D * ((k : ℝ) + 2) ^ D) :
    (2 : ℝ) ^ (gam4 * k) ≤ 16 * 6 ^ 6 * 3 ^ D * (k : ℝ) ^ (6 + D) * ((s : ℝ) + 1) ^ D := by
  rw [div_le_iff₀ (by positivity)] at h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc (2 : ℝ) ^ (gam4 * k)
      ≤ ((s : ℝ) + 1) ^ D * ((k : ℝ) + 2) ^ D * (16 * (2 * (k : ℝ) + 4) ^ 6) := h
    _ ≤ ((s : ℝ) + 1) ^ D * (3 * (k : ℝ)) ^ D * (16 * (6 * (k : ℝ)) ^ 6) := by
        gcongr <;> linarith
    _ = 16 * 6 ^ 6 * 3 ^ D * (k : ℝ) ^ (6 + D) * ((s : ℝ) + 1) ^ D := by ring

/-- **The asymptotic form of Theorem 6.12(d) for prime powers**, from `PlanarPricesHyp`. -/
theorem cor613_primePow_holds : cor613_primePow := by
  intro hPP p r hp hr
  have hq : 1 ≤ p ^ r - 1 := by
    have : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  exact exp_growth (p ^ r - 1) (6 + (p ^ r - 1)) hq (16 * 6 ^ 6 * 3 ^ (p ^ r - 1))
    (fun k s => ModComputes (p ^ r) BKind.thr s (@IPb k)) (fun k hk s hs =>
      poly_bound_aux hk ((thm612_d_primePow_holds hPP k hk p r hp hr s).1 hs))

/-- **Theorem 6.12(b)**, from `PlanarPricesHyp`. -/
theorem thm612_b_holds : thm612_b := by
  intro hPP k _ s
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpos : (0 : ℝ) ≤ 2 ^ k * ((k : ℝ) + 2) := by positivity
  have h1 : (2 : ℝ) ^ k ≤ 2 ^ k * ((k : ℝ) + 2) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hkN : (0 : ℝ) ≤ (k : ℝ) * 2 ^ k := by positivity
  constructor
  · intro hs
    have hB : ∀ g ∈ ({GateKind.thr, GateKind.ethr, GateKind.relu} : Set GateKind),
        ∀ L : AffForm k, ∃ D : Depth2 ℝ (BVec k) (BVec k),
          D.matrix = Matrix.of (fun x y => g.eval L x y) ∧
          (D.size : ℝ) ≤ 2 ^ k * (4 * ((k : ℝ) + 2)) := by
      intro g hg L
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · obtain ⟨-, D, -, hm, -, hsz⟩ := I_11_holds.1 ℝ k L
        refine ⟨D, hm, ?_⟩
        have : (D.size : ℝ) ≤ 2 * 2 ^ k * ((k : ℝ) + 2) := by exact_mod_cast hsz
        linarith
      · obtain ⟨-, D, -, hm, -, hsz⟩ := I_11_holds.2.1 ℝ k L
        refine ⟨D, hm, ?_⟩
        have : (D.size : ℝ) ≤ 2 * 2 ^ k := by exact_mod_cast hsz
        linarith
      · obtain ⟨-, D, -, hm, -, hsz⟩ := I_11_holds.2.2.1 k L
        refine ⟨D, hm, ?_⟩
        have : (D.size : ℝ) ≤ 4 * 2 ^ k * ((k : ℝ) + 2) := by exact_mod_cast hsz
        linarith
    obtain ⟨D, hDm, hDs⟩ := sum_disj k s _ _ hB hs
    refine bound_of_size1 hPP ℝ k D hDm _ ?_
    have e : 2 * 2 ^ k * (2 * ((s : ℝ) + 1) * ((k : ℝ) + 2)) =
        2 * 2 ^ k + (s * (2 ^ k * (4 * ((k : ℝ) + 2))) + 4 * ((k : ℝ) * 2 ^ k) + 6 * 2 ^ k) := by
      ring
    rw [e]
    linarith
  · intro hs
    have hB : ∀ g ∈ ({GateKind.thr, GateKind.ethr} : Set GateKind), ∀ L : AffForm k,
        ∃ D : Depth2 ℝ (BVec k) (BVec k), D.matrix = Matrix.of (fun x y => g.eval L x y) ∧
          (D.size : ℝ) ≤ 2 ^ k * (2 * ((k : ℝ) + 2)) := by
      intro g hg L
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · obtain ⟨-, D, -, hm, -, hsz⟩ := I_11_holds.1 ℝ k L
        refine ⟨D, hm, ?_⟩
        have : (D.size : ℝ) ≤ 2 * 2 ^ k * ((k : ℝ) + 2) := by exact_mod_cast hsz
        linarith
      · obtain ⟨-, D, -, hm, -, hsz⟩ := I_11_holds.2.1 ℝ k L
        refine ⟨D, hm, ?_⟩
        have : (D.size : ℝ) ≤ 2 * 2 ^ k := by exact_mod_cast hsz
        linarith
    obtain ⟨D, hDm, hDs⟩ := sum_disj k s _ _ hB hs
    refine bound_of_size1 hPP ℝ k D hDm _ ?_
    have e : 2 * 2 ^ k * (((s : ℝ) + 1) * ((k : ℝ) + 2)) =
        2 * 2 ^ k + (s * (2 ^ k * (2 * ((k : ℝ) + 2))) + 2 * ((k : ℝ) * 2 ^ k) + 2 * 2 ^ k) := by
      ring
    rw [e]
    linarith

/-- **Corollary 6.13(b) for `SUM ∘ ReLU`**, from `PlanarPricesHyp`. -/
theorem cor613_b_relu_holds : cor613_b_relu := by
  intro hPP
  refine exp_growth 1 7 le_rfl (96 * 6 ^ 6)
    (fun k s => SumComputes {GateKind.relu} s (boolToReal (@IPb k))) (fun k hk s hs => ?_)
  have hsub : ({GateKind.relu} : Set GateKind) ⊆ {GateKind.thr, GateKind.ethr, GateKind.relu} :=
    Set.singleton_subset_iff.mpr (by simp)
  have h1 := (thm612_b_holds hPP k hk s).1 (sumComputes_mono hsub hs)
  rw [div_le_iff₀ (by positivity)] at h1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  calc (2 : ℝ) ^ (gam4 * k)
      ≤ 2 * ((s : ℝ) + 1) * ((k : ℝ) + 2) * (16 * (2 * (k : ℝ) + 4) ^ 6) := h1
    _ ≤ 2 * ((s : ℝ) + 1) * (3 * (k : ℝ)) * (16 * (6 * (k : ℝ)) ^ 6) := by
        gcongr <;> linarith
    _ = 96 * 6 ^ 6 * (k : ℝ) ^ 7 * ((s : ℝ) + 1) ^ 1 := by ring

/-- **Theorem 6.8(a), second sentence**, from `PlanarPricesHyp`. -/
theorem thm68_a_thr_holds : thm68_a_thr := by
  intro hPP k _ s hs
  have := sum_hadamard_bound hPP {GateKind.thr} ((k : ℝ) + 2) (fun g hg L => by
    rw [Set.mem_singleton_iff] at hg
    subst hg
    obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.1 ℝ k L
    exact ⟨D, hm, hc⟩) hs
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 6.8(a), third sentence**, from `PlanarPricesHyp`. -/
theorem thm68_a_mixed_holds : thm68_a_mixed := by
  intro hPP k _ s hs
  have hB : ∀ g ∈ ({GateKind.thr, GateKind.ethr, GateKind.relu} : Set GateKind), ∀ L : AffForm k,
      ∃ D : Depth2 ℝ (BVec k) (BVec k), D.matrix = Matrix.of (fun x y => g.eval L x y) ∧
        D.cost ≤ 2 ^ k * (2 * ((k : ℝ) + 2)) := by
    intro g hg L
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    have hpos : (0 : ℝ) ≤ 2 ^ k * ((k : ℝ) + 2) := by positivity
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ k * ((k : ℝ) + 2) :=
      le_mul_of_one_le_right (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rcases hg with rfl | rfl | rfl
    · obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.1 ℝ k L
      exact ⟨D, hm, by linarith⟩
    · obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.2.1 ℝ k L
      exact ⟨D, hm, by linarith⟩
    · obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.2.2.1 k L
      exact ⟨D, hm, by linarith⟩
  have := sum_hadamard_bound hPP _ _ hB hs
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Remark 6.9**, ReLU networks with `2k` units: the record's construction (`I_13_sep_holds`)
uses `k` units in each hidden layer. -/
theorem rem69_relu_holds : rem69_relu := by
  intro k _
  refine ⟨k, k, by omega, pairGate k 1, fun _ _ => 1, fun t => -((t : ℕ) : ℝ), 0,
    fun t => reluCoef t, fun x y => ?_⟩
  simp only [relu_pair, sum_pair_eq_ip, reluFn_nat_sub, zero_add]
  rw [boolToReal_IP2b, Fin.sum_univ_eq_sum_range (fun t => reluCoef t *
    (if t < ip x y then (ip x y : ℝ) - t else 0)) k]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, filter_lt_range (ip_le x y), reluCoef_profile]

/-- **Theorem 6.8(b)**, from `PlanarPricesHyp`. -/
theorem thm68_b_holds : thm68_b := by
  intro hPP k _ F _ hF2 D s
  constructor
  · rintro ⟨P, L, hdeg, hP⟩
    obtain ⟨Dc, hDm, hDc⟩ := transfer_hadamard (fun j => (L j).THR) (((k : ℝ) + 2) ^ D)
      (by positivity) (fun T hT => and_thr_depth2_le F L T hT) P hdeg hP
    exact hadamard_lower hPP F hF2 k _ Dc hDm hDc
  · rintro ⟨P, L, hdeg, hP⟩
    obtain ⟨Dc, hDm, hDc⟩ := transfer_hadamard (fun j => (L j).ETHR) 1 zero_le_one
      (fun T _ => by
        obtain ⟨D', hm, hc⟩ := and_ethr_depth2 F L T
        exact ⟨D', hm, by linarith⟩) P hdeg hP
    refine hadamard_lower hPP F hF2 k _ Dc hDm (hDc.trans (le_of_eq ?_))
    ring

/-- **Theorem 6.8(c) for prime powers**, `p` odd, from `PlanarPricesHyp`. -/
theorem thm68_c_primePow_holds : thm68_c_primePow := by
  intro hPP k hk p r hp hp2 _ s
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  have H := thm68_b_holds hPP k hk (ZMod p) h2 (p ^ r - 1) s
  exact ⟨fun h => H.1 (poly_of_mod BKind.thr h), fun h => H.2 (poly_of_mod BKind.ethr h)⟩

/-- **Theorem 6.8(c), first sentence**, `p` odd, from `PlanarPricesHyp`. -/
theorem thm68_c_holds : thm68_c := by
  intro hPP k hk p hp hp2 s h
  have H := (thm68_c_primePow_holds hPP k hk p 1 hp hp2 le_rfl s).1
  rw [pow_one] at H
  exact H h

end OVExt

end EpRigidity
