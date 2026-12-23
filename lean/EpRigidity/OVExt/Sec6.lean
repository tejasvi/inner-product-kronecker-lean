import EpRigidity.OVExt.Sec6Defs
import EpRigidity.OVExt.CC0

/-!
# Proofs: Proposition 6.1 and Lemmas 6.5, 6.6, 6.7 and 6.11 of arXiv:2612.00720v7

Proposition 6.1 is the cost part of the record's `I_5` and the depth-two part of its `I_9`.
Lemma 6.5(a): on `{0,1}` inputs a monomial `z^μ` is the indicator of the AND of the gates in the
support of `μ` (`prod_pow_ind`); grouping the monomials by their supports gives the `λ_I`.
Lemma 6.5(b) is `1 - P` with `P` the polynomial of Lemma 3.8 for an arbitrary set of residues
(`MAcc.pp_poly_gen`), and Lemma 6.5(c) is
`ccComp_poly`. Lemma 6.6 maps the polynomial to `E` and applies `ml_affine` with the record's bounds
for ANDs of gates. Lemma 6.7 combines the record's decompositions of single gates (`I_11`), mapped
from `ℝ` to `K`. Lemma 6.11 is `bound_of_size1`.
-/

open Finset

namespace EpRigidity

namespace OVExt

open Classical OV

/-- **Proposition 6.1**, from `PlanarPricesHyp`. -/
theorem prop61_holds : prop61 := by
  intro hPP K _ k
  refine ⟨fun A hA D hD => ?_, fun D hD => ?_⟩
  · have h := (I_5_holds hPP K k A hA D hD).1
    rwa [Ed_two] at h
  · have h := (I_9_holds hPP K k (disjMat K k) (Or.inl rfl)).2 D hD
    rwa [Ed_four] at h

/-- On `{0,1}` inputs a monomial is the indicator of the AND of its variables. -/
theorem prod_pow_ind {F : Type} [Field F] {s : ℕ} (d : Fin s →₀ ℕ) (b : Fin s → Prop) :
    ∏ i, (if b i then (1 : F) else 0) ^ d i = if (∀ i ∈ d.support, b i) then 1 else 0 := by
  by_cases hall : ∀ i ∈ d.support, b i
  · rw [ite_eq_left hall]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : d i = 0
    · rw [hi, pow_zero]
    · rw [ite_eq_left (hall i (Finsupp.mem_support_iff.mpr hi)), one_pow]
  · rw [ite_eq_right hall]
    obtain ⟨i, hi⟩ := not_forall.mp hall
    obtain ⟨hi1, hb⟩ := not_imp.mp hi
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [ite_eq_right hb, zero_pow (Finsupp.mem_support_iff.mp hi1)]

/-- **Lemma 6.5(a)**. -/
theorem lem65_a_holds : lem65_a := by
  refine ⟨fun F _ k s D g P hP => ?_, card_small_subsets⟩
  refine ⟨fun I => ∑ μ ∈ P.support.filter (fun μ => μ.support = I), P.coeff μ,
    fun I hI => ?_, ?_⟩
  · refine Finset.sum_eq_zero fun μ hμ => ?_
    exfalso
    obtain ⟨hμs, hμI⟩ := Finset.mem_filter.mp hμ
    have h1 := MvPolynomial.le_totalDegree hμs
    have h2 : μ.support.card ≤ μ.sum (fun _ e => e) := by
      rw [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    rw [hμI] at h2
    omega
  · ext x y
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [MvPolynomial.eval_eq']
    simp only [prod_pow_ind, commMat, Matrix.of_apply, Finset.sum_mul]
    rw [← Finset.sum_fiberwise P.support (fun μ => μ.support)]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun μ hμ => ?_
    rw [(Finset.mem_filter.mp hμ).2]
    split_ifs <;> rfl

/-- **Lemma 6.5(b)**. -/
theorem lem65_b_holds : lem65_b := by
  intro p r s _ a A
  obtain ⟨P, hPd, -, -, hev⟩ := MAcc.pp_poly_gen (p := p) r a A
  refine ⟨1 - P, (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hPd), fun z => ?_⟩
  · rw [MvPolynomial.totalDegree_one]
    exact Nat.zero_le _
  · have hpt : (fun j => ((z j : ℕ) : ZMod p)) = ThmM.pt01 z := rfl
    rw [hpt, map_sub, map_one, hev z]
    have hsum : (((∑ j, a j * ((z j : ℕ) : ℤ) : ℤ)) : ZMod (p ^ r)) =
        ∑ j, (a j : ZMod (p ^ r)) * ((z j : ℕ) : ZMod (p ^ r)) := by
      simp
    rw [hsum]
    by_cases hA : (∑ j, (a j : ZMod (p ^ r)) * ((z j : ℕ) : ZMod (p ^ r))) ∈ A
    · rw [ite_eq_left hA, ite_eq_left hA, sub_zero]
    · rw [ite_eq_right hA, ite_eq_right hA, sub_self]

/-- **Lemma 6.5(c)**. -/
theorem lem65_c_holds : lem65_c := by
  intro p k s Δ _ L f h
  exact ccComp_poly h

/-- A polynomial over `F` of gates computing `f`, mapped to an extension field `E`. -/
theorem poly_map {F : Type} [Field F] (E : Type) [Field E] [Algebra F E] {k s D : ℕ}
    {f : BVec k → BVec k → Prop} (G : Fin s → BVec k → BVec k → Prop)
    (P : MvPolynomial (Fin s) F) (hdeg : P.totalDegree ≤ D)
    (hP : ∀ x y, (if f x y then (1 : F) else 0) =
      MvPolynomial.eval (fun j => if G j x y then (1 : F) else 0) P) :
    (MvPolynomial.map (algebraMap F E) P).totalDegree ≤ D ∧
      ∀ x y, (if f x y then (1 : E) else 0) = MvPolynomial.eval
        (fun j => if G j x y then (1 : E) else 0) (MvPolynomial.map (algebraMap F E) P) := by
  have hdeg' : (MvPolynomial.map (algebraMap F E) P).totalDegree ≤ P.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  refine ⟨hdeg'.trans hdeg, fun x y => ?_⟩
  have hg : (fun j => if G j x y then (1 : E) else 0) =
      (algebraMap F E) ∘ (fun j => if G j x y then (1 : F) else 0) := by
    funext j
    simp only [Function.comp_apply]
    split_ifs <;> simp
  rw [MvPolynomial.eval_map, hg, ← MvPolynomial.eval₂_comp, ← hP x y]
  split_ifs <;> simp

/-- **Lemma 6.6**. -/
theorem lem66_holds : lem66 := by
  intro F _ E _ _ k D s f l l'
  constructor
  · rintro ⟨P, L, hdeg, hP⟩
    obtain ⟨hdegE, hPE⟩ := poly_map E (fun j => (L j).THR) P hdeg hP
    obtain ⟨Q, hQd, hQml, hQcard, hQ⟩ := ml_affine (fun j => (L j).THR) _ hdegE hPE l l'
    have hcard : (Q.support.card : ℝ) ≤ ((s : ℝ) + 1) ^ D := by exact_mod_cast hQcard
    refine ⟨?_, ?_⟩
    · obtain ⟨DM, hDm, hDc⟩ := poly_depth2 (fun j => (L j).THR) (2 ^ k * ((k : ℝ) + 2) ^ D) D
        (fun T hT => and_thr_depth2_le E L T hT) Q hQd hQml
      refine ⟨DM, ?_, ?_⟩
      · rw [hDm]
        ext x y
        rw [Matrix.of_apply]
        exact (hQ x y).symm
      · calc DM.cost ≤ Q.support.card * (2 ^ k * ((k : ℝ) + 2) ^ D) := hDc
          _ ≤ ((s : ℝ) + 1) ^ D * (2 ^ k * ((k : ℝ) + 2) ^ D) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 2 ^ k * (((s : ℝ) + 1) * ((k : ℝ) + 2)) ^ D := by
              rw [mul_pow]
              ring
    · obtain ⟨DM, hDm, hDs⟩ := poly_depth2_size (fun j => (L j).THR)
        (2 ^ k * (2 * ((k : ℝ) + 2) ^ D)) D (fun T hT => and_thr_size E L T hT) Q hQd hQml
      refine ⟨DM, ?_, ?_⟩
      · rw [hDm]
        ext x y
        rw [Matrix.of_apply]
        exact (hQ x y).symm
      · calc (DM.size : ℝ) ≤ Q.support.card * (2 ^ k * (2 * ((k : ℝ) + 2) ^ D)) := hDs
          _ ≤ ((s : ℝ) + 1) ^ D * (2 ^ k * (2 * ((k : ℝ) + 2) ^ D)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 2 * 2 ^ k * (((s : ℝ) + 1) * ((k : ℝ) + 2)) ^ D := by
              rw [mul_pow]
              ring
  · rintro ⟨P, L, hdeg, hP⟩
    obtain ⟨hdegE, hPE⟩ := poly_map E (fun j => (L j).ETHR) P hdeg hP
    obtain ⟨Q, hQd, hQml, hQcard, hQ⟩ := ml_affine (fun j => (L j).ETHR) _ hdegE hPE l l'
    have hcard : (Q.support.card : ℝ) ≤ ((s : ℝ) + 1) ^ D := by exact_mod_cast hQcard
    refine ⟨?_, ?_⟩
    · obtain ⟨DM, hDm, hDc⟩ := poly_depth2 (fun j => (L j).ETHR) (2 ^ k) D
        (fun T _ => and_ethr_depth2 E L T) Q hQd hQml
      refine ⟨DM, ?_, ?_⟩
      · rw [hDm]
        ext x y
        rw [Matrix.of_apply]
        exact (hQ x y).symm
      · calc DM.cost ≤ Q.support.card * 2 ^ k := hDc
          _ ≤ ((s : ℝ) + 1) ^ D * 2 ^ k := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 2 ^ k * ((s : ℝ) + 1) ^ D := by ring
    · obtain ⟨DM, hDm, hDs⟩ := poly_depth2_size (fun j => (L j).ETHR) (2 ^ k * 2) D
        (fun T _ => and_ethr_size E L T) Q hQd hQml
      refine ⟨DM, ?_, ?_⟩
      · rw [hDm]
        ext x y
        rw [Matrix.of_apply]
        exact (hQ x y).symm
      · calc (DM.size : ℝ) ≤ Q.support.card * (2 ^ k * 2) := hDs
          _ ≤ ((s : ℝ) + 1) ^ D * (2 ^ k * 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 2 * 2 ^ k * ((s : ℝ) + 1) ^ D := by ring

/-- Base change does not change the number of wires. -/
theorem depth2_map_size {K S : Type*} [CommRing K] [CommRing S] {α β : Type*} [Fintype α]
    [Fintype β] (f : K →+* S) (hf : Function.Injective f) (D : Depth2 K α β) :
    (D.map f).size = D.size := by
  simp only [Depth2.size, Depth2.map]
  rw [nnz_map f hf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nnzV_map f hf, nnzV_map f hf]

/-- The step of Lemma 6.7: an exact real linear combination of `s` gates, each with decompositions
of cost at most `Nκ` and with at most `2Nκ` wires, gives the bounds `N(1+κs)` and `2N(1+κs)`. -/
theorem decomp_of_sum (K : Type) [RCLike K] {k s : ℕ} {f : BVec k → BVec k → Prop} (l l' : K)
    (ks : Set GateKind) (κ : ℝ)
    (hB : ∀ g ∈ ks, ∀ L : AffForm k, ∃ D : Depth2 ℝ (BVec k) (BVec k),
      D.matrix = Matrix.of (fun x y => g.eval L x y) ∧ D.cost ≤ 2 ^ k * κ ∧
        (D.size : ℝ) ≤ 2 * 2 ^ k * κ)
    (hs : SumComputes ks s (boolToReal f)) : DecompBounds K k f l l' (1 + κ * s) := by
  obtain ⟨c₀, c, g, L, hg, hfx⟩ := hs
  choose DG hDGm hDGc hDGs using fun j => hB (g j) (hg j) (L j)
  have hf : Function.Injective (algebraMap ℝ K) := (algebraMap ℝ K).injective
  have hmat : ∀ x y, (l • onesMat K (BVec k) (BVec k) + l' • commMat K f) x y =
      (l + l' * algebraMap ℝ K c₀) +
        ∑ j, (l' * algebraMap ℝ K (c j)) * algebraMap ℝ K ((g j).eval (L j) x y) := by
    intro x y
    have hx : (if f x y then (1 : K) else 0) = algebraMap ℝ K c₀ +
        ∑ j, algebraMap ℝ K (c j) * algebraMap ℝ K ((g j).eval (L j) x y) := by
      have h1 := congrArg (algebraMap ℝ K) (hfx x y)
      simp only [boolToReal, map_add, map_sum, map_mul] at h1
      rw [← h1]
      split_ifs <;> simp
    simp only [Matrix.add_apply, Matrix.smul_apply, onesMat, commMat, Matrix.of_apply, smul_eq_mul,
      mul_one]
    rw [hx]
    have e : ∀ j, (l' * algebraMap ℝ K (c j)) * algebraMap ℝ K ((g j).eval (L j) x y) =
        l' * (algebraMap ℝ K (c j) * algebraMap ℝ K ((g j).eval (L j) x y)) := fun j => by ring
    simp only [e, ← Finset.mul_sum]
    ring
  have hM : ∀ DS : Depth2 K (BVec k) (BVec k), DS.matrix = ∑ j ∈ Finset.univ,
      (((DG j).map (algebraMap ℝ K)).smul (l' * algebraMap ℝ K (c j))).matrix →
      (((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul (l + l' * algebraMap ℝ K c₀)).add
        DS).matrix = l • onesMat K (BVec k) (BVec k) + l' • commMat K f := by
    intro DS hSm
    rw [Depth2.add_matrix, Depth2.smul_matrix, Depth2.ones_matrix, hSm]
    ext x y
    rw [hmat x y]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Depth2.smul_matrix,
      depth2_map_matrix, hDGm, Matrix.map_apply, Matrix.of_apply, onesMat, smul_eq_mul, mul_one]
  constructor
  · obtain ⟨DS, hSm, hSc⟩ := Depth2.exists_sum Finset.univ
      (fun j => ((DG j).map (algebraMap ℝ K)).smul (l' * algebraMap ℝ K (c j)))
    refine ⟨((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul (l + l' * algebraMap ℝ K c₀)).add DS,
      hM DS hSm, ?_⟩
    have hc1 := ones_cost_BVec (R := K) k
    have hc2 := Depth2.smul_cost (l + l' * algebraMap ℝ K c₀)
      (Depth2.ones : Depth2 K (BVec k) (BVec k))
    have hc3 := Depth2.add_cost ((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul
      (l + l' * algebraMap ℝ K c₀)) DS
    have hc4 : ∑ j ∈ Finset.univ,
        (((DG j).map (algebraMap ℝ K)).smul (l' * algebraMap ℝ K (c j))).cost ≤
          ∑ _j : Fin s, 2 ^ k * κ :=
      Finset.sum_le_sum fun j _ => (Depth2.smul_cost _ _).trans (by
        rw [depth2_map_cost _ hf]
        exact hDGc j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc4
    calc _ ≤ 2 ^ k + s * (2 ^ k * κ) := by linarith
      _ = 2 ^ k * (1 + κ * s) := by ring
  · obtain ⟨DS, hSm, hSs⟩ := exists_sum_size Finset.univ
      (fun j => ((DG j).map (algebraMap ℝ K)).smul (l' * algebraMap ℝ K (c j)))
    refine ⟨((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul (l + l' * algebraMap ℝ K c₀)).add DS,
      hM DS hSm, ?_⟩
    have h1 := ones_size_BVec (R := K) k
    have h2 := smul_size (l + l' * algebraMap ℝ K c₀) (Depth2.ones : Depth2 K (BVec k) (BVec k))
    have h3 := Depth2.add_size ((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul
      (l + l' * algebraMap ℝ K c₀)) DS
    have h2' : (((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul
        (l + l' * algebraMap ℝ K c₀)).size : ℝ) ≤
          (Depth2.ones : Depth2 K (BVec k) (BVec k)).size := by
      exact_mod_cast h2
    have h3' : ((((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul
        (l + l' * algebraMap ℝ K c₀)).add DS).size : ℝ) ≤
          (((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul
            (l + l' * algebraMap ℝ K c₀)).size : ℝ) + DS.size := by
      exact_mod_cast h3
    have hSs' : (DS.size : ℝ) ≤ ∑ j ∈ Finset.univ,
        ((((DG j).map (algebraMap ℝ K)).smul (l' * algebraMap ℝ K (c j))).size : ℝ) := by
      exact_mod_cast hSs
    have h4 : ∑ j ∈ Finset.univ,
        ((((DG j).map (algebraMap ℝ K)).smul (l' * algebraMap ℝ K (c j))).size : ℝ) ≤
          ∑ _j : Fin s, 2 * 2 ^ k * κ := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h5 := smul_size (l' * algebraMap ℝ K (c j)) ((DG j).map (algebraMap ℝ K))
      rw [depth2_map_size _ hf] at h5
      have h6 : ((((DG j).map (algebraMap ℝ K)).smul (l' * algebraMap ℝ K (c j))).size : ℝ) ≤
          (DG j).size := by
        exact_mod_cast h5
      linarith [hDGs j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    calc _ ≤ 2 * 2 ^ k + s * (2 * 2 ^ k * κ) := by linarith
      _ = 2 * 2 ^ k * (1 + κ * s) := by ring

/-- **Lemma 6.7**. -/
theorem lem67_holds : lem67 := by
  intro K _ k s f l l'
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have hthr : ∀ L : AffForm k, ∃ D : Depth2 ℝ (BVec k) (BVec k),
      D.matrix = Matrix.of (fun x y => GateKind.thr.eval L x y) ∧ D.cost ≤ 2 ^ k * ((k : ℝ) + 2) ∧
        (D.size : ℝ) ≤ 2 * 2 ^ k * ((k : ℝ) + 2) := by
    intro L
    obtain ⟨-, D, -, hm, hc, hsz⟩ := I_11_holds.1 ℝ k L
    exact ⟨D, hm, hc, by exact_mod_cast hsz⟩
  have hethr : ∀ L : AffForm k, ∃ D : Depth2 ℝ (BVec k) (BVec k),
      D.matrix = Matrix.of (fun x y => GateKind.ethr.eval L x y) ∧ D.cost ≤ 2 ^ k ∧
        (D.size : ℝ) ≤ 2 * 2 ^ k := by
    intro L
    obtain ⟨-, D, -, hm, hc, hsz⟩ := I_11_holds.2.1 ℝ k L
    exact ⟨D, hm, hc, by exact_mod_cast hsz⟩
  have hrelu : ∀ L : AffForm k, ∃ D : Depth2 ℝ (BVec k) (BVec k),
      D.matrix = Matrix.of (fun x y => GateKind.relu.eval L x y) ∧
        D.cost ≤ 2 * 2 ^ k * ((k : ℝ) + 2) ∧ (D.size : ℝ) ≤ 4 * 2 ^ k * ((k : ℝ) + 2) := by
    intro L
    obtain ⟨-, D, -, hm, hc, hsz⟩ := I_11_holds.2.2.1 k L
    exact ⟨D, hm, hc, by exact_mod_cast hsz⟩
  have h1 : (2 : ℝ) ^ k ≤ 2 ^ k * ((k : ℝ) + 2) :=
    le_mul_of_one_le_right hN.le (by linarith)
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · have h := decomp_of_sum K l l' {GateKind.ethr} 1 (fun g hg L => by
      rw [Set.mem_singleton_iff] at hg
      subst hg
      obtain ⟨D, hm, hc, hsz⟩ := hethr L
      exact ⟨D, hm, by linarith, by linarith⟩) hs
    rwa [one_mul] at h
  · exact decomp_of_sum K l l' {GateKind.thr, GateKind.ethr} ((k : ℝ) + 2) (fun g hg L => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact hthr L
      · obtain ⟨D, hm, hc, hsz⟩ := hethr L
        exact ⟨D, hm, by linarith, by linarith⟩) hs
  · exact decomp_of_sum K l l' {GateKind.thr, GateKind.ethr, GateKind.relu} (2 * ((k : ℝ) + 2))
      (fun g hg L => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl
        · obtain ⟨D, hm, hc, hsz⟩ := hthr L
          exact ⟨D, hm, by linarith, by linarith⟩
        · obtain ⟨D, hm, hc, hsz⟩ := hethr L
          exact ⟨D, hm, by linarith, by linarith⟩
        · obtain ⟨D, hm, hc, hsz⟩ := hrelu L
          exact ⟨D, hm, by linarith, by linarith⟩) hs

/-- **Lemma 6.11**, from `PlanarPricesHyp`. -/
theorem lem611_holds : lem611 := by
  intro hPP K _ k τ D hD hS
  exact bound_of_size1 hPP K k D hD τ hS

end OVExt

end EpRigidity
