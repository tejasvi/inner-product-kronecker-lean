import EpRigidity.Proofs.V4.MwHead5
import EpRigidity.Proofs.V4.MwCover

/-!
# Headed pieces: the covering reduction

* `two_sided_gen`: Lemma 3.16 for any genericity predicate;
* `card_not_genericH`: at most `6((c|𝒥|)² + 1) e^{−k/(5000c²)} 4^k` pairs `(Y, x)` are not generic
  for a family of headed pieces (conditions on `[k]` and on the pairwise intersections of main blocks);
* `GateYoungH`, `poly_youngH`, `pp_coverH`: products of at most `D` gates are headed pieces with at
  most `c` main blocks and heads of at most `hd` points, and the prime-power covers are Young sums of
  such pieces;
* `reduction_coreH`, `circuit_boundH`: the covering reduction for headed pieces.
-/

open Finset MvPolynomial

namespace EpRigidity

namespace MwHead

open ThmM MwCover

variable {k s : ℕ}

open scoped Classical in
theorem card_not_genericH (k c : ℕ) (hc : 0 < c) {c' : ℕ} {ι : Type*} (𝒥 : Finset ι)
    (lab : ι → Fin k → Fin c') :
    ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
        ¬ GenericH c 𝒥 lab YX.1 YX.2).card : ℝ) ≤
      6 * (((c : ℝ) * 𝒥.card) ^ 2 + 1) * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := by
  classical
  set idx := (𝒥 ×ˢ 𝒥) ×ˢ (mainL c c' ×ˢ mainL c c') with hidx
  have hsub : (univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
      ¬ GenericH c 𝒥 lab YX.1 YX.2) ⊆
      (univ.filter fun YX : Finset (Fin k) × Finset (Fin k) => ¬ GoodSet k c univ YX.1 YX.2) ∪
        idx.biUnion fun t => univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          ¬ GoodSet k c (blk (lab t.1.1) t.2.1 ∩ blk (lab t.1.2) t.2.2) YX.1 YX.2 := by
    intro YX hYX
    simp only [mem_filter, mem_univ, true_and] at hYX
    unfold GenericH at hYX
    rw [not_and_or] at hYX
    rcases hYX with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · push Not at h
      obtain ⟨J, hJ, J', hJ', b, hb, b', hb', hbad⟩ := h
      refine mem_union_right _ (mem_biUnion.mpr ⟨((J, J'), (b, b')), ?_,
        mem_filter.mpr ⟨mem_univ _, hbad⟩⟩)
      simp only [hidx, mem_product]
      exact ⟨⟨hJ, hJ'⟩, hb, hb'⟩
  have hcard : (idx.card : ℝ) ≤ ((c : ℝ) * 𝒥.card) ^ 2 := by
    have h1 : ((mainL c c').card : ℝ) ≤ c := by exact_mod_cast card_mainL c c'
    have h0 : (0 : ℝ) ≤ (mainL c c').card := Nat.cast_nonneg _
    have hmm : ((mainL c c').card : ℝ) * (mainL c c').card ≤ c * c :=
      mul_le_mul h1 h1 h0 (by positivity)
    rw [hidx, card_product, card_product, card_product]
    push_cast
    calc (𝒥.card : ℝ) * 𝒥.card * ((mainL c c').card * (mainL c c').card)
        ≤ (𝒥.card : ℝ) * 𝒥.card * (c * c) := mul_le_mul_of_nonneg_left hmm (by positivity)
      _ = ((c : ℝ) * 𝒥.card) ^ 2 := by ring
  have hE : (0 : ℝ) ≤ 6 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := by positivity
  calc ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
        ¬ GenericH c 𝒥 lab YX.1 YX.2).card : ℝ)
      ≤ ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
            ¬ GoodSet k c univ YX.1 YX.2).card : ℝ) +
          ∑ t ∈ idx, ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
            ¬ GoodSet k c (blk (lab t.1.1) t.2.1 ∩ blk (lab t.1.2) t.2.2) YX.1 YX.2).card : ℝ) := by
        have := (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left card_biUnion_le _))
        exact_mod_cast this
    _ ≤ 6 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k +
          ∑ _t ∈ idx, 6 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k :=
        add_le_add (card_not_goodSet k c hc _) (sum_le_sum fun t _ => card_not_goodSet k c hc _)
    _ = (1 + idx.card) * (6 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (1 + ((c : ℝ) * 𝒥.card) ^ 2) * (6 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k) := by gcongr
    _ = 6 * (((c : ℝ) * 𝒥.card) ^ 2 + 1) * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := by ring

/-- Products of at most `D` gates are headed pieces: at most `c` main labels and heads of at most
`hd` points. -/
def GateYoungH (g : Fin s → BVec k → BVec k → Prop) (D c c' hd : ℕ) : Prop :=
  ∀ S : Finset (Fin s), S.card ≤ D → ∃ lab : Fin k → Fin c', (headL c lab).card ≤ hd ∧
    ∃ Φ : (Fin c' → ℕ) → BVec k → Prop, ∀ x y : BVec k, (∀ j ∈ S, g j x y) ↔ Φ (ct lab (supp x)) y

open scoped Classical in
theorem two_sided_gen (q p c k : ℕ) {ι : Type} (𝒥 : Finset ι) (lab : ι → Fin k → Fin c)
    (φ : BVec k → ι → (Fin c → ℕ) → ZMod p) (r : ℕ) (Gen : Finset (Fin k) → Finset (Fin k) → Prop)
    (hosl : ∀ (Y : Finset (Fin k)) (ψ : ι → (Fin c → ℕ) → ZMod p),
      (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab ψ u = 0) →
        ∀ x : Finset (Fin k), Gen Y x → youngSum 𝒥 lab ψ x = 0)
    (hvan : ∀ x y : BVec k, ip x y % q = r % q → youngSum 𝒥 lab (φ y) (supp x) = 0) :
    (univ.filter fun xy : BVec k × BVec k => youngSum 𝒥 lab (φ xy.2) (supp xy.1) ≠ 0).card ≤
      (univ.filter fun YX : Finset (Fin k) × Finset (Fin k) => ¬ Gen YX.1 YX.2).card := by
  refine Finset.card_le_card_of_injOn (fun xy => (supp xy.2, supp xy.1)) ?_ ?_
  · intro xy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hxy ⊢
    intro hgen
    apply hxy
    refine hosl (supp xy.2) (φ xy.2) (fun u hu => ?_) (supp xy.1) hgen
    have h1 : supp ((suppEquiv k).symm u) = u := (suppEquiv k).apply_symm_apply u
    have := hvan ((suppEquiv k).symm u) xy.2 (by rw [ip_eq_card, h1]; exact hu)
    rwa [h1] at this
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((suppEquiv k).injective h.2) ((suppEquiv k).injective h.1)


open Classical in
/-- A multilinear polynomial of degree `≤ D` in headed gate values is a Young sum of headed pieces. -/
theorem poly_youngH {p : ℕ} [Fact p.Prime] (g : Fin s → BVec k → BVec k → Prop) {D c c' hd : ℕ}
    (hc : 1 ≤ c') (hY : GateYoungH g D c c' hd) (P : MvPolynomial (Fin s) (ZMod p))
    (hml : ∀ μ ∈ P.support, ∀ j, μ j ≤ 1) (hdeg : P.totalDegree ≤ D) :
    ∃ (lab : (Fin s →₀ ℕ) → Fin k → Fin c') (φ : BVec k → (Fin s →₀ ℕ) → (Fin c' → ℕ) → ZMod p),
      (∀ μ ∈ P.support, (headL c (lab μ)).card ≤ hd) ∧
      ∀ x y : BVec k, youngSum P.support lab (φ y) (supp x) = eval (pt01 (zvec g x y)) P := by
  have hsupp : ∀ μ ∈ P.support, μ.support.card ≤ D := by
    intro μ hμ
    calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
      _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      _ = μ.sum (fun _ e => e) := rfl
      _ ≤ P.totalDegree := le_totalDegree hμ
      _ ≤ D := hdeg
  have hY' : ∀ μ : Fin s →₀ ℕ, ∃ (lab : Fin k → Fin c') (Φ : (Fin c' → ℕ) → BVec k → Prop),
      μ ∈ P.support → (headL c lab).card ≤ hd ∧
        ∀ x y : BVec k, (∀ j ∈ μ.support, g j x y) ↔ Φ (ct lab (supp x)) y := by
    intro μ
    by_cases hμ : μ ∈ P.support
    · obtain ⟨lab, hlab, Φ, h⟩ := hY μ.support (hsupp μ hμ)
      exact ⟨lab, Φ, fun _ => ⟨hlab, h⟩⟩
    · exact ⟨fun _ => ⟨0, by omega⟩, fun _ _ => True, fun h => absurd h hμ⟩
  choose lab Φ hΦ using hY'
  refine ⟨lab, fun y μ cv => P.coeff μ * (if Φ μ cv y then 1 else 0), fun μ hμ => (hΦ μ hμ).1,
    fun x y => ?_⟩
  rw [show pt01 (zvec g x y) = fun j => ((zvec g x y j : ℕ) : ZMod p) from rfl,
    eval_multilinear P hml (zvec g x y)]
  unfold youngSum
  refine Finset.sum_congr rfl fun μ hμ => ?_
  show P.coeff μ * (if Φ μ (ct (lab μ) (supp x)) y then 1 else 0) =
    P.coeff μ * (if ∀ i ∈ μ.support, zvec g x y i = 1 then 1 else 0)
  congr 1
  have hiff : (∀ i ∈ μ.support, zvec g x y i = 1) ↔ Φ μ (ct (lab μ) (supp x)) y := by
    rw [← (hΦ μ hμ).2 x y]
    refine forall₂_congr fun i _ => ?_
    simp only [zvec]
    split_ifs with h <;> simp [h]
  by_cases h : Φ μ (ct (lab μ) (supp x)) y
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]


open Classical in
/-- **The covering reduction for headed pieces.** -/
theorem reduction_coreH {q c c' : ℕ} (hq : 2 ≤ q) (hc : 1 ≤ c) (hkq : q - 1 ≤ k)
    {ι ρ : Type} (R : Finset ρ) (pr : ρ → ℕ) (𝒥 : ρ → Finset ι) (lab : ρ → ι → Fin k → Fin c')
    (φ : ∀ r, BVec k → ι → (Fin c' → ℕ) → ZMod (pr r)) (Z : BVec k → BVec k → Prop)
    (hZ : (∀ x y, Z x y ↔ ip x y % q = 0) ∨ (∀ x y, Z x y ↔ ip x y % q ≠ 0))
    (hcov : ∀ x y, Z x y → ∃ r ∈ R, youngSum (𝒥 r) (lab r) (φ r y) (supp x) ≠ 0)
    (r₀ : ℕ)
    (hvan : ∀ x y, ip x y % q = r₀ % q → ∀ r ∈ R, youngSum (𝒥 r) (lab r) (φ r y) (supp x) = 0)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2))
    (hcard : ∀ r ∈ R, ((𝒥 r).card : ℝ) ≤ Real.exp (ε * k))
    (hosl : ∀ r ∈ R, ∀ (Y : Finset (Fin k)) (ψ : ι → (Fin c' → ℕ) → ZMod (pr r)),
      (∀ u : Finset (Fin k), (u ∩ Y).card % q = r₀ % q → youngSum (𝒥 r) (lab r) ψ u = 0) →
      ∀ x : Finset (Fin k), GenericH c (𝒥 r) (lab r) Y x → youngSum (𝒥 r) (lab r) ψ x = 0)
    (hk : 10 ^ 4 * (c : ℝ) ^ 2 * Real.log (12 * (c : ℝ) ^ 2 * R.card * 4 ^ (q - 1)) < k) :
    False := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  set E : ℝ := Real.exp (-(k / (10 ^ 4 * (c : ℝ) ^ 2))) with hEdef
  -- each cover is rarely nonzero
  have hrare : ∀ r ∈ R, ((univ.filter fun xy : BVec k × BVec k =>
      youngSum (𝒥 r) (lab r) (φ r xy.2) (supp xy.1) ≠ 0).card : ℝ) ≤
      12 * (c : ℝ) ^ 2 * E * 4 ^ k := by
    intro r hr
    have h2 := two_sided_gen q (pr r) c' k (𝒥 r) (lab r) (φ r) r₀ (GenericH c (𝒥 r) (lab r))
      (fun Y ψ hY x hx => hosl r hr Y ψ hY x hx) (fun x y hxy => hvan x y hxy r hr)
    have h3 := card_not_genericH k c (by omega) (𝒥 r) (lab r)
    have h4 : ((c : ℝ) * (𝒥 r).card) ^ 2 ≤ (c : ℝ) ^ 2 * Real.exp (2 * ε * k) := by
      rw [mul_pow, show 2 * ε * k = ε * k + ε * k by ring, Real.exp_add]
      have h0 : (0 : ℝ) ≤ (𝒥 r).card := Nat.cast_nonneg _
      have h1 := hcard r hr
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h5 : Real.exp (2 * ε * k) * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) ≤ E := by
      rw [← Real.exp_add, hEdef, Real.exp_le_exp]
      have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 2 * ε * k ≤ k / (10 ^ 4 * (c : ℝ) ^ 2) := by
        rw [div_eq_mul_one_div]
        nlinarith
      have e2 : (k : ℝ) / (5000 * (c : ℝ) ^ 2) = 2 * (k / (10 ^ 4 * (c : ℝ) ^ 2)) := by
        field_simp
        ring
      linarith
    have h4' : ((c : ℝ) * (𝒥 r).card) ^ 2 + 1 ≤ 2 * ((c : ℝ) ^ 2 * Real.exp (2 * ε * k)) := by
      have h1c : (1 : ℝ) ≤ (c : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hc)
      have h1e : (1 : ℝ) ≤ Real.exp (2 * ε * k) := Real.one_le_exp (by positivity)
      nlinarith
    calc ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 r) (lab r) (φ r xy.2) (supp xy.1) ≠ 0).card : ℝ)
        ≤ ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          ¬ GenericH c (𝒥 r) (lab r) YX.1 YX.2).card : ℝ) := by exact_mod_cast h2
      _ ≤ 6 * (((c : ℝ) * (𝒥 r).card) ^ 2 + 1) * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := h3
      _ ≤ 6 * (2 * ((c : ℝ) ^ 2 * Real.exp (2 * ε * k))) * Real.exp (-(k / (5000 * c ^ 2))) *
          4 ^ k := by gcongr
      _ = 12 * (c : ℝ) ^ 2 * (Real.exp (2 * ε * k) * Real.exp (-(k / (5000 * c ^ 2)))) * 4 ^ k := by
          ring
      _ ≤ 12 * (c : ℝ) ^ 2 * E * 4 ^ k := by gcongr
  -- the covering
  have hcover : (univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2) ⊆
      R.biUnion fun r => univ.filter fun xy : BVec k × BVec k =>
        youngSum (𝒥 r) (lab r) (φ r xy.2) (supp xy.1) ≠ 0 := by
    intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    obtain ⟨r, hr, hne⟩ := hcov xy.1 xy.2 hxy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨r, hr, hne⟩
  have hupper : ((univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2).card : ℝ) ≤
      R.card * (12 * (c : ℝ) ^ 2 * E * 4 ^ k) := by
    calc ((univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2).card : ℝ)
        ≤ ∑ r ∈ R, ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 r) (lab r) (φ r xy.2) (supp xy.1) ≠ 0).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ R, 12 * (c : ℝ) ^ 2 * E * 4 ^ k := Finset.sum_le_sum hrare
      _ = R.card * (12 * (c : ℝ) ^ 2 * E * 4 ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the density of the level set
  have hlower : (4 : ℝ) ^ k ≤
      ((univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2).card : ℝ) * 4 ^ (q - 1) := by
    have h4 : (4 : ℕ) ≤ 4 ^ (q - 1) := by
      calc (4 : ℕ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases hZ with hZ | hZ
    · have heq : (univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2) =
          univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q = 0 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hZ xy.1 xy.2
      rw [heq, card_ip_filter k q (fun n => n % q = 0)]
      exact_mod_cast density_zero k q hq hkq
    · have heq : (univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2) =
          univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q ≠ 0 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hZ xy.1 xy.2
      rw [heq, card_ip_filter k q (fun n => n % q ≠ 0)]
      have hk1 : 1 ≤ k := by omega
      have := density_ne_zero k q hq hk1
      have h' := Nat.mul_le_mul_left
        (univ.filter fun XY : Finset (Fin k) × Finset (Fin k) => (XY.1 ∩ XY.2).card % q ≠ 0).card h4
      exact_mod_cast this.trans h'
  -- contradiction
  set A : ℝ := 12 * (c : ℝ) ^ 2 * R.card * 4 ^ (q - 1) with hAdef
  have hcomb : (1 : ℝ) ≤ A * E := by
    have h4k : (0 : ℝ) < 4 ^ k := by positivity
    have := hlower.trans (mul_le_mul_of_nonneg_right hupper (by positivity))
    rw [hAdef]
    nlinarith
  have hApos : 0 < A := by
    rcases lt_or_ge 0 A with h | h
    · exact h
    · have hE0 : 0 < E := Real.exp_pos _
      nlinarith
  have hAE : A * E < 1 := by
    rw [hEdef, ← Real.exp_log hApos, ← Real.exp_add]
    have hpos : (0 : ℝ) < 10 ^ 4 * (c : ℝ) ^ 2 := by positivity
    have : Real.log A < k / (10 ^ 4 * (c : ℝ) ^ 2) := by
      rw [lt_div_iff₀ hpos]
      linarith
    calc Real.exp (Real.log A + -(k / (10 ^ 4 * (c : ℝ) ^ 2))) < Real.exp 0 :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  linarith


open Classical in
/-- The prime-power covers for headed gates. -/
theorem pp_coverH {m p : ℕ} (hp : p ∈ m.primeFactors) (a : Fin s → ℤ)
    (g : Fin s → BVec k → BVec k → Prop) {D c c' hd : ℕ} (hc : 1 ≤ c')
    (hY : GateYoungH g D c c' hd) (hD : p ^ m.factorization p - 1 ≤ D) :
    ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin c')
      (φ : BVec k → (Fin s →₀ ℕ) → (Fin c' → ℕ) → ZMod p),
      𝒥.card ≤ (s + 1) ^ D ∧ (∀ μ ∈ 𝒥, (headL c (lab μ)).card ≤ hd) ∧
      ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
        if ((p ^ m.factorization p : ℕ) : ℤ) ∣ ∑ j, a j * (if g j x y then (1 : ℤ) else 0)
        then 0 else 1 := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨P, hPd, hml, hcard, hev⟩ := pp_poly (p := p) (m.factorization p) a
  obtain ⟨lab, φ, hlab, hφ⟩ := poly_youngH g hc hY P hml (hPd.trans hD)
  refine ⟨P.support, lab, φ, hcard.trans (Nat.pow_le_pow_right (by omega) hD), hlab, fun x y => ?_⟩
  rw [hφ, hev, sum_zvec]

open Classical in
/-- **The lower bound from the covers, headed gates** (prime-power covers, `D ≥ D(m)`). -/
theorem circuit_boundH {q m c c' D k s hd : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hc : 1 ≤ c)
    (hc' : 1 ≤ c') (hD1 : 1 ≤ D) (hD : Dm m ≤ D)
    (g : Fin s → BVec k → BVec k → Prop) (hY : GateYoungH g D c c' hd)
    (a : Fin s → ℤ) (A : Set (ZMod m)) (hA : A = {0} ∨ A = {0}ᶜ)
    (hcomp : (∀ x y, modTop m A a (fun j => g j x y) ↔ IPq q x y) ∨
      (∀ x y, modTop m A a (fun j => g j x y) ↔ ¬ IPq q x y))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2))
    (hosl : ∀ p ∈ m.primeFactors, ∀ (𝒥 : Finset (Fin s →₀ ℕ))
      (lab : (Fin s →₀ ℕ) → Fin k → Fin c') (ψ : (Fin s →₀ ℕ) → (Fin c' → ℕ) → ZMod p),
      (𝒥.card : ℝ) ≤ Real.exp (ε * k) → (∀ μ ∈ 𝒥, (headL c (lab μ)).card ≤ hd) →
      ∀ (Y : Finset (Fin k)) (r : ℕ),
      (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab ψ u = 0) →
      ∀ x : Finset (Fin k), GenericH c 𝒥 lab Y x → youngSum 𝒥 lab ψ x = 0)
    (hkq : q - 1 ≤ k)
    (hk : 10 ^ 4 * (c : ℝ) ^ 2 * Real.log (12 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 4 ^ (q - 1)) < k) :
    Real.exp (ε * k / D) ≤ (s : ℝ) + 1 := by
  by_contra hlt
  push Not at hlt
  have hsD : ((s : ℝ) + 1) ^ D ≤ Real.exp (ε * k) := by
    calc ((s : ℝ) + 1) ^ D ≤ (Real.exp (ε * k / D)) ^ D :=
          pow_le_pow_left₀ (by positivity) hlt.le D
      _ = Real.exp (ε * k) := by
          rw [← Real.exp_nat_mul]
          congr 1
          have : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
          field_simp
  have hcardD : ∀ n : ℕ, n ≤ (s + 1) ^ D → (n : ℝ) ≤ Real.exp (ε * k) := by
    intro n hn
    calc (n : ℝ) ≤ (((s + 1) ^ D : ℕ) : ℝ) := by exact_mod_cast hn
      _ = ((s : ℝ) + 1) ^ D := by push_cast; ring
      _ ≤ Real.exp (ε * k) := hsD
  obtain ⟨r, hr, hZ⟩ := top_cases hq g a A hA hcomp
  set L : BVec k → BVec k → ℤ := fun x y => ∑ j, a j * (if g j x y then (1 : ℤ) else 0)
    with hLdef
  have hpf : 1 ≤ m.primeFactors.card := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩⟩
  have hpf' := card_primeFactors_le_m m
  have hlog : 10 ^ 4 * (c : ℝ) ^ 2 *
      Real.log (12 * (c : ℝ) ^ 2 * m.primeFactors.card * 4 ^ (q - 1)) < k := by
    refine lt_of_le_of_lt ?_ hk
    have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by
      have : (1 : ℝ) ≤ m.primeFactors.card := by exact_mod_cast hpf
      positivity)
    have : (m.primeFactors.card : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 : m.primeFactors.card ≤ m ^ 2 :=
        hpf'.trans ((Nat.sub_le m 1).trans (Nat.le_self_pow (by norm_num) m))
      exact_mod_cast h1
    gcongr
  have hcov : ∀ p : ℕ, ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin c')
      (φ : BVec k → (Fin s →₀ ℕ) → (Fin c' → ℕ) → ZMod p), p ∈ m.primeFactors →
      𝒥.card ≤ (s + 1) ^ D ∧ (∀ μ ∈ 𝒥, (headL c (lab μ)).card ≤ hd) ∧
      ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
        if ((p ^ m.factorization p : ℕ) : ℤ) ∣ ∑ j, a j * (if g j x y then (1 : ℤ) else 0)
        then 0 else 1 := by
    intro p
    by_cases hp : p ∈ m.primeFactors
    · obtain ⟨𝒥, lab, φ, h1, h2, h3⟩ := pp_coverH hp a g hc' hY ((primePow_le_Dm m p hp).trans hD)
      exact ⟨𝒥, lab, φ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun _ _ => ⟨0, by omega⟩, fun _ _ _ => 0, fun h => absurd h hp⟩
  choose 𝒥 lab φ hJ using hcov
  refine reduction_coreH hq hc hkq m.primeFactors (fun p => p) 𝒥 lab φ
    (fun x y => ¬ (m : ℤ) ∣ L x y) hZ ?_ r ?_ ε hε0 hε (fun p hp => hcardD _ (hJ p hp).1) ?_ hlog
  · intro x y hxy
    rw [int_dvd_iff_primePow m (by omega)] at hxy
    push Not at hxy
    obtain ⟨p, hp, hnd⟩ := hxy
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    refine ⟨p, hp, ?_⟩
    rw [(hJ p hp).2.2 x y, if_neg hnd]
    exact one_ne_zero
  · intro x y hxy p hp
    rw [(hJ p hp).2.2 x y, if_pos]
    exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)).trans (hr x y hxy)
  · intro p hp Y ψ hY x hx
    exact hosl p hp (𝒥 p) (lab p) ψ (hcardD _ (hJ p hp).1) (hJ p hp).2.1 Y r hY x hx

end MwHead

end EpRigidity
