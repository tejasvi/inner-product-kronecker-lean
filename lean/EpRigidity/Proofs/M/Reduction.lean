import EpRigidity.Proofs.M.Covering
import EpRigidity.Proofs.M.Chernoff

/-!
# Theorem M from the one-sided lemma (Lemma 3.16 and the proof of Theorem 3.3)

* `density_lower`: elementary lower bounds for the level sets of `⟨x,y⟩ mod q` (a deviation from the
  paper, which uses characters): `#{⟨x,y⟩ ≢ 0} ≥ 4^k/4` and `#{⟨x,y⟩ ≡ 0} ≥ 4^k/4^{q-1}`.
* `card_ne_zero_le_not_generic` (Lemma 3.16, counting form): a two-sided Young sum vanishing on a
  level set is nonzero only at non-generic pairs (via `OSL`).
* `M_thm_of_osl : OSL → M_thm`.
-/

open Finset

namespace EpRigidity

namespace ThmM

/-! ## Densities of the level sets -/

/-- If every `n` can be shifted into `P` by adding at most `|I|`, then `#{(X, Y) : P |X ∩ Y|}` is at
least `4^k / 4^{|I|}`. -/
theorem density_lower (k : ℕ) (I : Finset (Fin k)) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, ∃ c ≤ I.card, P (n + c)) :
    4 ^ k ≤ (univ.filter fun XY : Finset (Fin k) × Finset (Fin k) =>
      P (XY.1 ∩ XY.2).card).card * 4 ^ I.card := by
  classical
  choose cfun hcle hcP using hP
  have hS : ∀ n, ∃ S ⊆ I, S.card = cfun n := fun n => Finset.exists_subset_card_eq (hcle n)
  choose S hSI hScard using hS
  let f : Finset (Fin k) × Finset (Fin k) → Finset (Fin k) × Finset (Fin k) := fun AB =>
    (AB.1 ∪ S (AB.1 ∩ AB.2).card, AB.2 ∪ I)
  have hdom : ∀ AB ∈ (Iᶜ.powerset ×ˢ Iᶜ.powerset),
      f AB ∈ (univ.filter fun XY : Finset (Fin k) × Finset (Fin k) => P (XY.1 ∩ XY.2).card) := by
    intro AB hAB
    simp only [Finset.mem_product, Finset.mem_powerset] at hAB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    have hdisj : Disjoint (AB.1 ∩ AB.2) (S (AB.1 ∩ AB.2).card) :=
      Finset.disjoint_of_subset_left (Finset.inter_subset_left.trans hAB.1)
        (Finset.disjoint_of_subset_right (hSI _) disjoint_compl_left)
    have heq : (AB.1 ∪ S (AB.1 ∩ AB.2).card) ∩ (AB.2 ∪ I) =
        (AB.1 ∩ AB.2) ∪ S (AB.1 ∩ AB.2).card := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      have h1 : i ∈ AB.1 → i ∉ I := fun h => Finset.mem_compl.mp (hAB.1 h)
      have h3 : i ∈ S (AB.1 ∩ AB.2).card → i ∈ I := fun h => hSI (AB.1 ∩ AB.2).card h
      constructor
      · rintro ⟨ha | ha, hb | hb⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact absurd hb (h1 ha)
        · exact Or.inr ha
        · exact Or.inr ha
      · rintro (⟨ha, hb⟩ | ha)
        · exact ⟨Or.inl ha, Or.inl hb⟩
        · exact ⟨Or.inr ha, Or.inr (h3 ha)⟩
    rw [heq, Finset.card_union_of_disjoint hdisj, hScard]
    exact hcP _
  have hinj : Set.InjOn f (Iᶜ.powerset ×ˢ Iᶜ.powerset : Finset _) := by
    intro AB hAB AB' hAB' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset] at hAB hAB'
    simp only [f, Prod.mk.injEq] at h
    have e1 : AB.1 = (AB.1 ∪ S (AB.1 ∩ AB.2).card) ∩ Iᶜ := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      constructor
      · intro hi; exact ⟨Or.inl hi, Finset.mem_compl.mp (hAB.1 hi)⟩
      · rintro ⟨hi | hi, hni⟩
        · exact hi
        · exact absurd (hSI _ hi) hni
    have e1' : AB'.1 = (AB'.1 ∪ S (AB'.1 ∩ AB'.2).card) ∩ Iᶜ := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      constructor
      · intro hi; exact ⟨Or.inl hi, Finset.mem_compl.mp (hAB'.1 hi)⟩
      · rintro ⟨hi | hi, hni⟩
        · exact hi
        · exact absurd (hSI _ hi) hni
    have e2 : AB.2 = (AB.2 ∪ I) ∩ Iᶜ := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      constructor
      · intro hi; exact ⟨Or.inl hi, Finset.mem_compl.mp (hAB.2 hi)⟩
      · rintro ⟨hi | hi, hni⟩
        · exact hi
        · exact absurd hi hni
    have e2' : AB'.2 = (AB'.2 ∪ I) ∩ Iᶜ := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      constructor
      · intro hi; exact ⟨Or.inl hi, Finset.mem_compl.mp (hAB'.2 hi)⟩
      · rintro ⟨hi | hi, hni⟩
        · exact hi
        · exact absurd hi hni
    exact Prod.ext (by rw [e1, e1', h.1]) (by rw [e2, e2', h.2])
  have hle := Finset.card_le_card_of_injOn f hdom hinj
  have hcI : (Iᶜ.powerset ×ˢ Iᶜ.powerset).card = 2 ^ (k - I.card) * 2 ^ (k - I.card) := by
    rw [Finset.card_product, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]
  rw [hcI] at hle
  have hIk : I.card ≤ k := by
    have := Finset.card_le_univ I
    rwa [Fintype.card_fin] at this
  have e1 : 4 ^ k = 4 ^ (k - I.card) * 4 ^ I.card := by
    rw [← pow_add, Nat.sub_add_cancel hIk]
  have e2 : 4 ^ (k - I.card) = 2 ^ (k - I.card) * 2 ^ (k - I.card) := by
    rw [← mul_pow]
    norm_num
  calc 4 ^ k = 2 ^ (k - I.card) * 2 ^ (k - I.card) * 4 ^ I.card := by rw [e1, e2]
    _ ≤ _ := Nat.mul_le_mul_right _ hle

theorem density_ne_zero (k q : ℕ) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    4 ^ k ≤ (univ.filter fun XY : Finset (Fin k) × Finset (Fin k) =>
      (XY.1 ∩ XY.2).card % q ≠ 0).card * 4 := by
  have h := density_lower k {⟨0, by omega⟩} (fun n => n % q ≠ 0) (fun n => by
    by_cases hn : n % q = 0
    · refine ⟨1, by simp, ?_⟩
      intro h1
      have : (n + 1) % q = 1 % q := by rw [Nat.add_mod, hn, zero_add, Nat.mod_mod]
      rw [this, Nat.mod_eq_of_lt (by omega)] at h1
      exact one_ne_zero h1
    · exact ⟨0, Nat.zero_le _, by simpa using hn⟩)
  simpa using h

theorem density_zero (k q : ℕ) (hq : 2 ≤ q) (hk : q - 1 ≤ k) :
    4 ^ k ≤ (univ.filter fun XY : Finset (Fin k) × Finset (Fin k) =>
      (XY.1 ∩ XY.2).card % q = 0).card * 4 ^ (q - 1) := by
  obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin k)))
    (n := q - 1) (by rw [Finset.card_univ, Fintype.card_fin]; exact hk)
  have h := density_lower k I (fun n => n % q = 0) (fun n => by
    refine ⟨(q - n % q) % q, ?_, ?_⟩
    · rw [hI]
      have := Nat.mod_lt (q - n % q) (by omega : 0 < q)
      omega
    · rw [Nat.add_mod, Nat.mod_mod]
      have hlt := Nat.mod_lt n (by omega : 0 < q)
      by_cases h0 : n % q = 0
      · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.zero_mod]
      · rw [Nat.mod_eq_of_lt (by omega : q - n % q < q), Nat.add_sub_cancel' hlt.le, Nat.mod_self])
  rwa [hI] at h

/-! ## Level sets on `BVec` pairs -/

theorem card_ip_filter (k q : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun xy : BVec k × BVec k => P (ip xy.1 xy.2)).card =
      (univ.filter fun XY : Finset (Fin k) × Finset (Fin k) => P (XY.1 ∩ XY.2).card).card := by
  refine Finset.card_bij (fun xy _ => (supp xy.1, supp xy.2)) ?_ ?_ ?_
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    rwa [← ip_eq_card]
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((suppEquiv k).injective h.1) ((suppEquiv k).injective h.2)
  · intro XY hXY
    refine ⟨((suppEquiv k).symm XY.1, (suppEquiv k).symm XY.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hXY ⊢
      rw [ip_eq_card]
      have h1 : supp ((suppEquiv k).symm XY.1) = XY.1 := (suppEquiv k).apply_symm_apply XY.1
      have h2 : supp ((suppEquiv k).symm XY.2) = XY.2 := (suppEquiv k).apply_symm_apply XY.2
      rw [h1, h2]
      exact hXY
    · exact Prod.ext ((suppEquiv k).apply_symm_apply XY.1) ((suppEquiv k).apply_symm_apply XY.2)

/-! ## The two-sided lemma (Lemma 3.16), counting form -/

open scoped Classical in
theorem two_sided (q p c k : ℕ) {ι : Type} (𝒥 : Finset ι) (lab : ι → Fin k → Fin c)
    (φ : BVec k → ι → (Fin c → ℕ) → ZMod p) (r : ℕ)
    (hosl : ∀ (Y : Finset (Fin k)) (ψ : ι → (Fin c → ℕ) → ZMod p),
      (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab ψ u = 0) →
        ∀ x : Finset (Fin k), Generic 𝒥 lab Y x → youngSum 𝒥 lab ψ x = 0)
    (hvan : ∀ x y : BVec k, ip x y % q = r % q → youngSum 𝒥 lab (φ y) (supp x) = 0) :
    (univ.filter fun xy : BVec k × BVec k => youngSum 𝒥 lab (φ xy.2) (supp xy.1) ≠ 0).card ≤
      (univ.filter fun YX : Finset (Fin k) × Finset (Fin k) => ¬ Generic 𝒥 lab YX.1 YX.2).card := by
  refine Finset.card_le_card_of_injOn (fun xy => (supp xy.2, supp xy.1)) ?_ ?_
  · intro xy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.mem_filter] at hxy ⊢
    intro hgen
    apply hxy
    refine hosl (supp xy.2) (φ xy.2) (fun u hu => ?_) (supp xy.1) hgen
    have h1 : supp ((suppEquiv k).symm u) = u := (suppEquiv k).apply_symm_apply u
    have := hvan ((suppEquiv k).symm u) xy.2 (by rw [ip_eq_card, h1]; exact hu)
    rwa [h1] at this
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((suppEquiv k).injective h.2) ((suppEquiv k).injective h.1)

/-! ## The proof of Theorem 3.3 from the one-sided lemma -/

theorem Dm_pos (m : ℕ) (hm : 2 ≤ m) : 1 ≤ Dm m := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
  have h1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hpm
  have h2 : p ≤ p ^ m.factorization p := Nat.le_self_pow (by omega) p
  have h3 := primePow_le_Dm m p hmem
  have := hp.two_le
  omega

theorem primeFactors_card_pos (m : ℕ) (hm : 2 ≤ m) : 1 ≤ m.primeFactors.card := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩⟩

theorem two_eps_le (c q : ℕ) (hc : 1 ≤ c) (hq : 1 ≤ q) :
    2 * epsM c q ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2) := by
  unfold epsM C0
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc6 : (1 : ℝ) ≤ (c : ℝ) ^ 6 := one_le_pow₀ hc'
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (c : ℝ) ^ 8 = (c : ℝ) ^ 2 * (c : ℝ) ^ 6 := by ring
  rw [this]
  nlinarith [mul_le_mul hc6 hq' zero_le_one (by positivity)]

open scoped Classical in
/-- **Theorem M from the one-sided lemma.** -/
theorem M_thm_of_osl (hosl : OSL) : M_thm := by
  intro q m w hq hm hcop hw
  have hD1 := Dm_pos m hm
  have hc3 : 3 ≤ (2 * w + 1) ^ Dm m :=
    le_trans (by omega) (Nat.le_self_pow (by omega) (2 * w + 1))
  have hcop' : ∀ p ∈ m.primeFactors, ¬ p ∣ q := fun p hp hpq => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq' := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hcop
    exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hpq' (dvd_refl p) hpq)
  have hk0 : ∀ p ∈ m.primeFactors, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ι : Type) (𝒥 : Finset ι) (lab : ι → Fin k → Fin ((2 * w + 1) ^ Dm m))
        (φ : ι → (Fin ((2 * w + 1) ^ Dm m) → ℕ) → ZMod p),
        (𝒥.card : ℝ) ≤ Real.exp (epsM ((2 * w + 1) ^ Dm m) q * k) →
        ∀ (Y : Finset (Fin k)) (r : ℕ),
          (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab φ u = 0) →
          ∀ x : Finset (Fin k), Generic 𝒥 lab Y x → youngSum 𝒥 lab φ x = 0 :=
    fun p hp => hosl q p _ (Nat.prime_of_mem_primeFactors hp) hq (hcop' p hp) (by omega)
  choose! k0 hk0 using hk0
  set c : ℕ := (2 * w + 1) ^ Dm m with hcdef
  set D : ℕ := Dm m with hDdef
  set ε : ℝ := epsM c q with hεdef
  have hrm := primeFactors_card_pos m hm
  set A : ℝ := 6 * (c : ℝ) ^ 2 * m.primeFactors.card * 4 ^ (q - 1) with hAdef
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    have h2 : (1 : ℝ) ≤ m.primeFactors.card := by exact_mod_cast hrm
    have h3 : (1 : ℝ) ≤ 4 ^ (q - 1) := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := one_le_pow₀ h1
    rw [hAdef]
    nlinarith [mul_le_mul h4 h2 zero_le_one (by positivity),
      mul_le_mul (mul_le_mul h4 h2 zero_le_one (by positivity)) h3 zero_le_one (by positivity)]
  refine ⟨max (m.primeFactors.sup k0) (max (q - 1) (⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log A⌉₊ + 1)),
    fun k s hk hcomp => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨hkK, hkq, hklog⟩ := hk
  by_contra hlt
  push_neg at hlt
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hsD : ((s : ℝ) + 1) ^ D < Real.exp (ε * k) := by
    calc ((s : ℝ) + 1) ^ D < (Real.exp (ε * k / D)) ^ D :=
          pow_lt_pow_left₀ hlt (by positivity) (by omega)
      _ = Real.exp (ε * k) := by
          rw [← Real.exp_nat_mul]
          congr 1
          have : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
          field_simp
  obtain ⟨a, A', g, hA', hf⟩ := hcomp
  set L : BVec k → BVec k → ℤ := fun x y => ∑ j, a j * (if (g j).fires x y then (1 : ℤ) else 0)
    with hLdef
  have hmod : ∀ x y, modTop m A' a (fun j => (g j).fires x y) ↔ ((L x y : ℤ) : ZMod m) ∈ A' := by
    intro x y
    unfold modTop
    simp only [hLdef]
    push_cast
    rfl
  have hcast : ∀ x y, ((L x y : ℤ) : ZMod m) = 0 ↔ (m : ℤ) ∣ L x y := fun x y =>
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have hcase : ∃ r : ℕ, (∀ x y, ip x y % q = r % q → (m : ℤ) ∣ L x y) ∧
      ((∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q = 0) ∨
        (∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q ≠ 0)) := by
    rcases hA' with hA0 | hA0 <;> rcases hf with hf | hf
    · -- `A = {0}`, `IP_q`
      have e : ∀ x y, (m : ℤ) ∣ L x y ↔ ip x y % q = 0 := fun x y => by
        rw [← hcast, ← Set.mem_singleton_iff, ← hA0, ← hmod, hf]
        rfl
      refine ⟨0, fun x y h => (e x y).mpr (by simpa using h), Or.inr fun x y => ?_⟩
      rw [e]
    · -- `A = {0}`, `¬IP_q`
      have e : ∀ x y, (m : ℤ) ∣ L x y ↔ ip x y % q ≠ 0 := fun x y => by
        rw [← hcast, ← Set.mem_singleton_iff, ← hA0, ← hmod, hf]
        rfl
      refine ⟨1, fun x y h => (e x y).mpr (by rw [h, h1q]; exact one_ne_zero),
        Or.inl fun x y => ?_⟩
      rw [e, not_not]
    · -- `A = {0}ᶜ`, `IP_q`
      have e : ∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q = 0 := fun x y => by
        rw [← hcast, ← Set.mem_singleton_iff, ← Set.mem_compl_iff, ← hA0, ← hmod, hf]
        rfl
      refine ⟨1, fun x y h => ?_, Or.inl e⟩
      by_contra hn
      have := (e x y).mp hn
      rw [h, h1q] at this
      exact one_ne_zero this
    · -- `A = {0}ᶜ`, `¬IP_q`
      have e : ∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q ≠ 0 := fun x y => by
        rw [← hcast, ← Set.mem_singleton_iff, ← Set.mem_compl_iff, ← hA0, ← hmod, hf]
        rfl
      refine ⟨0, fun x y h => ?_, Or.inr e⟩
      by_contra hn
      exact (e x y).mp hn (by simpa using h)
  obtain ⟨r, hr, hZ⟩ := hcase
  -- the covers
  haveI : NeZero c := ⟨by omega⟩
  have hcov := fun p (hp : p ∈ m.primeFactors) => cover (m := m) a g p hp
  choose! 𝒥 lab φ hcard hval using hcov
  -- each cover is rarely nonzero
  set E : ℝ := Real.exp (-(k / (10 ^ 4 * (c : ℝ) ^ 2))) with hEdef
  have hrare : ∀ p ∈ m.primeFactors,
      ((univ.filter fun xy : BVec k × BVec k =>
        youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ) ≤
        6 * (c : ℝ) ^ 2 * E * 4 ^ k := by
    intro p hp
    have hcardR : ((𝒥 p).card : ℝ) ≤ Real.exp (ε * k) :=
      le_trans (by exact_mod_cast hcard p hp) hsD.le
    have h2 := two_sided q p c k (𝒥 p) (lab p) (φ p) r
      (fun Y ψ hY x hx => hk0 p hp k ((Finset.le_sup hp).trans hkK) _ (𝒥 p) (lab p) ψ hcardR Y r
        hY x hx)
      (fun x y hxy => by
        rw [hval p hp x y, if_pos]
        exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)).trans (hr x y hxy))
    have h3 := card_not_generic k c (by omega) (𝒥 p) (lab p)
    have h4 : ((c : ℝ) * (𝒥 p).card) ^ 2 ≤ (c : ℝ) ^ 2 * Real.exp (2 * ε * k) := by
      rw [mul_pow, show 2 * ε * k = ε * k + ε * k by ring, Real.exp_add]
      have h0 : (0 : ℝ) ≤ (𝒥 p).card := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h5 : Real.exp (2 * ε * k) * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) ≤ E := by
      rw [← Real.exp_add, hEdef, Real.exp_le_exp]
      have h2e := two_eps_le c q (by omega) (by omega)
      have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 2 * ε * k ≤ k / (10 ^ 4 * (c : ℝ) ^ 2) := by
        rw [hεdef, div_eq_mul_one_div]
        nlinarith
      have e2 : (k : ℝ) / (5000 * (c : ℝ) ^ 2) = 2 * (k / (10 ^ 4 * (c : ℝ) ^ 2)) := by
        field_simp
        ring
      linarith
    calc ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ)
        ≤ ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          ¬ Generic (𝒥 p) (lab p) YX.1 YX.2).card : ℝ) := by exact_mod_cast h2
      _ ≤ 6 * ((c : ℝ) * (𝒥 p).card) ^ 2 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := h3
      _ ≤ 6 * ((c : ℝ) ^ 2 * Real.exp (2 * ε * k)) * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := by
          gcongr
      _ = 6 * (c : ℝ) ^ 2 * (Real.exp (2 * ε * k) * Real.exp (-(k / (5000 * c ^ 2)))) * 4 ^ k := by
          ring
      _ ≤ 6 * (c : ℝ) ^ 2 * E * 4 ^ k := by gcongr
  -- the set where the top sum is nonzero mod `m` is covered by the supports
  have hcover : (univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2) ⊆
      m.primeFactors.biUnion fun p => univ.filter fun xy : BVec k × BVec k =>
        youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0 := by
    intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    rw [int_dvd_iff_primePow m (by omega)] at hxy
    push_neg at hxy
    obtain ⟨p, hp, hnd⟩ := hxy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨p, hp, ?_⟩
    haveI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [hval p hp, if_neg hnd]
    exact one_ne_zero
  have hupper : ((univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2).card : ℝ) ≤
      m.primeFactors.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ k) := by
    calc ((univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2).card : ℝ)
        ≤ ∑ p ∈ m.primeFactors, ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ m.primeFactors, 6 * (c : ℝ) ^ 2 * E * 4 ^ k := Finset.sum_le_sum hrare
      _ = m.primeFactors.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- the set has constant density
  have hlower : (4 : ℝ) ^ k ≤
      ((univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2).card : ℝ) * 4 ^ (q - 1) := by
    have h4 : (4 : ℕ) ≤ 4 ^ (q - 1) := by
      calc (4 : ℕ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases hZ with hZ | hZ
    · have heq : (univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2) =
          univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q = 0 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hZ xy.1 xy.2
      rw [heq, card_ip_filter k q (fun n => n % q = 0)]
      exact_mod_cast density_zero k q hq hkq
    · have heq : (univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2) =
          univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q ≠ 0 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hZ xy.1 xy.2
      rw [heq, card_ip_filter k q (fun n => n % q ≠ 0)]
      have := density_ne_zero k q hq (by omega)
      have h' := Nat.mul_le_mul_left
        (univ.filter fun XY : Finset (Fin k) × Finset (Fin k) => (XY.1 ∩ XY.2).card % q ≠ 0).card h4
      exact_mod_cast this.trans h'
  -- contradiction with the choice of `k₁`
  have hcomb : (1 : ℝ) ≤ A * E := by
    have h4k : (0 : ℝ) < 4 ^ k := by positivity
    have := hlower.trans (mul_le_mul_of_nonneg_right hupper (by positivity))
    rw [hAdef]
    nlinarith
  have hlogk : 10 ^ 4 * (c : ℝ) ^ 2 * Real.log A < k := by
    have := Nat.le_ceil (10 ^ 4 * (c : ℝ) ^ 2 * Real.log A)
    have hk' : ((⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log A⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hklog
    push_cast at hk'
    linarith
  have hAE : A * E < 1 := by
    rw [hEdef, ← Real.exp_log (by linarith : (0 : ℝ) < A), ← Real.exp_add]
    have hpos : (0 : ℝ) < 10 ^ 4 * (c : ℝ) ^ 2 := by positivity
    have : Real.log A < k / (10 ^ 4 * (c : ℝ) ^ 2) := by
      rw [lt_div_iff₀ hpos]
      linarith
    calc Real.exp (Real.log A + -(k / (10 ^ 4 * (c : ℝ) ^ 2))) < Real.exp 0 :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  linarith

end ThmM

end EpRigidity
