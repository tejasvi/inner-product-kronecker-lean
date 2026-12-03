import EpRigidity.Proofs.V4.HeadsBasic
import EpRigidity.Proofs.V4.FrameReduction
import EpRigidity.Proofs.V4.MwOSL

/-!
# The random restriction of Theorem 7.22

* Levels under `μ_{T,out}`: `⟨x, y⟩` is the outside part plus `⟨x_T, y_T⟩`, so every level has
  `μ_{T,out}`-mass at least `1/q − λ_q^{|T|} ≥ 1/(2q)` for `|T| ≥ g₁(q)`; hence
  `μ(P | L_b) ≤ 2q μ(P)`.
* The random set `T` contains each coordinate independently with probability `ρ`; its law is
  `π(T) = ρ^{|T|}(1 − ρ)^{k−|T|}`, and `∑_T π(T) ∏_{i∈T} φ_i = ∏_i (ρφ_i + 1 − ρ)`. Consequences:
  `Pr[S ⊆ T] = ρ^{|S|}`; `Pr[H ∩ T ≠ ∅] ≤ |H|ρ`; `Pr[|U ∩ T| ≥ 2] ≤ |U|²ρ²/2`;
  Chernoff's bound `Pr[|T| ∉ [t/2, 2t]] ≤ 2e^{−t/12}` for `kρ = t`; and Bernstein's bound for
  typicality: if `z_i ≤ 2τ²Z` with `Z = ∑ z_i`, then `∑_{i∈T} z_i ∉ [ρZ/2, 2ρZ]` with probability
  at most `e^{−ρ/(8τ²)} + e^{−ρ/(16τ²)} ≤ 2e^{−ρ/(19τ²)}` (exponential moments with
  `e^x ≤ 1 + x + x²` for `|x| ≤ 1` and `e^{−x} ≤ 1 − x + x²/2` for `x ≥ 0`, at `λ = 1/(4τ²Z)`).
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

/-! ## Levels under `μ_{T,out}` -/

theorem sum_T_reindex_nat (T : Finset (Fin k)) (f : Fin k → ℕ) :
    ∑ i ∈ T, f i = ∑ j : Fin T.card, f (T.equivFin.symm j) := by
  rw [← Finset.sum_coe_sort T f]
  exact (Equiv.sum_comp T.equivFin.symm (fun i : T => f i)).symm

theorem ip_ext (T : Finset (Fin k)) (x₀ y₀ : BVec k) (a b : BVec T.card) :
    ip (ext T x₀ a) (ext T y₀ b) = (∑ i ∈ univ \ T, (x₀ i : ℕ) * (y₀ i : ℕ)) + ip a b := by
  unfold ip
  rw [← Finset.sum_sdiff (subset_univ T)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hiT : i ∉ T := (mem_sdiff.mp hi).2
    rw [ext_out T x₀ a hiT, ext_out T y₀ b hiT]
  · rw [sum_T_reindex_nat T (fun i => ((ext T x₀ a i : Fin 2) : ℕ) * ((ext T y₀ b i : Fin 2) : ℕ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ext_symm, ext_symm]

/-- Every level has `μ_{T,out}`-mass at least `1/q − λ_q^{|T|}`. -/
theorem card_level_restricted {q : ℕ} (hq : 2 ≤ q) (T : Finset (Fin k)) (x₀ y₀ : BVec k)
    (b : ZMod q) :
    (4 : ℝ) ^ T.card * (1 / q - lamQ q ^ T.card) ≤
      ((univ.filter fun z : BVec k × BVec k =>
        agreeOut T x₀ y₀ z.1 z.2 ∧ OnLevel q b z.1 z.2).card : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨c, hcz⟩ : ∃ c : ℕ, (c : ZMod q) =
      ((∑ i ∈ univ \ T, (x₀ i : ℕ) * (y₀ i : ℕ) : ℕ) : ZMod q) - b :=
    ⟨_, ZMod.natCast_zmod_val _⟩
  have h1 := FrameReduction.card_level_ge (k := T.card) hq c
  rw [card_agree_filter]
  refine h1.trans (le_of_eq ?_)
  congr 2
  ext z
  simp only [mem_filter, mem_univ, true_and, OnLevel, ip_ext]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add, hcz]
  constructor <;> intro h <;> linear_combination h

theorem exists_level_threshold {q : ℕ} (hq : 2 ≤ q) :
    ∃ g₁ : ℕ, ∀ n, g₁ ≤ n → lamQ q ^ n ≤ 1 / (2 * q) := by
  have hl1 := MwOSL.lamQ_lt_one hq
  have hl0 : 0 ≤ lamQ q := by unfold lamQ; positivity
  have hq0 : (0 : ℝ) < 1 / (2 * q) := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  obtain ⟨g₁, hg⟩ := exists_pow_lt_of_lt_one hq0 hl1
  exact ⟨g₁, fun n hn => (pow_le_pow_of_le_one hl0 hl1.le hn).trans hg.le⟩

/-- `μ(P | L_b) ≤ 2q μ(P)` once every level has mass at least `1/(2q)`. -/
theorem muGLevel_le {q : ℕ} (hq : 2 ≤ q) {T : Finset (Fin k)} (hT : lamQ q ^ T.card ≤ 1 / (2 * q))
    (x₀ y₀ : BVec k) (b : ZMod q) (P : BVec k → BVec k → Prop) :
    muGLevel q b T x₀ y₀ P ≤ 2 * q * muG T x₀ y₀ P := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlev := card_level_restricted hq T x₀ y₀ b
  have h4 : (0 : ℝ) < 4 ^ T.card := by positivity
  have hden : (4 : ℝ) ^ T.card / (2 * q) ≤
      ((univ.filter fun z : BVec k × BVec k =>
        agreeOut T x₀ y₀ z.1 z.2 ∧ OnLevel q b z.1 z.2).card : ℝ) := by
    refine le_trans ?_ hlev
    have : 1 / (2 * q) ≤ 1 / q - lamQ q ^ T.card := by
      have e : (1 : ℝ) / q = 2 * (1 / (2 * q)) := by field_simp
      linarith
    calc (4 : ℝ) ^ T.card / (2 * q) = 4 ^ T.card * (1 / (2 * q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this h4.le
  have hdpos : (0 : ℝ) < 4 ^ T.card / (2 * q) := by positivity
  unfold muGLevel muG
  have hnum : ((univ.filter fun z : BVec k × BVec k =>
      agreeOut T x₀ y₀ z.1 z.2 ∧ OnLevel q b z.1 z.2 ∧ P z.1 z.2).card : ℝ) ≤
      ((univ.filter fun z : BVec k × BVec k => agreeOut T x₀ y₀ z.1 z.2 ∧ P z.1 z.2).card : ℝ) := by
    exact_mod_cast card_le_card fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨hz.1, hz.2.2⟩
  calc ((univ.filter fun z : BVec k × BVec k =>
        agreeOut T x₀ y₀ z.1 z.2 ∧ OnLevel q b z.1 z.2 ∧ P z.1 z.2).card : ℝ) /
        ((univ.filter fun z : BVec k × BVec k =>
          agreeOut T x₀ y₀ z.1 z.2 ∧ OnLevel q b z.1 z.2).card : ℝ)
      ≤ ((univ.filter fun z : BVec k × BVec k => agreeOut T x₀ y₀ z.1 z.2 ∧ P z.1 z.2).card : ℝ) /
          (4 ^ T.card / (2 * q)) :=
        div_le_div₀ (Nat.cast_nonneg _) hnum hdpos hden
    _ = 2 * q * (((univ.filter fun z : BVec k × BVec k =>
          agreeOut T x₀ y₀ z.1 z.2 ∧ P z.1 z.2).card : ℝ) / 4 ^ T.card) := by
        field_simp

/-! ## The law of the random set -/

/-- `π(T) = ρ^{|T|}(1 − ρ)^{k−|T|}`. -/
noncomputable def piT (ρ : ℝ) (T : Finset (Fin k)) : ℝ :=
  (∏ _i ∈ T, ρ) * ∏ _i ∈ univ \ T, (1 - ρ)

/-- `𝔼_T f`. -/
noncomputable def ET (ρ : ℝ) (f : Finset (Fin k) → ℝ) : ℝ := ∑ T, piT ρ T * f T

/-- `Pr_T[P]`. -/
noncomputable def prT (ρ : ℝ) (P : Finset (Fin k) → Prop) : ℝ :=
  ET ρ fun T => if P T then 1 else 0

theorem piT_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (T : Finset (Fin k)) : 0 ≤ piT ρ T := by
  unfold piT
  have : 0 ≤ 1 - ρ := by linarith
  positivity

theorem sum_prod_add (f g : Fin k → ℝ) :
    ∑ T : Finset (Fin k), (∏ i ∈ T, f i) * ∏ i ∈ univ \ T, g i = ∏ i, (f i + g i) := by
  rw [Finset.prod_add, Finset.powerset_univ]

/-- The exponential-moment identity. -/
theorem ET_prod (ρ : ℝ) (φ : Fin k → ℝ) :
    ET ρ (fun T => ∏ i ∈ T, φ i) = ∏ i, (ρ * φ i + (1 - ρ)) := by
  unfold ET piT
  rw [← sum_prod_add (fun i => ρ * φ i) (fun _ => 1 - ρ)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem sum_piT (ρ : ℝ) : ∑ T : Finset (Fin k), piT ρ T = 1 := by
  have h := ET_prod (k := k) ρ (fun _ => 1)
  simp only [Finset.prod_const_one, mul_one, ET] at h
  rw [h]
  simp

theorem ET_mono {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {f g : Finset (Fin k) → ℝ}
    (hfg : ∀ T, f T ≤ g T) : ET ρ f ≤ ET ρ g :=
  Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hfg T) (piT_nonneg h0 h1 T)

theorem ET_add (ρ : ℝ) (f g : Finset (Fin k) → ℝ) : ET ρ (fun T => f T + g T) = ET ρ f + ET ρ g := by
  unfold ET
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun T _ => by ring

theorem ET_const_mul (ρ a : ℝ) (f : Finset (Fin k) → ℝ) : ET ρ (fun T => a * f T) = a * ET ρ f := by
  unfold ET
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

theorem ET_const (ρ a : ℝ) : ET ρ (fun _ : Finset (Fin k) => a) = a := by
  unfold ET
  rw [← Finset.sum_mul, sum_piT, one_mul]

theorem ET_sum {ι : Type*} (s : Finset ι) (ρ : ℝ) (f : ι → Finset (Fin k) → ℝ) :
    ET ρ (fun T => ∑ i ∈ s, f i T) = ∑ i ∈ s, ET ρ (f i) := by
  unfold ET
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem prT_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (P : Finset (Fin k) → Prop) :
    0 ≤ prT ρ P := by
  unfold prT ET
  exact Finset.sum_nonneg fun T _ => mul_nonneg (piT_nonneg h0 h1 T)
    (by dsimp only; split_ifs <;> norm_num)

theorem prT_le_ET {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (P : Finset (Fin k) → Prop)
    (f : Finset (Fin k) → ℝ) (hf0 : ∀ T, 0 ≤ f T) (hf : ∀ T, P T → 1 ≤ f T) :
    prT ρ P ≤ ET ρ f := by
  unfold prT
  refine ET_mono h0 h1 fun T => ?_
  split_ifs with h
  · exact hf T h
  · exact hf0 T

theorem prT_mono {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {P Q : Finset (Fin k) → Prop}
    (h : ∀ T, P T → Q T) : prT ρ P ≤ prT ρ Q := by
  refine prT_le_ET h0 h1 P _ (fun T => by split_ifs <;> norm_num) fun T hP => ?_
  rw [if_pos (h T hP)]

theorem prT_or_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (P Q : Finset (Fin k) → Prop) :
    prT ρ (fun T => P T ∨ Q T) ≤ prT ρ P + prT ρ Q := by
  unfold prT
  rw [← ET_add]
  refine ET_mono h0 h1 fun T => ?_
  by_cases hP : P T <;> by_cases hQ : Q T <;> simp [hP, hQ]

theorem ET_ite_eq (ρ : ℝ) (P : Finset (Fin k) → Prop) [DecidablePred P] :
    ET ρ (fun T => if P T then 1 else 0) = prT ρ P := by
  unfold prT
  congr 1
  funext T
  by_cases h : P T <;> simp [h]

/-- `Pr[S ⊆ T] = ρ^{|S|}`. -/
theorem prT_subset (ρ : ℝ) (S : Finset (Fin k)) : prT ρ (fun T => S ⊆ T) = ρ ^ S.card := by
  rw [← ET_ite_eq]
  unfold ET piT
  have h := sum_prod_add (k := k) (fun _ => ρ) (fun i => if i ∈ S then 0 else 1 - ρ)
  have e1 : ∀ T : Finset (Fin k), (∏ _i ∈ T, ρ) * (∏ i ∈ univ \ T, (if i ∈ S then 0 else 1 - ρ)) =
      (∏ _i ∈ T, ρ) * (∏ _i ∈ univ \ T, (1 - ρ)) * (if S ⊆ T then 1 else 0) := by
    intro T
    by_cases hST : S ⊆ T
    · rw [if_pos hST, mul_one]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have : i ∉ S := fun h' => (mem_sdiff.mp hi).2 (hST h')
      rw [if_neg this]
    · rw [if_neg hST, mul_zero]
      obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hST
      rw [Finset.prod_eq_zero (f := fun i => if i ∈ S then (0 : ℝ) else 1 - ρ)
        (mem_sdiff.mpr ⟨mem_univ i, hiT⟩) (by simp [hiS]), mul_zero]
  simp only [e1] at h
  rw [h]
  have e2 : ∀ i : Fin k, ρ + (if i ∈ S then 0 else 1 - ρ) = if i ∈ S then ρ else 1 := by
    intro i
    split_ifs <;> ring
  simp only [e2]
  simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- The union bound `Pr[H ∩ T ≠ ∅] ≤ |H|ρ`. -/
theorem prT_inter_nonempty {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (H : Finset (Fin k)) :
    prT ρ (fun T => (H ∩ T).Nonempty) ≤ H.card * ρ := by
  have hb : ∀ T : Finset (Fin k), (H ∩ T).Nonempty →
      1 ≤ ∑ i ∈ H, (if ({i} : Finset (Fin k)) ⊆ T then (1 : ℝ) else 0) := by
    intro T hne
    obtain ⟨i, hi⟩ := hne
    have hiH := (mem_inter.mp hi).1
    have hiT := (mem_inter.mp hi).2
    calc (1 : ℝ) = if ({i} : Finset (Fin k)) ⊆ T then 1 else 0 := by
          rw [if_pos (singleton_subset_iff.mpr hiT)]
      _ ≤ _ := Finset.single_le_sum (f := fun j => if ({j} : Finset (Fin k)) ⊆ T then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hiH
  calc prT ρ (fun T => (H ∩ T).Nonempty)
      ≤ ET ρ (fun T => ∑ i ∈ H, (if ({i} : Finset (Fin k)) ⊆ T then (1 : ℝ) else 0)) :=
        prT_le_ET h0 h1 _ _ (fun T => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num) hb
    _ = ∑ i ∈ H, ET ρ (fun T => if ({i} : Finset (Fin k)) ⊆ T then (1 : ℝ) else 0) :=
        ET_sum H ρ (fun i T => if ({i} : Finset (Fin k)) ⊆ T then (1 : ℝ) else 0)
    _ = H.card * ρ := by
        simp only [ET_ite_eq, prT_subset, card_singleton, pow_one, Finset.sum_const, nsmul_eq_mul]

/-- `Pr[|U ∩ T| ≥ 2] ≤ |U|²ρ²/2`. -/
theorem prT_two {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (U : Finset (Fin k)) :
    prT ρ (fun T => 2 ≤ (U ∩ T).card) ≤ (U.card : ℝ) ^ 2 * ρ ^ 2 / 2 := by
  have hb : ∀ T : Finset (Fin k), 2 ≤ (U ∩ T).card →
      1 ≤ (1 / 2) * ∑ p ∈ U.offDiag, (if ({p.1, p.2} : Finset (Fin k)) ⊆ T then (1 : ℝ) else 0) := by
    intro T h2
    have hcount : ∑ p ∈ U.offDiag, (if ({p.1, p.2} : Finset (Fin k)) ⊆ T then (1 : ℝ) else 0) =
        ((U ∩ T).offDiag.card : ℝ) := by
      rw [Finset.sum_boole]
      congr 2
      ext p
      simp only [mem_filter, mem_offDiag, mem_inter, insert_subset_iff, singleton_subset_iff]
      tauto
    rw [hcount, Finset.offDiag_card]
    have h3 : 2 * 1 ≤ (U ∩ T).card * ((U ∩ T).card - 1) := Nat.mul_le_mul h2 (by omega)
    have h4 : (U ∩ T).card * ((U ∩ T).card - 1) = (U ∩ T).card * (U ∩ T).card - (U ∩ T).card := by
      rw [Nat.mul_sub_one]
    have : (2 : ℝ) ≤ (((U ∩ T).card * (U ∩ T).card - (U ∩ T).card : ℕ) : ℝ) := by
      rw [← h4]
      exact_mod_cast h3
    linarith
  calc prT ρ (fun T => 2 ≤ (U ∩ T).card)
      ≤ ET ρ (fun T => (1 / 2) * ∑ p ∈ U.offDiag,
          (if ({p.1, p.2} : Finset (Fin k)) ⊆ T then (1 : ℝ) else 0)) :=
        prT_le_ET h0 h1 _ _ (fun T => by
          have : 0 ≤ ∑ p ∈ U.offDiag, (if ({p.1, p.2} : Finset (Fin k)) ⊆ T then (1 : ℝ) else 0) :=
            Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
          positivity) hb
    _ = (1 / 2) * ∑ p ∈ U.offDiag, prT ρ (fun T => ({p.1, p.2} : Finset (Fin k)) ⊆ T) := by
        rw [ET_const_mul, ET_sum]
        simp only [ET_ite_eq]
    _ = (1 / 2) * (U.offDiag.card * ρ ^ 2) := by
        congr 1
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [prT_subset]
        have hne : p.1 ≠ p.2 := (mem_offDiag.mp hp).2.2
        rw [card_insert_of_notMem (by simpa using hne), card_singleton]
    _ ≤ (U.card : ℝ) ^ 2 * ρ ^ 2 / 2 := by
        have : (U.offDiag.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
          rw [Finset.offDiag_card]
          have : U.card * U.card - U.card ≤ U.card ^ 2 := by rw [sq]; omega
          exact_mod_cast this
        nlinarith [sq_nonneg ρ]

/-- Markov's inequality for exponential moments. -/
theorem prT_exp_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : Finset (Fin k) → ℝ) (a s : ℝ)
    (hs : 0 ≤ s) :
    prT ρ (fun T => a ≤ f T) * Real.exp (s * a) ≤ ET ρ (fun T => Real.exp (s * f T)) := by
  unfold prT
  rw [mul_comm, ← ET_const_mul]
  refine ET_mono h0 h1 fun T => ?_
  split_ifs with h
  · rw [mul_one]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs)
  · rw [mul_zero]
    exact (Real.exp_pos _).le

/-- `ρ e^y + 1 − ρ ≤ e^{ρ B}` when `e^y − 1 ≤ B`. -/
theorem factor_le {ρ y B : ℝ} (h0 : 0 ≤ ρ) (hB : Real.exp y - 1 ≤ B) :
    ρ * Real.exp y + (1 - ρ) ≤ Real.exp (ρ * B) := by
  have := Real.add_one_le_exp (ρ * B)
  have : ρ * (Real.exp y - 1) ≤ ρ * B := mul_le_mul_of_nonneg_left hB h0
  nlinarith

theorem factor_nonneg {ρ y : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : 0 ≤ ρ * Real.exp y + (1 - ρ) := by
  have := Real.exp_pos y
  nlinarith

theorem prod_factor_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (y B : Fin k → ℝ)
    (hB : ∀ i, Real.exp (y i) - 1 ≤ B i) :
    ∏ i, (ρ * Real.exp (y i) + (1 - ρ)) ≤ Real.exp (ρ * ∑ i, B i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => factor_nonneg h0 h1) (fun i _ => factor_le h0 (hB i))

/-! ## Chernoff's bound for `|T|` -/

theorem ET_exp_card {ρ : ℝ} (s : ℝ) :
    ET ρ (fun T : Finset (Fin k) => Real.exp (s * T.card)) = ∏ _i : Fin k, (ρ * Real.exp s + (1 - ρ)) := by
  rw [← ET_prod]
  congr 1
  funext T
  rw [Finset.prod_const, ← Real.exp_nat_mul]
  ring_nf

theorem prT_card_bad {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hkt : (k : ℝ) * ρ = t) :
    prT ρ (fun T : Finset (Fin k) => ¬ (t / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * t)) ≤
      2 * Real.exp (-(t / 12)) := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlog0 : 0 ≤ Real.log 2 := by linarith
  -- upper tail
  have hup : prT ρ (fun T : Finset (Fin k) => 2 * t ≤ (T.card : ℝ)) ≤ Real.exp (-(t / 12)) := by
    have h := prT_exp_le h0 h1 (fun T : Finset (Fin k) => (T.card : ℝ)) (2 * t) (Real.log 2) hlog0
    rw [ET_exp_card, Real.exp_log (by norm_num)] at h
    have hfac : ∏ _i : Fin k, (ρ * 2 + (1 - ρ)) ≤ Real.exp t := by
      rw [Finset.prod_const, card_univ, Fintype.card_fin, ← hkt]
      have : ρ * 2 + (1 - ρ) ≤ Real.exp ρ := by
        have := Real.add_one_le_exp ρ
        linarith
      calc (ρ * 2 + (1 - ρ)) ^ k ≤ Real.exp ρ ^ k := pow_le_pow_left₀ (by linarith) this k
        _ = Real.exp (k * ρ) := by rw [← Real.exp_nat_mul]
    have hpos : 0 < Real.exp (Real.log 2 * (2 * t)) := Real.exp_pos _
    have h2 : prT ρ (fun T : Finset (Fin k) => 2 * t ≤ (T.card : ℝ)) ≤
        Real.exp t / Real.exp (Real.log 2 * (2 * t)) := by
      rw [le_div_iff₀ hpos]
      linarith
    refine h2.trans ?_
    rw [← Real.exp_sub, Real.exp_le_exp]
    have ht0 : 0 ≤ t := by rw [← hkt]; positivity
    nlinarith
  -- lower tail
  have hlo : prT ρ (fun T : Finset (Fin k) => -(t / 2) ≤ -(T.card : ℝ)) ≤ Real.exp (-(t / 12)) := by
    have h := prT_exp_le h0 h1 (fun T : Finset (Fin k) => -(T.card : ℝ)) (-(t / 2)) (Real.log 2)
      hlog0
    have e : ∀ T : Finset (Fin k), Real.exp (Real.log 2 * -(T.card : ℝ)) =
        Real.exp (-(Real.log 2) * T.card) := fun T => by ring_nf
    simp only [e] at h
    rw [ET_exp_card, Real.exp_neg, Real.exp_log (by norm_num)] at h
    have hfac : ∏ _i : Fin k, (ρ * 2⁻¹ + (1 - ρ)) ≤ Real.exp (-(t / 2)) := by
      rw [Finset.prod_const, card_univ, Fintype.card_fin, ← hkt]
      have : ρ * 2⁻¹ + (1 - ρ) ≤ Real.exp (-(ρ / 2)) := by
        have := Real.add_one_le_exp (-(ρ / 2))
        linarith
      calc (ρ * 2⁻¹ + (1 - ρ)) ^ k ≤ Real.exp (-(ρ / 2)) ^ k :=
            pow_le_pow_left₀ (by linarith) this k
        _ = Real.exp (-(k * ρ / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hpos : 0 < Real.exp (Real.log 2 * -(t / 2)) := Real.exp_pos _
    have h2 : prT ρ (fun T : Finset (Fin k) => -(t / 2) ≤ -(T.card : ℝ)) ≤
        Real.exp (-(t / 2)) / Real.exp (Real.log 2 * -(t / 2)) := by
      rw [le_div_iff₀ hpos]
      linarith
    refine h2.trans ?_
    rw [← Real.exp_sub, Real.exp_le_exp]
    have ht0 : 0 ≤ t := by rw [← hkt]; positivity
    nlinarith
  calc prT ρ (fun T : Finset (Fin k) => ¬ (t / 2 ≤ T.card ∧ (T.card : ℝ) ≤ 2 * t))
      ≤ prT ρ (fun T : Finset (Fin k) => -(t / 2) ≤ -(T.card : ℝ) ∨ 2 * t ≤ (T.card : ℝ)) := by
        refine prT_mono h0 h1 fun T h => ?_
        rcases not_and_or.mp h with h' | h'
        · left; linarith
        · right; linarith
    _ ≤ prT ρ (fun T : Finset (Fin k) => -(t / 2) ≤ -(T.card : ℝ)) +
          prT ρ (fun T : Finset (Fin k) => 2 * t ≤ (T.card : ℝ)) := prT_or_le h0 h1 _ _
    _ ≤ 2 * Real.exp (-(t / 12)) := by linarith

/-! ## Bernstein's bound for typicality -/

theorem exp_sub_one_le_sq {x : ℝ} (hx : |x| ≤ 1) : Real.exp x - 1 ≤ x + x ^ 2 := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

theorem exp_neg_sub_one_le {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) - 1 ≤ -y + y ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hy
  have hpos : 0 < 1 + y + y ^ 2 / 2 := by positivity
  have h2 : Real.exp (-y) ≤ 1 / (1 + y + y ^ 2 / 2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos h1
  have h3 : 1 / (1 + y + y ^ 2 / 2) ≤ 1 - y + y ^ 2 / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  linarith

theorem ET_exp_sum (ρ s : ℝ) (z : Fin k → ℝ) :
    ET ρ (fun T => Real.exp (s * ∑ i ∈ T, z i)) = ∏ i, (ρ * Real.exp (s * z i) + (1 - ρ)) := by
  rw [← ET_prod]
  congr 1
  funext T
  rw [Finset.mul_sum, Real.exp_sum]

theorem sum_sq_le_of_le {z : Fin k → ℝ} {M : ℝ} (hz0 : ∀ i, 0 ≤ z i) (hzM : ∀ i, z i ≤ M) :
    ∑ i, z i ^ 2 ≤ M * ∑ i, z i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [hz0 i, hzM i]

/-- **Bernstein's bound**: `∑_{i∈T} z_i ∉ [ρZ/2, 2ρZ]` with probability at most `2e^{−ρ/(19τ²)}`
when `0 ≤ z_i ≤ 2τ²Z`. -/
theorem prT_weighted_bad {ρ τ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hτ : 0 < τ) (z : Fin k → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hZ : 0 < ∑ i, z i) (hzτ : ∀ i, z i ≤ 2 * τ ^ 2 * ∑ j, z j) :
    prT ρ (fun T => ¬ (ρ / 2 * ∑ i, z i ≤ ∑ i ∈ T, z i ∧ ∑ i ∈ T, z i ≤ 2 * ρ * ∑ i, z i)) ≤
      2 * Real.exp (-(ρ / (19 * τ ^ 2))) := by
  set Z := ∑ i, z i with hZdef
  set lam := 1 / (4 * τ ^ 2 * Z) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlZ : lam * Z = 1 / (4 * τ ^ 2) := by rw [hlam]; field_simp
  have hx1 : ∀ i, lam * z i ≤ 1 / 2 := by
    intro i
    have := hzτ i
    rw [hlam, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hx0 : ∀ i, 0 ≤ lam * z i := fun i => mul_nonneg hlam0.le (hz0 i)
  have hsq : ∑ i, z i ^ 2 ≤ 2 * τ ^ 2 * Z * Z := sum_sq_le_of_le hz0 hzτ
  have hτ2 : 0 < τ ^ 2 := by positivity
  -- upper tail
  have hup : prT ρ (fun T => 2 * ρ * Z ≤ ∑ i ∈ T, z i) ≤ Real.exp (-(ρ / (8 * τ ^ 2))) := by
    have h := prT_exp_le h0 h1 (fun T => ∑ i ∈ T, z i) (2 * ρ * Z) lam hlam0.le
    rw [ET_exp_sum] at h
    have hB := prod_factor_le h0 h1 (fun i => lam * z i) (fun i => lam * z i + (lam * z i) ^ 2)
      fun i => exp_sub_one_le_sq (by rw [abs_of_nonneg (hx0 i)]; linarith [hx1 i])
    have hsum : ρ * ∑ i, (lam * z i + (lam * z i) ^ 2) ≤
        ρ * (lam * Z) + ρ * lam ^ 2 * (2 * τ ^ 2 * Z * Z) := by
      have e : ∑ i, (lam * z i + (lam * z i) ^ 2) = lam * Z + lam ^ 2 * ∑ i, z i ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.mul_sum (s := univ) (a := lam ^ 2)]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      have : lam ^ 2 * ∑ i, z i ^ 2 ≤ lam ^ 2 * (2 * τ ^ 2 * Z * Z) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      nlinarith
    have hpos : 0 < Real.exp (lam * (2 * ρ * Z)) := Real.exp_pos _
    have h2 : prT ρ (fun T => 2 * ρ * Z ≤ ∑ i ∈ T, z i) ≤
        Real.exp (ρ * (lam * Z) + ρ * lam ^ 2 * (2 * τ ^ 2 * Z * Z)) /
          Real.exp (lam * (2 * ρ * Z)) := by
      rw [le_div_iff₀ hpos]
      have := (hB.trans (Real.exp_le_exp.mpr hsum))
      linarith
    refine h2.trans ?_
    rw [← Real.exp_sub, Real.exp_le_exp]
    have e2 : lam ^ 2 * (2 * τ ^ 2 * Z * Z) = 2 * τ ^ 2 * (lam * Z) ^ 2 := by ring
    rw [show ρ * lam ^ 2 * (2 * τ ^ 2 * Z * Z) = ρ * (lam ^ 2 * (2 * τ ^ 2 * Z * Z)) by ring, e2,
      show lam * (2 * ρ * Z) = 2 * ρ * (lam * Z) by ring, hlZ]
    have : ρ * (1 / (4 * τ ^ 2)) + ρ * (2 * τ ^ 2 * (1 / (4 * τ ^ 2)) ^ 2) -
        2 * ρ * (1 / (4 * τ ^ 2)) = -(ρ / (8 * τ ^ 2)) := by
      field_simp
      ring
    rw [this]
  -- lower tail
  have hlo : prT ρ (fun T => -(ρ / 2 * Z) ≤ -∑ i ∈ T, z i) ≤ Real.exp (-(ρ / (16 * τ ^ 2))) := by
    have h := prT_exp_le h0 h1 (fun T => -∑ i ∈ T, z i) (-(ρ / 2 * Z)) lam hlam0.le
    have e : ∀ T : Finset (Fin k), Real.exp (lam * -∑ i ∈ T, z i) =
        Real.exp (-lam * ∑ i ∈ T, z i) := fun T => by ring_nf
    simp only [e] at h
    rw [ET_exp_sum] at h
    have e' : ∀ i, -lam * z i = -(lam * z i) := fun i => by ring
    simp only [e'] at h
    have hB := prod_factor_le h0 h1 (fun i => -(lam * z i)) (fun i => -(lam * z i) + (lam * z i) ^ 2 / 2)
      fun i => exp_neg_sub_one_le (hx0 i)
    have hsum : ρ * ∑ i, (-(lam * z i) + (lam * z i) ^ 2 / 2) ≤
        -(ρ * (lam * Z)) + ρ * lam ^ 2 * (τ ^ 2 * Z * Z) := by
      have e : ∑ i, (-(lam * z i) + (lam * z i) ^ 2 / 2) = -(lam * Z) + lam ^ 2 / 2 * ∑ i, z i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
          Finset.mul_sum (s := univ) (a := lam ^ 2 / 2)]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      have : lam ^ 2 / 2 * ∑ i, z i ^ 2 ≤ lam ^ 2 / 2 * (2 * τ ^ 2 * Z * Z) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      nlinarith
    have hpos : 0 < Real.exp (lam * -(ρ / 2 * Z)) := Real.exp_pos _
    have h2 : prT ρ (fun T => -(ρ / 2 * Z) ≤ -∑ i ∈ T, z i) ≤
        Real.exp (-(ρ * (lam * Z)) + ρ * lam ^ 2 * (τ ^ 2 * Z * Z)) /
          Real.exp (lam * -(ρ / 2 * Z)) := by
      rw [le_div_iff₀ hpos]
      have := (hB.trans (Real.exp_le_exp.mpr hsum))
      linarith
    refine h2.trans ?_
    rw [← Real.exp_sub, Real.exp_le_exp]
    have e2 : lam ^ 2 * (τ ^ 2 * Z * Z) = τ ^ 2 * (lam * Z) ^ 2 := by ring
    rw [show ρ * lam ^ 2 * (τ ^ 2 * Z * Z) = ρ * (lam ^ 2 * (τ ^ 2 * Z * Z)) by ring, e2,
      show lam * -(ρ / 2 * Z) = -(ρ / 2 * (lam * Z)) by ring, hlZ]
    have : -(ρ * (1 / (4 * τ ^ 2))) + ρ * (τ ^ 2 * (1 / (4 * τ ^ 2)) ^ 2) -
        -(ρ / 2 * (1 / (4 * τ ^ 2))) = -(ρ / (16 * τ ^ 2)) := by
      field_simp
      ring
    rw [this]
  have hmono : ∀ c : ℝ, 0 < c → c ≤ 19 → Real.exp (-(ρ / (c * τ ^ 2))) ≤
      Real.exp (-(ρ / (19 * τ ^ 2))) := by
    intro c hc hc19
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith)
  calc prT ρ (fun T => ¬ (ρ / 2 * Z ≤ ∑ i ∈ T, z i ∧ ∑ i ∈ T, z i ≤ 2 * ρ * Z))
      ≤ prT ρ (fun T => -(ρ / 2 * Z) ≤ -∑ i ∈ T, z i ∨ 2 * ρ * Z ≤ ∑ i ∈ T, z i) := by
        refine prT_mono h0 h1 fun T h => ?_
        rcases not_and_or.mp h with h' | h'
        · left; linarith
        · right; linarith
    _ ≤ prT ρ (fun T => -(ρ / 2 * Z) ≤ -∑ i ∈ T, z i) +
          prT ρ (fun T => 2 * ρ * Z ≤ ∑ i ∈ T, z i) := prT_or_le h0 h1 _ _
    _ ≤ Real.exp (-(ρ / (16 * τ ^ 2))) + Real.exp (-(ρ / (8 * τ ^ 2))) := add_le_add hlo hup
    _ ≤ 2 * Real.exp (-(ρ / (19 * τ ^ 2))) := by
        have := hmono 16 (by norm_num) (by norm_num)
        have := hmono 8 (by norm_num) (by norm_num)
        linarith

/-- Typicality fails with probability at most `2e^{−t/(19kτ²)}` (for `ρ = t/k`). -/
theorem prT_not_typical {K : ℕ} {τ t : ℝ} (G : HeadGate k) (hG : InGKt K τ G)
    (hne : G.Hx.Nonempty) (hτ : 0 < τ) (hk : (0 : ℝ) < k) (ht0 : 0 ≤ t) (htk : t ≤ k) :
    prT (t / k) (fun T => ¬ Typical t G T) ≤ 2 * Real.exp (-(t / (19 * k * τ ^ 2))) := by
  have h0 : 0 ≤ t / k := div_nonneg ht0 hk.le
  have h1 : t / k ≤ 1 := (div_le_one hk).mpr htk
  by_cases htail : G.tail = 0
  · have : prT (t / k) (fun T => ¬ Typical t G T) ≤ prT (t / k) (fun _ => False) :=
      prT_mono h0 h1 fun T h => h (Or.inl htail)
    have hz : prT (t / k) (fun _ : Finset (Fin k) => False) = 0 := by
      unfold prT ET
      simp
    rw [hz] at this
    have : 0 ≤ 2 * Real.exp (-(t / (19 * k * τ ^ 2))) := by positivity
    linarith
  set z : Fin k → ℝ := fun i => G.wo i ^ 2 + G.vo i ^ 2 with hz
  have hZ : ∑ i, z i = G.sqT univ := rfl
  have hZpos : 0 < ∑ i, z i := by rw [hZ]; exact sqT_univ_pos G htail
  have hcoord := tail_coord_le hG hne htail
  have hzτ : ∀ i, z i ≤ 2 * τ ^ 2 * ∑ j, z j := by
    intro i
    rw [hZ]
    have h1 := (hcoord i).1
    have h2 := (hcoord i).2
    have hs := Real.sq_sqrt (sqT_nonneg G univ)
    have a1 : G.wo i ^ 2 ≤ (τ * Real.sqrt (G.sqT univ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have a2 : G.vo i ^ 2 ≤ (τ * Real.sqrt (G.sqT univ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [mul_pow, hs] at a1 a2
    simp only [hz]
    linarith
  have hb := prT_weighted_bad h0 h1 hτ z (fun i => by positivity) hZpos hzτ
  have he : t / k / (19 * τ ^ 2) = t / (19 * k * τ ^ 2) := by field_simp
  rw [he] at hb
  refine le_trans (prT_mono h0 h1 fun T hT => ?_) hb
  intro hc
  apply hT
  right
  have e1 : ∑ i ∈ T, z i = G.sqT T := rfl
  rw [e1, hZ] at hc
  constructor
  · have : t / (2 * k) = t / k / 2 := by field_simp
    rw [this]
    exact hc.1
  · have : 2 * t / k = 2 * (t / k) := by ring
    rw [this]
    exact hc.2

end Heads

end EpRigidity
