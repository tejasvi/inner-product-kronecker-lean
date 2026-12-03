import Mathlib

/-!
# Counting tools for the union bounds of Sections 7.13–7.14

All probabilities are uniform measures on finite sets, written as cardinalities.

* `card_filter_and_mul`: events depending on disjoint sets of coordinates of `y ∈ F^ι` are
  independent (`#{P ∧ Q} · |F^ι| = #{P} · #{Q}`), by the involution that exchanges the coordinates
  in `S` of two inputs.
* `card_forall_le`: if events depend on pairwise disjoint sets of coordinates and each has
  probability at most `ρ`, their intersection has probability at most `ρ^{#events}`.
* `card_eq_on`: `#{y : ∀ i ∈ T, y i = c i} = |F|^{|ι| − |T|}`.
* `card_chebyshev`: the second moment method for a sum of indicators with few dependent pairs.
* `sum_min_geom_le`: `∑_{t<n} min(1, A 2^{−t}) ≤ log₂ A + 3`.
* `max_le_sum_ind`: `z_+ ≤ #{t ≤ n : t ≤ z}` for `z ≤ n + 1`.
* `exists_factor_rank`: a function of `d ∈ ℝ` that is constant on every interval `[d, d']`
  without breakpoints in `[d, d')` is a function of `#{breakpoints < d}`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

section TwoSet

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]

/-- `y` on `S` and `y'` off `S`. -/
def mixOn (S : Finset ι) (y y' : ι → F) : ι → F := fun i => if i ∈ S then y i else y' i

theorem mixOn_mixOn (S : Finset ι) (y y' : ι → F) : mixOn S (mixOn S y y') (mixOn S y' y) = y := by
  funext i
  unfold mixOn
  split_ifs <;> rfl

/-- Events depending on disjoint sets of coordinates are independent. -/
theorem card_filter_and_mul (S T : Finset ι) (hST : Disjoint S T) (P Q : (ι → F) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hP : ∀ y y', (∀ i ∈ S, y i = y' i) → (P y ↔ P y'))
    (hQ : ∀ y y', (∀ i ∈ T, y i = y' i) → (Q y ↔ Q y')) :
    (univ.filter fun y => P y ∧ Q y).card * Fintype.card (ι → F) =
      (univ.filter P).card * (univ.filter Q).card := by
  have h1 : (univ.filter P).card * (univ.filter Q).card =
      ((univ.filter P) ×ˢ (univ.filter Q)).card := (card_product _ _).symm
  have h2 : (univ.filter fun y => P y ∧ Q y).card * Fintype.card (ι → F) =
      ((univ.filter fun y => P y ∧ Q y) ×ˢ (univ : Finset (ι → F))).card := by
    rw [card_product, card_univ]
  rw [h1, h2]
  have hS : ∀ y y' : ι → F, ∀ i ∈ S, mixOn S y y' i = y i := fun y y' i hi => by
    simp [mixOn, hi]
  have hT : ∀ y y' : ι → F, ∀ i ∈ T, mixOn S y y' i = y' i := fun y y' i hi => by
    simp [mixOn, Finset.disjoint_right.mp hST hi]
  refine Finset.card_nbij' (fun z => (mixOn S z.1 z.2, mixOn S z.2 z.1))
    (fun z => (mixOn S z.1 z.2, mixOn S z.2 z.1)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    obtain ⟨⟨hp, hq⟩, -⟩ := hz
    exact ⟨(hP _ _ (hS z.1 z.2)).mpr hp, (hQ _ _ (hT z.2 z.1)).mpr hq⟩
  · intro z hz
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    obtain ⟨hp, hq⟩ := hz
    exact ⟨⟨(hP _ _ (hS z.1 z.2)).mpr hp, (hQ _ _ (hT z.1 z.2)).mpr hq⟩, trivial⟩
  · intro z _
    simp only [mixOn_mixOn]
  · intro z _
    simp only [mixOn_mixOn]

/-- Events depending on pairwise disjoint sets of coordinates: the product bound. -/
theorem card_forall_le {κ : Type*} [DecidableEq κ] (I : Finset κ) (T : κ → Finset ι)
    (hdisj : ∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → Disjoint (T k) (T k'))
    (P : κ → (ι → F) → Prop) [∀ k, DecidablePred (P k)]
    (hdep : ∀ k ∈ I, ∀ y y', (∀ i ∈ T k, y i = y' i) → (P k y ↔ P k y'))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hP : ∀ k ∈ I, ((univ.filter (P k)).card : ℝ) ≤ ρ * Fintype.card (ι → F)) :
    ((univ.filter fun y => ∀ k ∈ I, P k y).card : ℝ) ≤ ρ ^ I.card * Fintype.card (ι → F) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert k₀ I hk₀ ih =>
    have ih' := ih (fun k hk k' hk' => hdisj k (mem_insert_of_mem hk) k' (mem_insert_of_mem hk'))
      (fun k hk => hdep k (mem_insert_of_mem hk)) (fun k hk => hP k (mem_insert_of_mem hk))
    have hU : Disjoint (T k₀) (I.biUnion T) := by
      rw [disjoint_biUnion_right]
      intro k hk
      exact hdisj k₀ (mem_insert_self _ _) k (mem_insert_of_mem hk) (fun h => hk₀ (h ▸ hk))
    have hsplit := card_filter_and_mul (T k₀) (I.biUnion T) hU (P k₀) (fun y => ∀ k ∈ I, P k y)
      (hdep k₀ (mem_insert_self _ _)) (fun y y' h => by
        constructor
        · intro hy k hk
          exact (hdep k (mem_insert_of_mem hk) y y'
            (fun i hi => h i (mem_biUnion.mpr ⟨k, hk, hi⟩))).mp (hy k hk)
        · intro hy k hk
          exact (hdep k (mem_insert_of_mem hk) y y'
            (fun i hi => h i (mem_biUnion.mpr ⟨k, hk, hi⟩))).mpr (hy k hk))
    have heq : (univ.filter fun y => ∀ k ∈ insert k₀ I, P k y) =
        univ.filter fun y => P k₀ y ∧ ∀ k ∈ I, P k y := by
      ext y
      simp [forall_mem_insert]
    rw [heq, card_insert_of_notMem hk₀, pow_succ]
    set M := Fintype.card (ι → F)
    have hsplit' : ((univ.filter fun y => P k₀ y ∧ ∀ k ∈ I, P k y).card : ℝ) * M =
        ((univ.filter (P k₀)).card : ℝ) * (univ.filter fun y => ∀ k ∈ I, P k y).card := by
      exact_mod_cast hsplit
    have hP0 := hP k₀ (mem_insert_self _ _)
    rcases Nat.eq_zero_or_pos M with hM | hM
    · have : (univ.filter fun y => P k₀ y ∧ ∀ k ∈ I, P k y).card = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc _ ≤ (univ : Finset (ι → F)).card := card_le_univ _
          _ = 0 := by rw [card_univ]; exact hM
      rw [this]
      simp [hM]
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have h1 : ((univ.filter fun y => P k₀ y ∧ ∀ k ∈ I, P k y).card : ℝ) * M ≤
          (ρ * M) * (ρ ^ I.card * M) := by
        rw [hsplit']
        exact mul_le_mul hP0 ih' (by positivity) (by positivity)
      have h2 : (ρ * M) * (ρ ^ I.card * M) = (ρ ^ I.card * ρ * M) * M := by ring
      rw [h2] at h1
      exact le_of_mul_le_mul_right h1 hMr

/-- The number of functions with prescribed values on `T`. -/
theorem card_eq_on (T : Finset ι) (c : ι → F) :
    (univ.filter fun y : ι → F => ∀ i ∈ T, y i = c i).card =
      Fintype.card F ^ (Fintype.card ι - T.card) := by
  have heq : (univ.filter fun y : ι → F => ∀ i ∈ T, y i = c i) =
      Fintype.piFinset fun i => if i ∈ T then {c i} else univ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · exact mem_singleton.mpr (h i hi)
      · exact mem_univ _
    · intro h i hi
      have := h i
      rw [if_pos hi] at this
      exact mem_singleton.mp this
  rw [heq, Fintype.card_piFinset]
  have : ∀ i, (if i ∈ T then ({c i} : Finset F) else univ).card =
      if i ∈ T then 1 else Fintype.card F := by
    intro i
    split_ifs <;> simp
  simp_rw [this]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => i ∈ T)
  rw [card_univ] at this
  have h2 : (univ.filter fun i => i ∈ T).card = T.card := by
    congr 1
    ext i
    simp
  omega

end TwoSet

/-! ## The second moment method -/

theorem card_chebyshev {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]
    (A : ι → Finset Ω)
    {a D : ℝ} (ha : ∀ i, ((A i).card : ℝ) = a) (ha0 : 0 ≤ a) (hM0 : 0 < Fintype.card Ω)
    (dep : ι → ι → Prop) [DecidableRel dep]
    (hind : ∀ i i', ¬ dep i i' → ((A i ∩ A i').card : ℝ) * Fintype.card Ω = a ^ 2)
    (hD : ((univ.filter fun ii : ι × ι => dep ii.1 ii.2).card : ℝ) ≤ D) :
    ((univ.filter fun ω => ((univ.filter fun i => ω ∈ A i).card : ℝ) <
        Fintype.card ι * a / Fintype.card Ω / 2).card : ℝ) *
      (Fintype.card ι * a / Fintype.card Ω / 2) ^ 2 ≤ D * a := by
  classical
  set M := (Fintype.card Ω : ℝ) with hMdef
  set n := (Fintype.card ι : ℝ) with hndef
  set μ := n * a / M with hμ
  have hM : 0 < M := by simp only [M]; exact_mod_cast hM0
  have hμ0 : 0 ≤ μ := by positivity
  set Nω : Ω → ℝ := fun ω => ((univ.filter fun i => ω ∈ A i).card : ℝ) with hNω
  have hN : ∀ ω, Nω ω = ∑ i, if ω ∈ A i then (1 : ℝ) else 0 := by
    intro ω
    simp only [Nω]
    rw [sum_boole]
  have hcardA : ∀ s : Finset Ω, (∑ ω, if ω ∈ s then (1 : ℝ) else 0) = s.card := by
    intro s
    rw [sum_boole]
    congr 2
    ext ω
    simp
  have S1 : ∑ ω, Nω ω = n * a := by
    simp_rw [hN]
    rw [sum_comm]
    simp_rw [hcardA, ha]
    simp [n]
  have S2 : ∑ ω, Nω ω ^ 2 ≤ n ^ 2 * a ^ 2 / M + D * a := by
    have e1 : ∀ ω, Nω ω ^ 2 = ∑ i, ∑ i', if ω ∈ A i ∩ A i' then (1 : ℝ) else 0 := by
      intro ω
      rw [hN, sq, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
      by_cases h1 : ω ∈ A i <;> by_cases h2 : ω ∈ A i' <;> simp [h1, h2]
    simp_rw [e1]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset Ω)), hcardA]
    have e2 : ∀ i i', ((A i ∩ A i').card : ℝ) ≤ a ^ 2 / M + if dep i i' then a else 0 := by
      intro i i'
      by_cases hd : dep i i'
      · rw [if_pos hd]
        have : ((A i ∩ A i').card : ℝ) ≤ a := by
          rw [← ha i]
          exact_mod_cast card_le_card inter_subset_left
        have : 0 ≤ a ^ 2 / M := by positivity
        linarith
      · rw [if_neg hd, add_zero]
        exact le_of_eq (eq_div_of_mul_eq hM.ne' (hind i i' hd))
    calc ∑ i, ∑ i', ((A i ∩ A i').card : ℝ) ≤ ∑ i, ∑ i', (a ^ 2 / M + if dep i i' then a else 0) :=
          sum_le_sum fun i _ => sum_le_sum fun i' _ => e2 i i'
      _ = n ^ 2 * a ^ 2 / M + a * ((univ.filter fun ii : ι × ι => dep ii.1 ii.2).card : ℝ) := by
          simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
          rw [← Fintype.sum_prod_type' (f := fun i i' => if dep i i' then a else 0)]
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
          simp only [n]
          ring
      _ ≤ n ^ 2 * a ^ 2 / M + D * a := by nlinarith
  have S3 : ∑ ω, (Nω ω - μ) ^ 2 ≤ D * a := by
    have e : ∑ ω, (Nω ω - μ) ^ 2 = ∑ ω, Nω ω ^ 2 - 2 * μ * ∑ ω, Nω ω + M * μ ^ 2 := by
      have : ∀ ω, (Nω ω - μ) ^ 2 = Nω ω ^ 2 - 2 * μ * Nω ω + μ ^ 2 := fun ω => by ring
      simp_rw [this]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [e, S1]
    have : 2 * μ * (n * a) - M * μ ^ 2 = n ^ 2 * a ^ 2 / M := by
      simp only [μ]
      field_simp
      ring
    linarith
  have S4 : ((univ.filter fun ω => Nω ω < μ / 2).card : ℝ) * (μ / 2) ^ 2 ≤
      ∑ ω, (Nω ω - μ) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc ∑ _ω ∈ univ.filter (fun ω => Nω ω < μ / 2), (μ / 2) ^ 2 ≤
          ∑ ω ∈ univ.filter (fun ω => Nω ω < μ / 2), (Nω ω - μ) ^ 2 := by
          refine sum_le_sum fun ω hω => ?_
          have h := (mem_filter.mp hω).2
          have h0 : 0 ≤ Nω ω := by simp only [Nω]; positivity
          nlinarith
      _ ≤ ∑ ω, (Nω ω - μ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hμ' : n * a / M / 2 = μ / 2 := rfl
  calc _ = ((univ.filter fun ω => Nω ω < μ / 2).card : ℝ) * (μ / 2) ^ 2 := rfl
    _ ≤ _ := S4.trans S3

/-! ## Sums -/

theorem sum_min_geom_le (A : ℝ) (hA : 1 ≤ A) (n : ℕ) :
    ∑ t ∈ range n, min 1 (A / 2 ^ t) ≤ Real.logb 2 A + 3 := by
  set T₀ := ⌈Real.logb 2 A⌉₊
  have hlog : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) hA
  have hT₀ : (T₀ : ℝ) < Real.logb 2 A + 1 := Nat.ceil_lt_add_one hlog
  have h2T : A ≤ 2 ^ T₀ := by
    have h1 : Real.logb 2 A ≤ T₀ := Nat.le_ceil _
    have h2 : A = (2 : ℝ) ^ Real.logb 2 A := (Real.rpow_logb (by norm_num) (by norm_num)
      (by linarith)).symm
    calc A = (2 : ℝ) ^ Real.logb 2 A := h2
      _ ≤ (2 : ℝ) ^ (T₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 2 ^ T₀ := Real.rpow_natCast 2 T₀
  rcases le_or_gt n T₀ with hn | hn
  · calc ∑ t ∈ range n, min 1 (A / 2 ^ t) ≤ ∑ _t ∈ range n, (1 : ℝ) :=
          sum_le_sum fun t _ => min_le_left _ _
      _ = n := by simp
      _ ≤ T₀ := by exact_mod_cast hn
      _ ≤ Real.logb 2 A + 3 := by linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = T₀ + m := ⟨n - T₀, by omega⟩
    rw [sum_range_add]
    have h1 : ∑ t ∈ range T₀, min 1 (A / 2 ^ t) ≤ T₀ := by
      calc ∑ t ∈ range T₀, min 1 (A / 2 ^ t) ≤ ∑ _t ∈ range T₀, (1 : ℝ) :=
            sum_le_sum fun t _ => min_le_left _ _
        _ = T₀ := by simp
    have h2 : ∑ k ∈ range m, min 1 (A / 2 ^ (T₀ + k)) ≤ 2 := by
      calc ∑ k ∈ range m, min 1 (A / 2 ^ (T₀ + k)) ≤ ∑ k ∈ range m, (1 / 2 : ℝ) ^ k := by
            refine sum_le_sum fun k _ => (min_le_right _ _).trans ?_
            rw [pow_add, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
            calc A * 2 ^ k ≤ 2 ^ T₀ * 2 ^ k := by gcongr
              _ = 1 * (2 ^ T₀ * 2 ^ k) := by ring
        _ ≤ 2 := sum_geometric_two_le m
    linarith

theorem max_le_sum_ind (z : ℝ) (n : ℕ) (hz : z ≤ n + 1) :
    max z 0 ≤ ∑ t ∈ range (n + 1), if (t : ℝ) ≤ z then (1 : ℝ) else 0 := by
  rcases lt_or_ge z 0 with h | h
  · rw [max_eq_right h.le]
    exact sum_nonneg fun t _ => by split_ifs <;> norm_num
  · rw [max_eq_left h, sum_boole]
    have hsub : range (min n ⌊z⌋₊ + 1) ⊆ (range (n + 1)).filter fun t : ℕ => (t : ℝ) ≤ z := by
      intro t ht
      rw [mem_range] at ht
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      have : t ≤ ⌊z⌋₊ := by omega
      exact (Nat.le_floor_iff h).mp this
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    have hc : ((min n ⌊z⌋₊ + 1 : ℕ) : ℝ) ≤
        (((range (n + 1)).filter fun t : ℕ => (t : ℝ) ≤ z).card : ℝ) := by exact_mod_cast hcard
    refine le_trans ?_ hc
    rcases le_total n ⌊z⌋₊ with hn | hn
    · rw [min_eq_left hn]
      push_cast
      linarith
    · rw [min_eq_right hn]
      push_cast
      exact (Nat.lt_floor_add_one z).le

/-! ## Piecewise constant functions -/

theorem exists_factor_rank {β : Type*} [Inhabited β] (f : ℝ → β) (B : Finset ℝ)
    (hf : ∀ d d', d ≤ d' → (∀ b ∈ B, b < d ∨ d' ≤ b) → f d = f d') :
    ∃ Fn : ℕ → β, ∀ d, f d = Fn ((B.filter fun b => b < d).card) := by
  classical
  set rk : ℝ → ℕ := fun d => (B.filter fun b => b < d).card
  have key : ∀ d d', d ≤ d' → rk d = rk d' → f d = f d' := by
    intro d d' hdd hrk
    apply hf d d' hdd
    intro b hb
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have hsub : (B.filter fun b => b < d) ⊂ (B.filter fun b => b < d') := by
      refine ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [mem_filter] at hx ⊢
        exact ⟨hx.1, lt_of_lt_of_le hx.2 hdd⟩
      · have : b ∈ B.filter fun b => b < d := hsub (mem_filter.mpr ⟨hb, h2⟩)
        simp only [mem_filter] at this
        linarith [this.2]
    have := card_lt_card hsub
    simp only [rk] at hrk
    omega
  refine ⟨fun k => if h : ∃ d, rk d = k then f (Classical.choose h) else default, fun d => ?_⟩
  have h : ∃ d', rk d' = rk d := ⟨d, rfl⟩
  simp only [rk] at h ⊢
  rw [dif_pos h]
  have hspec := Classical.choose_spec h
  rcases le_total d (Classical.choose h) with hle | hle
  · exact key _ _ hle hspec.symm
  · exact (key _ _ hle hspec).symm

end TP

end EpRigidity
