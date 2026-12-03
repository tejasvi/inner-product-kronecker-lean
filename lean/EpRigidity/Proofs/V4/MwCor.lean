import EpRigidity.Proofs.V4.MwCover
import EpRigidity.Proofs.V4.MwOSL

/-!
# Corollaries 3.32 and 3.34 (part 1)

* `threshold_exists`: for `A ≥ 8` and `q ≥ 2`, the set of `k` with `A ln k ≤ k` and `k ≥ k₀(q)` has a
  least element `k₂`, and every `k ≥ k₂` lies in it.
* `gateYoung_sym` (Lemma 3.10): `SYM_w` gates, `c = (2w+1)^D`; `gateYoung_few`: `(c₀, 0)`-gates,
  `c = c₀^D` (a product of `≤ D` gates depends on `x` only through the count vector on the common
  refinement of the level sets of their weight vectors).
* `cor_weights_gen`: the bound `s + 1 ≥ exp(max(ε₁, ε₂) k/D)` of Corollary 3.32 for any gates whose
  products of `≤ D` are pieces with `≤ c` blocks, `D ≥ D(m)` or `D ≥ D'(m)`, from Theorem 3.31 and
  the covering reduction.
* `thmM_gen`: the bound `s + 1 ≥ exp(ε(c, q) k/D)` of Theorem 3.3 in the same generality.
-/

open Finset

namespace EpRigidity

namespace MwCor

open ThmM MwCover MwOSL

/-- The least admissible `k` and upward closure. -/
theorem threshold_exists (A : ℝ) (hA : 8 ≤ A) (q : ℕ) (hq : 2 ≤ q) :
    ∃ k₂ : ℕ, (∀ k : ℕ, A * Real.log k ≤ k → kq0 q ≤ k → k₂ ≤ k) ∧
      ∀ k : ℕ, k₂ ≤ k → A * Real.log k ≤ k ∧ kq0 q ≤ k := by
  have hA0 : (0 : ℝ) ≤ A := by linarith
  set S : Set ℕ := {k | A * Real.log k ≤ k ∧ kq0 q ≤ k} with hS
  have hSne : S.Nonempty := by
    refine ⟨max (kq0 q) ⌈4 * A ^ 2⌉₊, ?_, le_max_left _ _⟩
    have hk : (4 * A ^ 2 : ℝ) ≤ ((max (kq0 q) ⌈4 * A ^ 2⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    exact log_le_of_large hA0 (lt_of_lt_of_le (by positivity) hk) hk
  have hup : ∀ k₀ ∈ S, ∀ k : ℕ, k₀ ≤ k → k ∈ S := by
    rintro k₀ ⟨h1, h2⟩ k hk
    refine ⟨?_, h2.trans hk⟩
    have hk₀2 : 2 ≤ k₀ := (kq0_ge_two hq).trans h2
    have hk₀R : (2 : ℝ) ≤ k₀ := by exact_mod_cast hk₀2
    have hkR : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    have hL2 : (69 / 100 : ℝ) ≤ Real.log k₀ := by
      have := Real.log_two_gt_d9
      have : Real.log 2 ≤ Real.log k₀ := Real.log_le_log (by norm_num) hk₀R
      linarith
    have hk₀A : A ≤ k₀ := by
      have h3 : (3 : ℝ) ≤ k₀ := by nlinarith
      have h4 : 1 ≤ Real.log k₀ := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9
        linarith
      nlinarith
    have hk₀pos : (0 : ℝ) < k₀ := by linarith
    have hkpos : (0 : ℝ) < k := by linarith
    have h5 : Real.log k - Real.log k₀ ≤ k / k₀ - 1 := by
      rw [← Real.log_div hkpos.ne' hk₀pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hkpos hk₀pos)
    have h6 : A * ((k : ℝ) / k₀ - 1) ≤ k - k₀ := by
      rw [div_sub_one hk₀pos.ne', mul_div_assoc', div_le_iff₀ hk₀pos]
      nlinarith
    nlinarith
  exact ⟨sInf S, fun k hk1 hk2 => Nat.sInf_le ⟨hk1, hk2⟩,
    fun k hk => hup _ (Nat.sInf_mem hSne) k hk⟩

theorem Dm_ge_one (m : ℕ) (hm : 2 ≤ m) : 1 ≤ Dm m := Dm_pos m hm

theorem Dpm_ge_one (m : ℕ) (hm : 2 ≤ m) : 1 ≤ Dpm m := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
  have h1 : p ^ (m.factorization p - 1) ≤ Dpm m :=
    Finset.le_sup (f := fun p => p ^ (m.factorization p - 1)) hmem
  exact le_trans (Nat.one_le_pow _ _ hp.pos) h1

theorem D_ge_one (useD' : Bool) (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ (if useD' then Dpm m else Dm m) := by
  cases useD'
  · exact Dm_ge_one m hm
  · exact Dpm_ge_one m hm

/-- **Lemma 3.10**: `SYM_w` gates. -/
theorem gateYoung_sym {k w s D : ℕ} (g : Fin s → SymGate k w) :
    GateYoung (fun j x y => (g j).fires x y) D ((2 * w + 1) ^ D) := by
  intro S hS
  exact young_struct g S _ (Nat.pow_le_pow_right (by omega) hS)

theorem sum_by_blocks_real {k c : ℕ} (lab : Fin k → Fin c) (f : Fin c → ℝ) (u : Finset (Fin k)) :
    ∑ i ∈ u, f (lab i) = ∑ b, f b * ((ct lab u b : ℕ) : ℝ) := by
  classical
  rw [← Finset.sum_fiberwise u lab (fun i => f (lab i))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  rfl

theorem sum_bval {k : ℕ} (u : Fin k → ℝ) (x : BVec k) :
    ∑ i, u i * bval x i = ∑ i ∈ supp x, u i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => x i = 1)]
  have h1 : ∑ i ∈ univ.filter (fun i => ¬ x i = 1), u i * bval x i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hx : x i = 0 := by
      have := (Finset.mem_filter.mp hi).2
      generalize x i = a at this ⊢
      fin_cases a <;> simp_all
    simp [bval, hx]
  rw [h1, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [bval, (Finset.mem_filter.mp hi).2]

/-- **Few distinct `x`-weights**: `(c₀, 0)`-gates, `c = c₀^D`. -/
theorem gateYoung_few {k c₀ s D : ℕ} (hc₀ : 1 ≤ c₀) (g : Fin s → FewWeightGate k c₀ 0) :
    GateYoung (fun j x y => (g j).fires x y) D (c₀ ^ D) := by
  classical
  intro S hS
  have hH : ∀ j, (g j).H = ∅ := fun j => Finset.card_eq_zero.mp (Nat.le_zero.mp (g j).head_card)
  set V : Fin s → Finset ℝ := fun j => univ.image (g j).u with hV
  have hVc : ∀ j, (V j).card ≤ c₀ := by
    intro j
    have := (g j).few_values
    rw [hH j, Finset.sdiff_empty] at this
    exact this
  have hcard : Fintype.card ((j : S) → V j) ≤ Fintype.card (Fin (c₀ ^ D)) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    calc ∏ j : S, Fintype.card (V j) ≤ ∏ _j : S, c₀ :=
          Finset.prod_le_prod' fun j _ => by rw [Fintype.card_coe]; exact hVc j
      _ = c₀ ^ S.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ ≤ c₀ ^ D := Nat.pow_le_pow_right hc₀ hS
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  set wv : Fin k → ((j : S) → V j) := fun i j => ⟨(g j).u i, Finset.mem_image_of_mem _ (mem_univ i)⟩
    with hwv
  let lab : Fin k → Fin (c₀ ^ D) := fun i => emb (wv i)
  let val : S → Fin (c₀ ^ D) → ℝ := fun j b =>
    if h : ∃ v, emb v = b then ((h.choose j : V j) : ℝ) else 0
  have hval : ∀ j : S, ∀ i, val j (lab i) = (g j).u i := by
    intro j i
    have h : ∃ v, emb v = lab i := ⟨wv i, rfl⟩
    simp only [val, dif_pos h]
    have hv : h.choose = wv i := emb.injective h.choose_spec
    rw [hv]
  have hlin : ∀ j : S, ∀ x : BVec k, ∑ i, (g j).u i * bval x i =
      ∑ b, val j b * ((ct lab (supp x) b : ℕ) : ℝ) := by
    intro j x
    rw [sum_bval, ← sum_by_blocks_real lab (val j) (supp x)]
    exact Finset.sum_congr rfl fun i _ => (hval j i).symm
  refine ⟨lab, fun cv y => ∀ j : S, (g j).G ∅ (∑ b, val j b * ((cv b : ℕ) : ℝ)) y,
    fun x y => ?_⟩
  constructor
  · intro h j
    have := h j j.2
    simp only [FewWeightGate.fires, hH j, Finset.inter_empty] at this
    rwa [hlin] at this
  · intro h j hj
    have := h ⟨j, hj⟩
    simp only [FewWeightGate.fires, hH j, Finset.inter_empty]
    rw [hlin ⟨j, hj⟩]
    exact this

/-- `2 max(ε₁, ε₂) ≤ 1/(10⁴c²)`. -/
theorem two_epsW_le {c q k : ℕ} (hc : 1 ≤ c) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    2 * max (epsW1 c q) (epsW2 c q k) ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2) := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hc2 : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 6 := pow_le_pow_right₀ hc' (by norm_num)
  have hc23 : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 3 := pow_le_pow_right₀ hc' (by norm_num)
  rw [mul_max_of_nonneg _ _ (by norm_num), max_le_iff]
  constructor
  · unfold epsW1
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (c : ℝ) ^ 3 * q := by positivity
    nlinarith
  · unfold epsW2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ (c : ℝ) ^ 4 * Real.log k := by positivity
    have h2 : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 3 * q := by nlinarith
    nlinarith

/-- `10⁴ c² ln(6c²m²4^{q−1}) < k` from `10⁸ (1 + ln m) c³ q ln k ≤ k`. -/
theorem reduction_threshold {c q k m : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hA : 10 ^ 8 * (1 + Real.log m) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) :
    q - 1 ≤ k ∧
      10 ^ 4 * (c : ℝ) ^ 2 * Real.log (6 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 4 ^ (q - 1)) < k := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hLm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hL : (69 / 100 : ℝ) ≤ Real.log k := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hkR
    linarith
  have hL0 : 0 ≤ Real.log k := by linarith
  have hc3 : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hc2 : (4 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
  set B : ℝ := 10 ^ 8 * (1 + Real.log m) * (c : ℝ) ^ 3 * q with hB
  have hc3q : (c : ℝ) ^ 2 * q ≤ (c : ℝ) ^ 3 * q := mul_le_mul_of_nonneg_right hc3 (by positivity)
  have hBq : 10 ^ 8 * ((c : ℝ) ^ 2 * q) ≤ B := by
    have h1 : 10 ^ 8 * ((c : ℝ) ^ 3 * q) ≤ B := by
      rw [hB]
      have : 10 ^ 8 * ((c : ℝ) ^ 3 * q) ≤ 10 ^ 8 * (1 + Real.log m) * ((c : ℝ) ^ 3 * q) := by
        have h0 : (0 : ℝ) ≤ 10 ^ 8 * ((c : ℝ) ^ 3 * q) := by positivity
        nlinarith
      linarith [show 10 ^ 8 * (1 + Real.log m) * ((c : ℝ) ^ 3 * q) =
        10 ^ 8 * (1 + Real.log m) * (c : ℝ) ^ 3 * q by ring]
    linarith [mul_le_mul_of_nonneg_left hc3q (by norm_num : (0 : ℝ) ≤ 10 ^ 8)]
  have hcq2 : 2 * (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * q := by nlinarith
  have hB1 : 2 * 10 ^ 8 * (c : ℝ) ^ 2 ≤ B := by nlinarith
  have hBm : 10 ^ 8 * (Real.log m * (c : ℝ) ^ 2) ≤ B := by
    have h1 : Real.log m * (c : ℝ) ^ 2 ≤ Real.log m * ((c : ℝ) ^ 3 * q) := by
      have : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 3 * q := by nlinarith
      exact mul_le_mul_of_nonneg_left this hLm
    have h2 : 10 ^ 8 * (Real.log m * ((c : ℝ) ^ 3 * q)) ≤ B := by
      rw [hB]
      have h0 : (0 : ℝ) ≤ 10 ^ 8 * ((c : ℝ) ^ 3 * q) := by positivity
      nlinarith
    nlinarith
  have hk1 : 69 / 100 * B ≤ k := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ B)
    linarith
  have hqk : (q : ℝ) ≤ k := by
    have : (q : ℝ) ≤ (c : ℝ) ^ 2 * q := by nlinarith
    linarith
  refine ⟨by exact_mod_cast (show q - 1 ≤ k by
    have : q ≤ k := by exact_mod_cast hqk
    omega), ?_⟩
  have hck : (c : ℝ) ≤ k := by
    have : (c : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
    linarith
  have hlogc : Real.log c ≤ Real.log k := Real.log_le_log (by linarith) hck
  -- splitting the logarithm
  have hsplit : Real.log (6 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 4 ^ (q - 1)) ≤
      5 + 2 * Real.log c + 2 * Real.log m + 3 * q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have h6 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    have hq1 : ((q - 1 : ℕ) : ℝ) ≤ q := by
      have := Nat.sub_le q 1
      exact_mod_cast this
    have h40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h5 : ((q - 1 : ℕ) : ℝ) * Real.log 4 ≤ q * 3 := by
      have : ((q - 1 : ℕ) : ℝ) * Real.log 4 ≤ q * Real.log 4 :=
        mul_le_mul_of_nonneg_right hq1 h40
      have h6' : (q : ℝ) * Real.log 4 ≤ q * 3 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    simp only [Nat.cast_ofNat]
    linarith
  have t2 : 10 ^ 4 * (c : ℝ) ^ 2 * (2 * Real.log c) ≤ k / 5 := by
    have h1 : 10 ^ 5 * (c : ℝ) ^ 2 * Real.log k ≤ B * Real.log k :=
      mul_le_mul_of_nonneg_right (by linarith) hL0
    have h2 : 10 ^ 4 * (c : ℝ) ^ 2 * (2 * Real.log c) ≤ 10 ^ 4 * (c : ℝ) ^ 2 * (2 * Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : B * Real.log k = 10 ^ 8 * (1 + Real.log m) * (c : ℝ) ^ 3 * q * Real.log k := by
      rw [hB]
    nlinarith
  have hexp : 10 ^ 4 * (c : ℝ) ^ 2 * (5 + 2 * Real.log c + 2 * Real.log m + 3 * q) =
      10 ^ 4 * (c : ℝ) ^ 2 * 5 + 10 ^ 4 * (c : ℝ) ^ 2 * (2 * Real.log c) +
        2 * 10 ^ 4 * (Real.log m * (c : ℝ) ^ 2) + 3 * 10 ^ 4 * ((c : ℝ) ^ 2 * q) := by ring
  have hX : 10 ^ 4 * (c : ℝ) ^ 2 * (5 + 2 * Real.log c + 2 * Real.log m + 3 * q) < k := by
    rw [hexp]
    have hk0 : (0 : ℝ) < k := by linarith
    linarith
  calc 10 ^ 4 * (c : ℝ) ^ 2 * Real.log (6 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 4 ^ (q - 1))
      ≤ 10 ^ 4 * (c : ℝ) ^ 2 * (5 + 2 * Real.log c + 2 * Real.log m + 3 * q) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ < k := hX

/-- **Corollary 3.32** for general gates. -/
theorem cor_weights_gen (m : ℕ) (hm : 2 ≤ m) : ∃ Cst : ℝ, ∀ q c : ℕ, 2 ≤ q → Nat.Coprime m q →
    2 ≤ c → ∃ k₂ : ℕ, (∀ k : ℕ, Cst * (c : ℝ) ^ 3 * q * Real.log k ≤ k → kq0 q ≤ k → k₂ ≤ k) ∧
      ∀ k : ℕ, k₂ ≤ k → ∀ (useD' : Bool) (D s : ℕ),
        (if useD' then Dpm m else Dm m) ≤ D → 1 ≤ D →
        ∀ (g : Fin s → BVec k → BVec k → Prop), GateYoung g D c →
        ∀ (a : Fin s → ℤ) (A : Set (ZMod m)), (A = {0} ∨ A = {0}ᶜ) →
        ((∀ x y, modTop m A a (fun j => g j x y) ↔ IPq q x y) ∨
          (∀ x y, modTop m A a (fun j => g j x y) ↔ ¬ IPq q x y)) →
        Real.exp (max (epsW1 c q) (epsW2 c q k) * k / D) ≤ (s : ℝ) + 1 := by
  obtain ⟨Cst₀, hosl0⟩ := Mw_thm_osl_holds
  have hLm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  refine ⟨max Cst₀ (10 ^ 8 * (1 + Real.log m)), fun q c hq hcop hc => ?_⟩
  obtain ⟨k₀', hk₀'1, hk₀'2⟩ := hosl0 q c hq hc
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set Cst := max Cst₀ (10 ^ 8 * (1 + Real.log m)) with hCst
  have hA8 : (8 : ℝ) ≤ Cst * (c : ℝ) ^ 3 * q := by
    have h1 : (10 ^ 8 : ℝ) ≤ Cst := le_trans (by nlinarith) (le_max_right _ _)
    have h2 : (8 : ℝ) ≤ (c : ℝ) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (c : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hcR 3
    have h3 : (1 : ℝ) ≤ (c : ℝ) ^ 3 * q := by nlinarith
    rw [mul_assoc]
    nlinarith
  obtain ⟨k₂, hk₂1, hk₂2⟩ := threshold_exists (Cst * (c : ℝ) ^ 3 * q) hA8 q hq
  refine ⟨k₂, fun k hk1 hk2 => hk₂1 k hk1 hk2, ?_⟩
  intro k hk useD' D s hD hD1 g hY a A hA hcomp
  obtain ⟨hkA, hkq⟩ := hk₂2 k hk
  have hk2 : 2 ≤ k := (kq0_ge_two hq).trans hkq
  have hL0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hc3q : 0 ≤ (c : ℝ) ^ 3 * q * Real.log k := by positivity
  -- the threshold of Theorem 3.31
  have hk₀' : k₀' ≤ k := by
    refine hk₀'1 k ?_ hkq
    have : Cst₀ * (c : ℝ) ^ 3 * q * Real.log k ≤ Cst * (c : ℝ) ^ 3 * q * Real.log k := by
      have := mul_le_mul_of_nonneg_right (le_max_left Cst₀ (10 ^ 8 * (1 + Real.log m))) hc3q
      simpa only [mul_assoc] using this
    linarith
  -- the thresholds of the reduction
  have hkA' : 10 ^ 8 * (1 + Real.log m) * (c : ℝ) ^ 3 * q * Real.log k ≤ k := by
    have : 10 ^ 8 * (1 + Real.log m) * (c : ℝ) ^ 3 * q * Real.log k ≤
        Cst * (c : ℝ) ^ 3 * q * Real.log k := by
      have := mul_le_mul_of_nonneg_right
        (le_max_right Cst₀ (10 ^ 8 * (1 + Real.log m))) hc3q
      simpa only [mul_assoc] using this
    linarith
  obtain ⟨hkq', hk'⟩ := reduction_threshold hc hq hk2 hm hkA'
  refine circuit_bound hq hm (by omega) hD1 useD' hD g hY a A hA hcomp _
    (two_epsW_le (by omega) (by omega) (by omega)) ?_ hkq' hk'
  intro p hp 𝒥 lab ψ hcard Y r hF x hgen
  have hpq : ¬ p ∣ q := fun hpq => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq' := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hcop
    exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hpq' (dvd_refl p) hpq)
  refine hk₀'2 p (Nat.prime_of_mem_primeFactors hp) hpq k hk₀' _ 𝒥 lab ψ ?_ Y r hF x hgen
  rcases max_choice (epsW1 c q) (epsW2 c q k) with h | h
  · left; rwa [h] at hcard
  · right; rwa [h] at hcard

/-- **Theorem 3.3** for general gates. -/
theorem thmM_gen {m q c D : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (hcop : Nat.Coprime m q) (hc : 2 ≤ c)
    (useD' : Bool) (hD : (if useD' then Dpm m else Dm m) ≤ D) (hD1 : 1 ≤ D) :
    ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → ∀ (g : Fin s → BVec k → BVec k → Prop), GateYoung g D c →
      ∀ (a : Fin s → ℤ) (A : Set (ZMod m)), (A = {0} ∨ A = {0}ᶜ) →
      ((∀ x y, modTop m A a (fun j => g j x y) ↔ IPq q x y) ∨
        (∀ x y, modTop m A a (fun j => g j x y) ↔ ¬ IPq q x y)) →
      Real.exp (epsM c q * k / D) ≤ (s : ℝ) + 1 := by
  have hcop' : ∀ p ∈ m.primeFactors, ¬ p ∣ q := fun p hp hpq => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq' := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hcop
    exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hpq' (dvd_refl p) hpq)
  have hk0 : ∀ p ∈ m.primeFactors, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ι : Type) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (φ : ι → (Fin c → ℕ) → ZMod p),
        (𝒥.card : ℝ) ≤ Real.exp (epsM c q * k) →
        ∀ (Y : Finset (Fin k)) (r : ℕ),
          (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab φ u = 0) →
          ∀ x : Finset (Fin k), Generic 𝒥 lab Y x → youngSum 𝒥 lab φ x = 0 :=
    fun p hp => osl_holds q p c (Nat.prime_of_mem_primeFactors hp) hq (hcop' p hp) hc
  choose! k0 hk0 using hk0
  refine ⟨max (m.primeFactors.sup k0) (max (q - 1)
    (⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log (6 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 4 ^ (q - 1))⌉₊ + 1)),
    fun k s hk g hY a A hA hcomp => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨hkK, hkq, hklog⟩ := hk
  refine circuit_bound hq hm (by omega) hD1 useD' hD g hY a A hA hcomp _
    (two_eps_le c q (by omega) (by omega)) ?_ hkq ?_
  · intro p hp 𝒥 lab ψ hcard Y r hF x hgen
    exact hk0 p hp k ((Finset.le_sup hp).trans hkK) _ 𝒥 lab ψ hcard Y r hF x hgen
  · have := Nat.le_ceil (10 ^ 4 * (c : ℝ) ^ 2 *
      Real.log (6 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 4 ^ (q - 1)))
    have hk' : ((⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log (6 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 *
      4 ^ (q - 1))⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hklog
    push_cast at hk'
    linarith

end MwCor

open MwCor MwCover

/-- **Corollary 3.32** (Theorem M with growing weights). -/
theorem Mw_cor_weights_holds : Mw_cor_weights := by
  intro useD' m hm
  obtain ⟨Cst, hCst⟩ := cor_weights_gen m hm
  refine ⟨Cst, fun q w hq hcop hw => ?_⟩
  intro D c
  have hD1 : 1 ≤ D := D_ge_one useD' m hm
  have hc : 2 ≤ c := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * w + 1))
  obtain ⟨k₂, hk₂1, hk₂2⟩ := hCst q c hq hcop hc
  refine ⟨k₂, hk₂1, fun k s hk hcomp => ?_⟩
  obtain ⟨a, A, g, hA, hf⟩ := hcomp
  exact hk₂2 k hk useD' D s le_rfl hD1 _ (gateYoung_sym g) a A hA hf

/-- **Corollary 3.34**, part 1 (few distinct `x`-weights, no head). -/
theorem Mw_cor_distinct_part1 :
    (∀ (useD' : Bool) (q m c₀ : ℕ), 2 ≤ q → 2 ≤ m → Nat.Coprime m q → 2 ≤ c₀ →
      let D := if useD' then Dpm m else Dm m
      let c := c₀ ^ D
      ∃ k₁ : ℕ, ∀ k s : ℕ, k₁ ≤ k → FewWeightComputesIPq q m k c₀ 0 s →
        Real.exp (epsM c q * k / D) ≤ (s : ℝ) + 1) ∧
    (∀ (useD' : Bool) (m : ℕ), 2 ≤ m → ∃ Cst : ℝ, ∀ q c₀ : ℕ, 2 ≤ q → Nat.Coprime m q → 2 ≤ c₀ →
      let D := if useD' then Dpm m else Dm m
      let c := c₀ ^ D
      ∃ k₂ : ℕ, (∀ k : ℕ, Cst * (c : ℝ) ^ 3 * q * Real.log k ≤ k → kq0 q ≤ k → k₂ ≤ k) ∧
        ∀ k s : ℕ, k₂ ≤ k → FewWeightComputesIPq q m k c₀ 0 s →
          Real.exp (max (epsW1 c q) (epsW2 c q k) * k / D) ≤ (s : ℝ) + 1) := by
  refine ⟨fun useD' q m c₀ hq hm hcop hc₀ => ?_, fun useD' m hm => ?_⟩
  · intro D c
    have hD1 : 1 ≤ D := D_ge_one useD' m hm
    have hc : 2 ≤ c := le_trans hc₀ (Nat.le_self_pow (by omega) c₀)
    obtain ⟨k₁, hk₁⟩ := thmM_gen hm hq hcop hc useD' le_rfl hD1
    refine ⟨k₁, fun k s hk hcomp => ?_⟩
    obtain ⟨a, A, g, hA, hf⟩ := hcomp
    exact hk₁ k s hk _ (gateYoung_few (by omega) g) a A hA hf
  · obtain ⟨Cst, hCst⟩ := cor_weights_gen m hm
    refine ⟨Cst, fun q c₀ hq hcop hc₀ => ?_⟩
    intro D c
    have hD1 : 1 ≤ D := D_ge_one useD' m hm
    have hc : 2 ≤ c := le_trans hc₀ (Nat.le_self_pow (by omega) c₀)
    obtain ⟨k₂, hk₂1, hk₂2⟩ := hCst q c hq hcop hc
    refine ⟨k₂, hk₂1, fun k s hk hcomp => ?_⟩
    obtain ⟨a, A, g, hA, hf⟩ := hcomp
    exact hk₂2 k hk useD' D s le_rfl hD1 _ (gateYoung_few (by omega) g) a A hA hf

end EpRigidity
