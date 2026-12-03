import EpRigidity.Proofs.V4.MwHead6
import EpRigidity.Proofs.V4.MwCor

/-!
# Corollary 3.34

* `gateYoungH_few`: a product of at most `D` `(c₀, h)`-gates depends on `x` only through `x ∩ H_S`
  (`H_S` the union of the heads, `|H_S| ≤ Dh`) and the count vector of `x` on the common refinement
  of the level sets of the weight vectors on `[k] ∖ H_S` (at most `c₀^D` main blocks); this is the
  count vector on a labeling with `c₀^D + k` labels whose head points carry their own labels.
* `Mw_cor_distinct_part2`: for `(c₀, h)`-gates with `h ≤ k/(4Dc)`, the reduction with headed covers
  and the one-sided lemma for headed pieces give `s + 1 ≥ exp(k/(4·10⁷ D (c⁴ ln k + c³ q)))`.
* `Mw_cor_distinct_holds`: Corollary 3.34.
-/

open Finset

namespace EpRigidity

namespace MwHead

open ThmM MwCover MwCor MwParams MwOSL

/-- Products of `(c₀, h)`-gates are headed pieces. -/
theorem gateYoungH_few {k c₀ h s D : ℕ} (hc₀ : 1 ≤ c₀) (g : Fin s → FewWeightGate k c₀ h) :
    GateYoungH (fun j x y => (g j).fires x y) D (c₀ ^ D) (c₀ ^ D + k) (D * h) := by
  classical
  intro S hS
  set c := c₀ ^ D with hcdef
  set HS : Finset (Fin k) := S.biUnion fun j => (g j).H with hHS
  have hHSc : HS.card ≤ D * h := by
    calc HS.card ≤ ∑ j ∈ S, ((g j).H).card := card_biUnion_le
      _ ≤ ∑ _j ∈ S, h := sum_le_sum fun j _ => (g j).head_card
      _ = S.card * h := by rw [sum_const, smul_eq_mul]
      _ ≤ D * h := Nat.mul_le_mul_right _ hS
  set V : Fin s → Finset ℝ := fun j => (univ \ (g j).H).image (g j).u with hV
  have hcard : Fintype.card ((j : S) → V j) ≤ Fintype.card (Fin c) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    calc ∏ j : S, Fintype.card (V j) ≤ ∏ _j : S, c₀ :=
          Finset.prod_le_prod' fun j _ => by rw [Fintype.card_coe]; exact (g j).few_values
      _ = c₀ ^ S.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ ≤ c₀ ^ D := Nat.pow_le_pow_right hc₀ hS
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hmemV : ∀ i, i ∉ HS → ∀ j : S, (g j).u i ∈ V j := by
    intro i hi j
    apply mem_image_of_mem
    rw [mem_sdiff]
    exact ⟨mem_univ _, fun hij => hi (mem_biUnion.mpr ⟨j, j.2, hij⟩)⟩
  let wv : (i : Fin k) → i ∉ HS → ((j : S) → V j) := fun i hi j => ⟨(g j).u i, hmemV i hi j⟩
  let lab : Fin k → Fin (c + k) := fun i =>
    if hi : i ∈ HS then ⟨c + i.val, by omega⟩ else ⟨(emb (wv i hi)).val, by omega⟩
  have hlabH : ∀ i, i ∈ HS → (lab i).val = c + i.val := by
    intro i hi
    simp only [lab, dif_pos hi]
  have hlabM : ∀ i (hi : i ∉ HS), lab i = ⟨(emb (wv i hi)).val, by omega⟩ := by
    intro i hi
    simp only [lab, dif_neg hi]
  have hlabMv : ∀ i, i ∉ HS → (lab i).val < c := by
    intro i hi
    rw [hlabM i hi]
    exact (emb (wv i hi)).isLt
  have hheadL : headL c lab = HS := by
    ext i
    simp only [headL, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_contra hi
      have := hlabMv i hi
      omega
    · intro hi
      rw [hlabH i hi]
      omega
  -- the values of the weights on the labels
  let val : S → Fin (c + k) → ℝ := fun j b =>
    if hb : b.val < c then
      (if h' : ∃ v, emb v = ⟨b.val, hb⟩ then ((h'.choose j : V j) : ℝ) else 0)
    else (if h'' : b.val - c < k then (g j).u ⟨b.val - c, h''⟩ else 0)
  have hval : ∀ j : S, ∀ i, val j (lab i) = (g j).u i := by
    intro j i
    by_cases hi : i ∈ HS
    · have h1 := hlabH i hi
      have hb : ¬ (lab i).val < c := by omega
      have hb' : (lab i).val - c < k := by omega
      simp only [val, dif_neg hb, dif_pos hb']
      congr 1
      ext
      simp only
      omega
    · have hb := hlabMv i hi
      have heq : emb (wv i hi) = ⟨(lab i).val, hb⟩ :=
        Fin.ext (congrArg Fin.val (hlabM i hi)).symm
      have hex : ∃ v, emb v = ⟨(lab i).val, hb⟩ := ⟨wv i hi, heq⟩
      simp only [val, dif_pos hb, dif_pos hex]
      have hv : hex.choose = wv i hi := emb.injective (hex.choose_spec.trans heq.symm)
      rw [hv]
  -- the head points carry their own labels
  have hct : ∀ x : BVec k, ∀ i ∈ HS, (ct lab (supp x) (lab i) ≠ 0 ↔ i ∈ supp x) := by
    intro x i hi
    have hfil : (supp x).filter (fun i' => lab i' = lab i) = (supp x).filter (fun i' => i' = i) := by
      refine filter_congr fun i' _ => ?_
      constructor
      · intro he
        by_cases hi' : i' ∈ HS
        · have h1 := hlabH i' hi'
          have h2 := hlabH i hi
          have : c + i'.val = c + i.val := by rw [← h1, ← h2, he]
          exact Fin.ext (by omega)
        · have h1 := hlabMv i' hi'
          have h2 := hlabH i hi
          have : (lab i').val = (lab i).val := by rw [he]
          omega
      · intro he
        rw [he]
    unfold ct
    rw [hfil, filter_eq']
    split_ifs with h <;> simp [h]
  refine ⟨lab, by rw [hheadL]; exact hHSc,
    fun cv y => ∀ j : S, (g j).G (((g j).H).filter fun i => cv (lab i) ≠ 0)
      (∑ b, val j b * ((cv b : ℕ) : ℝ)) y, fun x y => ?_⟩
  have hlin : ∀ j : S, ∑ i, (g j).u i * bval x i =
      ∑ b, val j b * ((ct lab (supp x) b : ℕ) : ℝ) := by
    intro j
    rw [sum_bval, ← sum_by_blocks_real lab (val j) (supp x)]
    exact Finset.sum_congr rfl fun i _ => (hval j i).symm
  have hHx : ∀ j : S, supp x ∩ (g j).H = ((g j).H).filter fun i => ct lab (supp x) (lab i) ≠ 0 := by
    intro j
    ext i
    simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (hct x i (mem_biUnion.mpr ⟨j, j.2, h2⟩)).mpr h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨(hct x i (mem_biUnion.mpr ⟨j, j.2, h2⟩)).mp h1, h2⟩
  constructor
  · intro hx j
    have := hx j j.2
    simp only [FewWeightGate.fires] at this
    rwa [hlin, hHx] at this
  · intro hx j hj
    have := hx ⟨j, hj⟩
    simp only [FewWeightGate.fires]
    rw [hlin ⟨j, hj⟩, hHx ⟨j, hj⟩]
    exact this

/-- `10⁴ c² ln(12c²m²4^{q−1}) < k` from `10⁸ (1 + ln m) c³ q ln k ≤ k`. -/
theorem reduction_thresholdH {c q k m : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hA : 10 ^ 8 * (1 + Real.log m) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) :
    q - 1 ≤ k ∧
      10 ^ 4 * (c : ℝ) ^ 2 * Real.log (12 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 4 ^ (q - 1)) < k := by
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
  have hsplit : Real.log (12 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 4 ^ (q - 1)) ≤
      11 + 2 * Real.log c + 2 * Real.log m + 3 * q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have h6 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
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
  have hexp : 10 ^ 4 * (c : ℝ) ^ 2 * (11 + 2 * Real.log c + 2 * Real.log m + 3 * q) =
      10 ^ 4 * (c : ℝ) ^ 2 * 11 + 10 ^ 4 * (c : ℝ) ^ 2 * (2 * Real.log c) +
        2 * 10 ^ 4 * (Real.log m * (c : ℝ) ^ 2) + 3 * 10 ^ 4 * ((c : ℝ) ^ 2 * q) := by ring
  have hX : 10 ^ 4 * (c : ℝ) ^ 2 * (11 + 2 * Real.log c + 2 * Real.log m + 3 * q) < k := by
    rw [hexp]
    have hk0 : (0 : ℝ) < k := by linarith
    linarith
  calc 10 ^ 4 * (c : ℝ) ^ 2 * Real.log (12 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 4 ^ (q - 1))
      ≤ 10 ^ 4 * (c : ℝ) ^ 2 * (11 + 2 * Real.log c + 2 * Real.log m + 3 * q) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ < k := hX


/-- `2 ε₃ ≤ 1/(10⁴ c²)`. -/
theorem two_epsH_le {c q k : ℕ} (hc : 1 ≤ c) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    2 * epsH c q k ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2) := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hc23 : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 3 := pow_le_pow_right₀ hc' (by norm_num)
  unfold epsH
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (c : ℝ) ^ 4 * Real.log k := by positivity
  have h2 : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 3 * q := by nlinarith
  nlinarith

/-- **Corollary 3.34**, part 2 (few distinct `x`-weights with small heads). -/
theorem Mw_cor_distinct_part2 : ∀ m : ℕ, 2 ≤ m → ∃ Cst : ℝ, ∀ q c₀ : ℕ, 2 ≤ q →
    Nat.Coprime m q → 2 ≤ c₀ →
    let c := c₀ ^ Dm m
    ∃ k₃ : ℕ, (∀ k : ℕ, Cst * (c : ℝ) ^ 3 * q * Real.log k ≤ k → kq0 q ≤ k → k₃ ≤ k) ∧
      ∀ k h s : ℕ, k₃ ≤ k → (h : ℝ) ≤ k / (4 * Dm m * c) → FewWeightComputesIPq q m k c₀ h s →
        Real.exp (k / (4 * 10 ^ 7 * Dm m * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q))) ≤
          (s : ℝ) + 1 := by
  intro m hm
  have hLm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  refine ⟨10 ^ 8 * (1 + Real.log m), fun q c₀ hq hcop hc₀ => ?_⟩
  intro c
  have hD1 : 1 ≤ Dm m := Dm_ge_one m hm
  have hc : 2 ≤ c := le_trans hc₀ (Nat.le_self_pow (by omega) c₀)
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hA8 : (8 : ℝ) ≤ 10 ^ 8 * (1 + Real.log m) * (c : ℝ) ^ 3 * q := by
    have h2 : (8 : ℝ) ≤ (c : ℝ) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (c : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hcR 3
    have h3 : (1 : ℝ) ≤ (c : ℝ) ^ 3 * q := by nlinarith
    have h4 : (10 ^ 8 : ℝ) ≤ 10 ^ 8 * (1 + Real.log m) := by nlinarith
    rw [mul_assoc]
    nlinarith
  obtain ⟨k₃, hk₃1, hk₃2⟩ := threshold_exists _ hA8 q hq
  refine ⟨k₃, fun k hk1 hk2 => hk₃1 k hk1 hk2, fun k h s hk hh hcomp => ?_⟩
  obtain ⟨hkA, hkq⟩ := hk₃2 k hk
  have hk2 : 2 ≤ k := (kq0_ge_two hq).trans hkq
  have hL0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hkA7 : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k := by
    have : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤
        10 ^ 8 * (1 + Real.log m) * (c : ℝ) ^ 3 * q * Real.log k := by
      have h0 : (0 : ℝ) ≤ (c : ℝ) ^ 3 * q * Real.log k := by positivity
      have h1 : (10 ^ 7 : ℝ) ≤ 10 ^ 8 * (1 + Real.log m) := by nlinarith
      have := mul_le_mul_of_nonneg_right h1 h0
      simpa only [mul_assoc] using this
    linarith
  obtain ⟨hkq', hk'⟩ := reduction_thresholdH hc hq hk2 hm hkA
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hc0 : (0 : ℝ) < c := by linarith
  obtain ⟨a, A, g, hA, hf⟩ := hcomp
  have hY := gateYoungH_few (D := Dm m) (by omega) g
  have hhd : ((Dm m * h : ℕ) : ℝ) ≤ k / (4 * c) := by
    have hD : (1 : ℝ) ≤ Dm m := by exact_mod_cast hD1
    push_cast
    calc (Dm m : ℝ) * h ≤ Dm m * (k / (4 * Dm m * c)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = k / (4 * c) := by field_simp
  have hε0 : 0 ≤ epsH c q k := by unfold epsH; positivity
  have key := circuit_boundH hq hm (by omega) (by omega) hD1 le_rfl _ hY a A hA hf (epsH c q k)
    hε0 (two_epsH_le (by omega) (by omega) (by omega)) ?_ hkq' hk'
  · have e : epsH c q k * k / Dm m =
        k / (4 * 10 ^ 7 * Dm m * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q)) := by
      unfold epsH
      have hD0 : (0 : ℝ) < Dm m := by exact_mod_cast (show 0 < Dm m by omega)
      have hpos : (0 : ℝ) < (c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q := by positivity
      field_simp
    rw [← e]
    exact key
  · intro p hp 𝒥 lab ψ hcard hhead Y r hF x hgen
    have hpq : ¬ p ∣ q := fun hpq => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpq' := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hcop
      exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hpq' (dvd_refl p) hpq)
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rcases 𝒥.eq_empty_or_nonempty with h0 | hne
    · simp [youngSum, h0]
    have hN : 1 ≤ 𝒥.card := card_pos.mpr hne
    have hNpos : (0 : ℝ) < 𝒥.card := by exact_mod_cast hN
    have hlog : Real.log 𝒥.card ≤ epsH c q k * k := (Real.log_le_iff_le_exp hNpos).mpr hcard
    exact osl_H hq hpq hc (by omega) hN
      (fun J hJ => le_trans (by exact_mod_cast hhead J hJ) hhd)
      (ph2 hc hq hk2 hkA7 hN hcard) (ph3 hc hq hk2 hkA7 hN hlog).2 (ph4 hc hq hk2 hkA7 hN hlog)
      hF hgen

end MwHead

/-- **Corollary 3.34** (few distinct `x`-weights). -/
theorem Mw_cor_distinct_holds : Mw_cor_distinct :=
  ⟨Mw_cor_distinct_part1.1, Mw_cor_distinct_part1.2, MwHead.Mw_cor_distinct_part2⟩

end EpRigidity
