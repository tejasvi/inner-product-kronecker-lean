import EpRigidity.Proofs.V4.MwHead3

/-!
# Headed pieces: the usable pairs at every node

With `ϑ = 40`, `ρ = 1/(560c)` and on the events of Lemmas 3.36 and 3.38 for headed pieces:
`U_v ≥ 0.153|B°|²/k`, `T_{J,v} ≥ 0.0192|B°|²/(ck)`, at most `|E| ≤ 8Δ ≤ 0.01|B°|²/(ck)` pairs are
lost (for `Δ ≤ k/(3200c³)`), and `|𝒰| ≤ U⁰(B°) ≤ 0.341|B°|²/k`; hence `|𝒰| ≥ 0.037k/c²`,
`T_J ≥ |𝒰|/(40c)`, and `m₀ = ⌈40c ln(2N)⌉` usable pairs hit every piece (`oracle_H`).
-/

open Finset

namespace EpRigidity

namespace MwHead

open ThmM MwNode MwMatch MwAnchor MwPartA MwPartB

variable {k c c' : ℕ} {ι : Type*}

/-- `ρ = 1/(560c)`. -/
noncomputable def rhoH (c : ℕ) : ℝ := 1 / (560 * (c : ℝ))

theorem rhoH_pos {c : ℕ} (hc : 1 ≤ c) : 0 < rhoH c := by
  unfold rhoH
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  positivity

theorem rhoH_le_one {c : ℕ} (hc : 1 ≤ c) : rhoH c ≤ 1 := by
  unfold rhoH
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  rw [div_le_one (by positivity)]
  linarith

/-- `Δ = ⌈ln N/ρ⌉ + 1` for `ρ = 1/(560c)`. -/
noncomputable def DeltaH (c N : ℕ) : ℕ := ⌈Real.log N / rhoH c⌉₊ + 1

/-- `m₀ = ⌈40c ln(2N)⌉`. -/
noncomputable def m0H (c N : ℕ) : ℕ := ⌈40 * c * Real.log (2 * N)⌉₊

theorem m0H_pos {c N : ℕ} (hc : 1 ≤ c) (hN : 1 ≤ N) : 1 ≤ m0H c N := by
  unfold m0H
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : 0 < Real.log (2 * N) := Real.log_pos (by linarith)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))

theorem m0H_le {c N : ℕ} (hN : 1 ≤ N) : (m0H c N : ℝ) ≤ 40 * c * Real.log (2 * N) + 1 := by
  unfold m0H
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- `|𝒥_v| (1 − 1/(40c))^{m₀} < 1`. -/
theorem hitting_numeric_H {c N I : ℕ} (hc : 1 ≤ c) (hN : 1 ≤ N) (hI : I ≤ N) :
    (I : ℝ) * (1 - 1 / (40 * c)) ^ m0H c N < 1 := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hθ1 : 1 / (40 * (c : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h1 : (1 - 1 / (40 * (c : ℝ))) ^ m0H c N ≤ Real.exp (-(1 / (40 * c) * m0H c N)) := by
    calc (1 - 1 / (40 * (c : ℝ))) ^ m0H c N ≤ (Real.exp (-(1 / (40 * c)))) ^ m0H c N :=
          pow_le_pow_left₀ (by linarith)
            (by linarith [Real.add_one_le_exp (-(1 / (40 * (c : ℝ))))]) _
      _ = Real.exp (-(1 / (40 * c) * m0H c N)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have h2 : Real.log (2 * N) ≤ 1 / (40 * c) * m0H c N := by
    have := Nat.le_ceil (40 * c * Real.log (2 * N))
    unfold m0H
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have h3 : Real.exp (-(1 / (40 * c) * m0H c N)) ≤ (2 * (N : ℝ))⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * N), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hI' : (I : ℝ) ≤ N := by exact_mod_cast hI
  calc (I : ℝ) * (1 - 1 / (40 * c)) ^ m0H c N ≤ N * (2 * (N : ℝ))⁻¹ :=
        mul_le_mul hI' (h1.trans h3) (by positivity) (by positivity)
    _ = 1 / 2 := by field_simp
    _ < 1 := by norm_num

/-- The numerical part of the usable pairs for headed pieces (`X = |B°|²/k`). -/
theorem usable_numeric_H {K C X u uv tv tJ e : ℝ} (hK : 0 < K) (hC : 2 ≤ C)
    (hX : K / (4 * C ^ 2) ≤ X) (huv : 153 / 1000 * X ≤ uv) (htv : 192 / 10000 * X / C ≤ tv)
    (he : e ≤ 1 / 100 * X / C) (h1 : uv ≤ u + e) (h2 : tv ≤ tJ + e) (h3 : u ≤ 341 / 1000 * X) :
    37 / 1000 * K / C ^ 2 ≤ u ∧ 1 / (40 * C) * u ≤ tJ := by
  have hC0 : 0 < C := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have he' : e ≤ 5 / 1000 * X := by
    refine he.trans ?_
    rw [div_le_iff₀ hC0]
    nlinarith
  constructor
  · have h4 : 148 / 1000 * X ≤ u := by linarith
    have h5 : 37 / 1000 * K / C ^ 2 ≤ 148 / 1000 * (K / (4 * C ^ 2)) := by
      rw [show 148 / 1000 * (K / (4 * C ^ 2)) = 37 / 1000 * K / C ^ 2 by field_simp; ring]
    nlinarith
  · have h4 : 92 / 10000 * X / C ≤ tJ := by
      have : 192 / 10000 * X / C - 1 / 100 * X / C = 92 / 10000 * X / C := by ring
      linarith
    have h5 : 1 / (40 * C) * u ≤ 341 / 40000 * X / C := by
      rw [show 1 / (40 * C) * u = u / 40 / C by field_simp,
        show 341 / 40000 * X / C = (341 / 1000 * X) / 40 / C by ring]
      apply div_le_div_of_nonneg_right _ hC0.le
      linarith
    have h6 : 341 / 40000 * X / C ≤ 92 / 10000 * X / C :=
      div_le_div_of_nonneg_right (by linarith) hC0.le
    linarith

open Classical in
/-- The usable pairs and hitting sets at every node (headed pieces). -/
theorem oracle_H {q : ℕ} {lab : ι → Fin k → Fin c'} {𝒥 : Finset ι} {Y x : Finset (Fin k)}
    {σ : Finset (Fin k × Fin k)} (hq : 1 ≤ q) (hc : 2 ≤ c) (hk : 0 < k)
    (hgen : GenericH c 𝒥 lab Y x) (hhead : ∀ J ∈ 𝒥, ((headL c (lab J)).card : ℝ) ≤ k / (4 * c))
    (hN : 1 ≤ 𝒥.card) (hσ : IsMatch (Y \ x) (Yᶜ ∩ x) σ)
    (hS : ∀ J ∈ 𝒥, ∀ b ∈ mainL c c', (k : ℝ) / (2 * c) ≤ (blk (lab J) b).card →
      (XT σ (blk (lab J) b) : ℝ) ≤ 341 / 1000 * ((blk (lab J) b).card : ℝ) ^ 2 / k)
    (h38 : ∀ e ∈ events38H c 𝒥 lab Y (rhoH c) 40 (DeltaH c 𝒥.card),
      |((σ ∩ e.1).card : ℝ) - muR (Y \ x) (Yᶜ ∩ x) e.1| < e.2 * muR (Y \ x) (Yᶜ ∩ x) e.1)
    (hP3 : (DeltaH c 𝒥.card : ℝ) ≤ k / (3200 * (c : ℝ) ^ 3))
    (hP4 : (q : ℝ) * (40 * c * Real.log (2 * 𝒥.card) + 1) ≤ 37 / 1000 * k / (c : ℝ) ^ 2) :
    UsableOracle 𝒥 lab Y σ (rhoH c) q (m0H c 𝒥.card) := by
  intro G I j L hI𝒥 hG hdecay hI hL hGL hIL E hEG hE
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hjΔ := depth_lt_w (rhoH_pos (by omega)) (rhoH_le_one (by omega)) (card_pos.mpr hI) hdecay
  have hjΔ' : j ≤ DeltaH c 𝒥.card := hjΔ.le
  have hΔ' : (DeltaH c 𝒥.card : ℝ) ≤ k / (1000 * c) := by
    refine hP3.trans (div_le_div_of_nonneg_left hkR.le (by positivity) ?_)
    nlinarith [pow_pos hc0 2]
  have hj' : (j : ℝ) ≤ k / (1000 * c) := le_trans (by exact_mod_cast hjΔ') hΔ'
  have hρ : rhoH c ≤ 1 / (14 * 40 * c) := by
    unfold rhoH
    rw [show (14 : ℝ) * 40 * c = 560 * c by ring]
  obtain ⟨J₀, hJ₀I, b₀, hb₀m, κp₀, κm₀, M₀, hB₀, hM₀, hMs₀, hRp₀, hRm₀⟩ :=
    anchor_H hc hk hgen hhead hI𝒥 hI hG hj' (by norm_num : (1 : ℝ) ≤ 40) (rhoH_pos (by omega)).le hρ
  subst hGL hIL
  obtain ⟨a, ha⟩ := anchorLH_isSome (c := c) (𝒥 := 𝒥) (lab := lab) (Y := Y) (ρ := rhoH c) (ϑ := 40)
    (L := L) ⟨(J₀, b₀, κp₀, κm₀, M₀), hb₀m, hJ₀I, hB₀, hM₀, hMs₀, hRp₀, hRm₀⟩
  obtain ⟨ham, haI, hB, hM, hMs, hRp, hRm⟩ := anchorLH_spec ha
  have ha𝒥 : a.1 ∈ 𝒥 := hI𝒥 haI
  set G := univ \ cover L with hGdef
  set I := famL 𝒥 lab L with hIdef
  set B := blk (lab a.1) a.2.1 with hBdef
  set W := (B ∩ G) \ a.2.2.2.2 with hWdef
  obtain ⟨hβ, hrem⟩ := core_remH hc hk (hL ▸ hjΔ') hΔ' hB hM
  set β : ℝ := (B.card : ℝ) with hβdef
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hX : (k : ℝ) / (4 * (c : ℝ) ^ 2) ≤ β ^ 2 / k := by
    rw [div_le_div_iff₀ (by positivity) hkR]
    have h := mul_le_mul hβ hβ (by positivity) hβ0.le
    rw [show (k : ℝ) / (2 * c) * (k / (2 * c)) = (k : ℝ) ^ 2 / (4 * (c : ℝ) ^ 2) by
      field_simp; ring] at h
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 4 * (c : ℝ) ^ 2)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  -- the node events hold
  have hLs : L ∈ statesLH c 𝒥 lab Y (rhoH c) 40 (DeltaH c 𝒥.card) := by
    simp only [statesLH, mem_filter, mem_univ, true_and]
    exact ⟨hL ▸ hjΔ', by rw [ha]; rfl⟩
  have hcore : coreW lab L (anchorLH c 𝒥 lab Y (rhoH c) 40 L) = W := by rw [ha]; rfl
  have hev : ∀ oJ ∈ (insert none (𝒥.image some) : Finset (Option ι)),
      ev38 lab W oJ ∈ events38H c 𝒥 lab Y (rhoH c) 40 (DeltaH c 𝒥.card) := by
    intro oJ hoJ
    unfold events38H
    rw [mem_image]
    exact ⟨(L, oJ), mem_product.mpr ⟨hLs, hoJ⟩, by rw [hcore]⟩
  have hUv := h38 _ (hev none (mem_insert_self _ _))
  simp only [ev38] at hUv
  have hmuU := mean_UW_H hc hk hgen ha𝒥 ham hβ hrem
  have hUv' : 153 / 1000 * (β ^ 2 / k) ≤ ((σ ∩ W ×ˢ W).card : ℝ) := by
    have := (abs_lt.mp hUv).1
    have h2 : 153 / 1000 * (β ^ 2 / k) ≤ 9 / 10 * muR (Y \ x) (Yᶜ ∩ x) (W ×ˢ W) := by
      have := mul_le_mul_of_nonneg_left hmuU (by norm_num : (0 : ℝ) ≤ 9 / 10)
      calc 153 / 1000 * (β ^ 2 / k) = 9 / 10 * (17 / 100 * β ^ 2 / k) := by ring
        _ ≤ _ := this
    linarith
  have hTv : ∀ J ∈ I, 192 / 10000 * (β ^ 2 / k) / c ≤
      ((σ ∩ tset (lab J) W).card : ℝ) := by
    intro J hJ
    have hJ𝒥 := hI𝒥 hJ
    have hT := h38 _ (hev (some J) (mem_insert_of_mem (mem_image_of_mem _ hJ𝒥)))
    simp only [ev38] at hT
    have hmuT := mean_TW_H hc hk hgen ha𝒥 ham hβ hrem hJ𝒥 (hhead J hJ𝒥)
    have := (abs_lt.mp hT).1
    have h2 : 192 / 10000 * (β ^ 2 / k) / c ≤ 4 / 5 * muR (Y \ x) (Yᶜ ∩ x) (tset (lab J) W) := by
      have := mul_le_mul_of_nonneg_left hmuT (by norm_num : (0 : ℝ) ≤ 4 / 5)
      calc 192 / 10000 * (β ^ 2 / k) / c = 4 / 5 * (24 / 1000 * β ^ 2 / (c * k)) := by
            field_simp; ring
        _ ≤ _ := this
    linarith
  -- the usable pairs
  set 𝒰 := σ.filter fun π => π.1 ∈ W ∧ π.2 ∈ W ∧ π.1 ∉ E ∧ π.2 ∉ E with h𝒰
  have hWG : W ⊆ G := fun y hy => (mem_inter.mp (mem_sdiff.mp hy).1).2
  have hWB : W ⊆ B := fun y hy => (mem_inter.mp (mem_sdiff.mp hy).1).1
  have hUH : UsableHyp (nodeGraph lab Y G I (rhoH c)) G E 𝒰 a.2.2.1 a.2.2.2.1 := by
    refine ⟨fun π hπ => ?_, fun π hπ => ?_, fun π hπ => ?_, fun π hπ => ?_, fun π hπ => ?_,
      fun π hπ => ?_⟩ <;> rw [h𝒰, mem_filter] at hπ
    · exact hWG hπ.2.1
    · exact hWG hπ.2.2.1
    · exact hπ.2.2.2.1
    · exact hπ.2.2.2.2
    · exact hRp _ (mem_sdiff.mp hπ.2.1).1 (mem_sdiff.mp hπ.2.1).2 (fst_mem_Y hσ hπ.1)
    · exact hRm _ (mem_sdiff.mp hπ.2.2.1).1 (mem_sdiff.mp hπ.2.2.1).2 (snd_not_mem_Y hσ hπ.1)
  -- pairs lost to `E`
  set PW := σ.filter fun π => π.1 ∈ W ∧ π.2 ∈ W with hPW
  set lost := PW.filter fun π => π.1 ∈ E ∨ π.2 ∈ E with hlost
  have hlost_le : (lost.card : ℝ) ≤ 8 * j := by
    have := lost_le hσ PW (filter_subset _ _) E
    exact_mod_cast this.trans hE
  have hPWeq : (σ ∩ W ×ˢ W).card = PW.card := by
    rw [hPW, ← filter_mem_eq_inter]
    congr 1
    exact filter_congr fun π _ => by rw [mem_product]
  have hPU : PW ⊆ 𝒰 ∪ lost := by
    intro π hπ
    by_cases hl : π ∈ lost
    · exact mem_union_right _ hl
    · refine mem_union_left _ ?_
      rw [hlost, mem_filter, not_and, not_or] at hl
      obtain ⟨h1, h2⟩ := hl hπ
      rw [hPW, mem_filter] at hπ
      rw [h𝒰, mem_filter]
      exact ⟨hπ.1, hπ.2.1, hπ.2.2, h1, h2⟩
  have hu1 : ((σ ∩ W ×ˢ W).card : ℝ) ≤ 𝒰.card + lost.card := by
    rw [hPWeq]
    exact_mod_cast (card_le_card hPU).trans (card_union_le _ _)
  have hu2 : (𝒰.card : ℝ) ≤ 341 / 1000 * (β ^ 2 / k) := by
    have hsub : 𝒰 ⊆ σ.filter fun π => π.1 ∈ B ∧ π.2 ∈ B := by
      intro π hπ
      rw [h𝒰, mem_filter] at hπ
      exact mem_filter.mpr ⟨hπ.1, hWB hπ.2.1, hWB hπ.2.2.1⟩
    have h1 : (𝒰.card : ℝ) ≤ XT σ B := by exact_mod_cast card_le_card hsub
    have h2 := hS a.1 ha𝒥 a.2.1 ham hβ
    calc (𝒰.card : ℝ) ≤ XT σ B := h1
      _ ≤ 341 / 1000 * β ^ 2 / k := h2
      _ = 341 / 1000 * (β ^ 2 / k) := by ring
  have hEb : (lost.card : ℝ) ≤ 1 / 100 * (β ^ 2 / k) / c := by
    refine hlost_le.trans ?_
    have hjR : (j : ℝ) ≤ k / (3200 * (c : ℝ) ^ 3) := le_trans (by exact_mod_cast hjΔ') hP3
    have h1 : 8 * (j : ℝ) ≤ 8 * (k / (3200 * (c : ℝ) ^ 3)) := by linarith
    refine h1.trans ?_
    have h2 : 1 / 100 * ((k : ℝ) / (4 * (c : ℝ) ^ 2)) / c ≤ 1 / 100 * (β ^ 2 / k) / c := by
      apply div_le_div_of_nonneg_right _ hc0.le
      exact mul_le_mul_of_nonneg_left hX (by norm_num)
    refine le_trans ?_ h2
    rw [show 8 * ((k : ℝ) / (3200 * (c : ℝ) ^ 3)) = 8 / 3200 * k / (c : ℝ) ^ 3 by ring,
      show 1 / 100 * ((k : ℝ) / (4 * (c : ℝ) ^ 2)) / c = 1 / 400 * k / (c : ℝ) ^ 3 by
        field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hnum := fun (J : ι) (tJ : ℝ) (hT1 : ((σ ∩ tset (lab J) W).card : ℝ) ≤ tJ + lost.card)
      (hT2 : 192 / 10000 * (β ^ 2 / k) / c ≤ ((σ ∩ tset (lab J) W).card : ℝ)) =>
    usable_numeric_H hkR hcR hX hUv' hT2 hEb hu1 hT1 hu2
  have hT : ∀ J ∈ I, 1 / (40 * (c : ℝ)) * 𝒰.card ≤
      (𝒰.filter fun π => lab J π.1 = lab J π.2).card := by
    intro J hJ
    have hsub : σ ∩ tset (lab J) W ⊆ (𝒰.filter fun π => lab J π.1 = lab J π.2) ∪ lost := by
      intro π hπ
      rw [mem_inter] at hπ
      simp only [tset, mem_filter, mem_product] at hπ
      have hπP : π ∈ PW := by
        rw [hPW, mem_filter]
        exact ⟨hπ.1, hπ.2.1.1, hπ.2.1.2⟩
      rcases mem_union.mp (hPU hπP) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨h, hπ.2.2⟩)
      · exact mem_union_right _ h
    have hT1 : ((σ ∩ tset (lab J) W).card : ℝ) ≤
        ((𝒰.filter fun π => lab J π.1 = lab J π.2).card : ℝ) + lost.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    exact (hnum J _ hT1 (hTv J hJ)).2
  have hUbig : 37 / 1000 * (k : ℝ) / (c : ℝ) ^ 2 ≤ 𝒰.card := by
    obtain ⟨J, hJ⟩ := hI
    have hsub : σ ∩ tset (lab J) W ⊆ (𝒰.filter fun π => lab J π.1 = lab J π.2) ∪ lost := by
      intro π hπ
      rw [mem_inter] at hπ
      simp only [tset, mem_filter, mem_product] at hπ
      have hπP : π ∈ PW := by
        rw [hPW, mem_filter]
        exact ⟨hπ.1, hπ.2.1.1, hπ.2.1.2⟩
      rcases mem_union.mp (hPU hπP) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨h, hπ.2.2⟩)
      · exact mem_union_right _ h
    have hT1 : ((σ ∩ tset (lab J) W).card : ℝ) ≤
        ((𝒰.filter fun π => lab J π.1 = lab J π.2).card : ℝ) + lost.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    exact (hnum J _ hT1 (hTv J hJ)).1
  -- the hitting set
  have hqm : q * m0H c 𝒥.card ≤ 𝒰.card := by
    have h1 := m0H_le (c := c) hN
    have h2 : (q : ℝ) * (m0H c 𝒥.card : ℕ) ≤ 𝒰.card := by
      calc (q : ℝ) * (m0H c 𝒥.card : ℕ) ≤ q * (40 * c * Real.log (2 * 𝒥.card) + 1) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
        _ ≤ 37 / 1000 * k / (c : ℝ) ^ 2 := hP4
        _ ≤ 𝒰.card := hUbig
    exact_mod_cast h2
  have h𝒰ne : 𝒰.Nonempty := by
    have : (0 : ℝ) < 𝒰.card := lt_of_lt_of_le (by positivity) hUbig
    exact card_pos.mp (by exact_mod_cast this)
  have hm₀U : m0H c 𝒥.card ≤ 𝒰.card := le_trans (Nat.le_mul_of_pos_left _ hq) hqm
  have hθ1 : 1 / (40 * (c : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨O, hO𝒰, hOcard, hOhit⟩ := hitting_set 𝒰 h𝒰ne I
    (fun J π => lab J π.1 = lab J π.2) (1 / (40 * c)) hθ1 (fun J hJ => hT J hJ)
    (m0H c 𝒥.card) hm₀U (hitting_numeric_H (by omega) hN (card_le_card hI𝒥))
  exact ⟨𝒰, filter_subset _ _, a.2.2.1, a.2.2.2.1, hUH, hqm, O, hO𝒰, hOcard, hOhit⟩

end MwHead

end EpRigidity
