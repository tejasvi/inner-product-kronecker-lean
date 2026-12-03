import EpRigidity.Proofs.V4.HeadsRem3

/-!
# Remark 7.25(c2): the two flatness lower bounds

Among the `K + 1` coordinates `ϱ(0), …, ϱ(K)` one is kept by `H_y` (`|H_y| ≤ K`); the first kept one,
`ϱ(n₀)`, carries the largest weight `(n₀ + 1)^{−α}` of `v°`, and all smaller indices are removed.
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

/-- The first index whose weight is kept. -/
theorem exists_first_kept {K : ℕ} (ϱ : Equiv.Perm (Fin k)) (Hy : Finset (Fin k)) (hK : K + 1 ≤ k)
    (hHy : Hy.card ≤ K) :
    ∃ n₀ : Fin k, (n₀ : ℕ) ≤ K ∧ ϱ n₀ ∉ Hy ∧ ∀ m : Fin k, m < n₀ → ϱ m ∈ Hy := by
  set S := univ.filter fun m : Fin k => (m : ℕ) ≤ K ∧ ϱ m ∉ Hy with hS
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hall : ∀ m : Fin k, (m : ℕ) ≤ K → ϱ m ∈ Hy := by
      intro m hm
      by_contra hc
      exact hemp (mem_univ m) ⟨hm, hc⟩
    have hinj : Set.InjOn (fun i : Fin (K + 1) => ϱ ⟨i, by omega⟩) (univ : Finset (Fin (K + 1))) := by
      intro i _ j _ hij
      have := ϱ.injective hij
      simp only [Fin.mk.injEq] at this
      exact Fin.ext this
    have hmaps : ∀ i ∈ (univ : Finset (Fin (K + 1))), (fun i : Fin (K + 1) => ϱ ⟨i, by omega⟩) i ∈ Hy :=
      fun i _ => hall _ (by simp only; omega)
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [card_univ, Fintype.card_fin] at this
    omega
  refine ⟨S.min' hne, ?_, ?_, ?_⟩
  · have := S.min'_mem hne
    simp only [hS, mem_filter, mem_univ, true_and] at this
    exact this.1
  · have := S.min'_mem hne
    simp only [hS, mem_filter, mem_univ, true_and] at this
    exact this.2
  · intro m hm
    by_contra hc
    have hmK : (m : ℕ) ≤ K := by
      have h1 : ((S.min' hne : Fin k) : ℕ) ≤ K := (Finset.mem_filter.mp (S.min'_mem hne)).2.1
      have : (m : ℕ) < (S.min' hne : ℕ) := hm
      omega
    have hmS : m ∈ S := by simp only [hS, mem_filter, mem_univ, true_and]; exact ⟨hmK, hc⟩
    exact absurd (S.min'_le m hmS) (not_le.mpr hm)

theorem rpow_neg_sq {x α : ℝ} (hx : 0 ≤ x) : (x ^ (-α)) ^ 2 = x ^ (-(2 * α)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  ring_nf

/-- The sum of squares of the kept weights. -/
theorem sum_sq_kept {α : ℝ} (hα : 1 / 2 < α) (ϱ : Equiv.Perm (Fin k)) (Hy : Finset (Fin k))
    (n₀ : Fin k) (hfirst : ∀ m : Fin k, m < n₀ → ϱ m ∈ Hy) :
    ∑ i, zeroOn Hy (fun i => (((ϱ.symm i : ℕ) : ℝ) + 1) ^ (-α)) i ^ 2 ≤
      ∑ j ∈ Ico (n₀ : ℕ) k, ((j : ℝ) + 1) ^ (-(2 * α)) := by
  have hterm : ∀ m : Fin k, zeroOn Hy (fun i => (((ϱ.symm i : ℕ) : ℝ) + 1) ^ (-α)) (ϱ m) ^ 2 ≤
      if (n₀ : ℕ) ≤ m then (((m : ℕ) : ℝ) + 1) ^ (-(2 * α)) else 0 := by
    intro m
    by_cases hm : (n₀ : ℕ) ≤ m
    · rw [if_pos hm]
      unfold zeroOn
      split_ifs
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
      · simp only [Equiv.symm_apply_apply]
        rw [rpow_neg_sq (by positivity)]
    · rw [if_neg hm]
      have : ϱ m ∈ Hy := hfirst m (by
        show (m : ℕ) < (n₀ : ℕ)
        omega)
      simp [zeroOn, this]
  calc ∑ i, zeroOn Hy (fun i => (((ϱ.symm i : ℕ) : ℝ) + 1) ^ (-α)) i ^ 2
      = ∑ m, zeroOn Hy (fun i => (((ϱ.symm i : ℕ) : ℝ) + 1) ^ (-α)) (ϱ m) ^ 2 :=
        (Equiv.sum_comp ϱ (fun i => zeroOn Hy (fun i => (((ϱ.symm i : ℕ) : ℝ) + 1) ^ (-α)) i ^ 2)).symm
    _ ≤ ∑ m : Fin k, (if (n₀ : ℕ) ≤ m then (((m : ℕ) : ℝ) + 1) ^ (-(2 * α)) else 0) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = ∑ j ∈ range k, (if (n₀ : ℕ) ≤ j then ((j : ℝ) + 1) ^ (-(2 * α)) else 0) :=
        Fin.sum_univ_eq_sum_range (fun j => if (n₀ : ℕ) ≤ j then ((j : ℝ) + 1) ^ (-(2 * α)) else 0) k
    _ = ∑ j ∈ Ico (n₀ : ℕ) k, ((j : ℝ) + 1) ^ (-(2 * α)) := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [mem_filter, mem_range, mem_Ico]
        omega

theorem sum_sq_kept_le_tsum {α : ℝ} (hα : 1 / 2 < α) (ϱ : Equiv.Perm (Fin k))
    (Hy : Finset (Fin k)) (n₀ : Fin k) (hfirst : ∀ m : Fin k, m < n₀ → ϱ m ∈ Hy) :
    ∑ i, zeroOn Hy (fun i => (((ϱ.symm i : ℕ) : ℝ) + 1) ^ (-α)) i ^ 2 ≤
      ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α)) := by
  refine (sum_sq_kept hα ϱ Hy n₀ hfirst).trans ?_
  refine le_trans ?_ (sum_le_tsum_pow hα k)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
    simp only [mem_Ico] at hj
    exact mem_range.mpr hj.2) (fun _ _ _ => by positivity)

theorem nrm2_pairVec (a b : Fin k → ℝ) :
    nrm2 (pairVec a b) = Real.sqrt (∑ i, a i ^ 2 + ∑ i, b i ^ 2) := by
  unfold nrm2
  congr 1
  rw [Fin.sum_univ_add]
  simp only [pairVec, Fin.append_left, Fin.append_right]

theorem sum_sq_wo {M : ℝ} {h : Fin k} {wb : Fin k → ℝ} (hwb : wb h = 0) (Hx : Finset (Fin k)) :
    ∑ i, zeroOn Hx (fun i => (if i = h then M else 0) + wb i) i ^ 2 ≤
      (if h ∈ Hx then 0 else M ^ 2) + ∑ i, wb i ^ 2 := by
  have hterm : ∀ i, zeroOn Hx (fun i => (if i = h then M else 0) + wb i) i ^ 2 ≤
      (if i = h then (if h ∈ Hx then 0 else M ^ 2) else 0) + wb i ^ 2 := by
    intro i
    unfold zeroOn
    by_cases hi : i = h
    · subst hi
      by_cases hX : i ∈ Hx
      · simp [hX, hwb]
      · simp [hX, hwb]
    · by_cases hX : i ∈ Hx
      · simp [hX, hi, sq_nonneg]
      · simp [hX, hi]
  calc ∑ i, zeroOn Hx (fun i => (if i = h then M else 0) + wb i) i ^ 2
      ≤ ∑ i, ((if i = h then (if h ∈ Hx then 0 else M ^ 2) else 0) + wb i ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (if h ∈ Hx then 0 else M ^ 2) + ∑ i, wb i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ h, if_pos (mem_univ h)]

theorem rpow_neg_half {x : ℝ} (hx : 0 < x) : x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
  rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow, inv_eq_one_div]

/-- **Remark 7.25(c2)**. -/
theorem rem_c2 : ∀ (k K : ℕ) (α M θ : ℝ) (h : Fin k) (wb : Fin k → ℝ) (ϱ : Equiv.Perm (Fin k))
      (Hx Hy : Finset (Fin k)), 1 / 2 < α → wb h = 0 → K + 1 ≤ k → Hy.card ≤ K →
    (zeroOn Hy (remKhGate α M θ h wb ϱ).v ≠ 0 ∧
      ∃ i, (1 + (K + 1) / (2 * α - 1)) ^ (-(1 / 2 : ℝ)) *
          nrm2 (zeroOn Hy (remKhGate α M θ h wb ϱ).v) ≤
        |zeroOn Hy (remKhGate α M θ h wb ϱ).v i|) ∧
    (pairVec (zeroOn Hx (remKhGate α M θ h wb ϱ).w) (zeroOn Hy (remKhGate α M θ h wb ϱ).v) ≠ 0 ∧
      ∃ j, (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((K : ℝ) + 1) ^ (-α) *
          (nrm2 wb ^ 2 + ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α))) ^ (-(1 / 2 : ℝ)) *
          nrm2 (pairVec (zeroOn Hx (remKhGate α M θ h wb ϱ).w)
            (zeroOn Hy (remKhGate α M θ h wb ϱ).v)) ≤
        |pairVec (zeroOn Hx (remKhGate α M θ h wb ϱ).w)
          (zeroOn Hy (remKhGate α M θ h wb ϱ).v) j|) := by
  intro k K α M θ h wb ϱ Hx Hy hα hwb hK hHy
  obtain ⟨n₀, hn₀K, hn₀Hy, hfirst⟩ := exists_first_kept ϱ Hy hK hHy
  obtain ⟨vo, hvo⟩ : ∃ vo : Fin k → ℝ, vo = zeroOn Hy (remKhGate α M θ h wb ϱ).v := ⟨_, rfl⟩
  obtain ⟨wo, hwo⟩ : ∃ wo : Fin k → ℝ, wo = zeroOn Hx (remKhGate α M θ h wb ϱ).w := ⟨_, rfl⟩
  rw [← hvo, ← hwo]
  have hvo' : vo = zeroOn Hy (fun i => (((ϱ.symm i : ℕ) : ℝ) + 1) ^ (-α)) := hvo
  have hwo' : wo = zeroOn Hx (fun i => (if i = h then M else 0) + wb i) := hwo
  set a : ℝ := ((n₀ : ℕ) : ℝ) + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; have : (0 : ℝ) ≤ ((n₀ : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
  have ha0 : 0 < a := by linarith
  have haK : a ≤ (K : ℝ) + 1 := by rw [ha]; have : ((n₀ : ℕ) : ℝ) ≤ K := by exact_mod_cast hn₀K
                                   linarith
  have hvn : vo (ϱ n₀) = a ^ (-α) := by
    rw [hvo']
    simp [zeroOn, hn₀Hy, ha]
  have hP : 0 < a ^ (-α) := Real.rpow_pos_of_pos ha0 _
  have hs1 : 0 < 2 * α - 1 := by linarith
  -- the kept weights
  have hsq : ∑ i, vo i ^ 2 ≤ a ^ (-(2 * α)) * (1 + a / (2 * α - 1)) := by
    rw [hvo']
    refine (sum_sq_kept hα ϱ Hy n₀ hfirst).trans ?_
    have := tail_sum_bound (s := 2 * α) (by linarith) (n₀ : ℕ) k
    rw [ha]
    convert this using 3
  have hsqt : ∑ i, vo i ^ 2 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α)) := by
    rw [hvo']
    exact sum_sq_kept_le_tsum hα ϱ Hy n₀ hfirst
  have hvne : vo ≠ 0 := by
    intro h0
    have := congrFun h0 (ϱ n₀)
    rw [hvn] at this
    simp only [Pi.zero_apply] at this
    linarith
  have hKa : ((K : ℝ) + 1) ^ (-α) ≤ a ^ (-α) := Real.rpow_le_rpow_of_nonpos ha0 haK (by linarith)
  have hK1 : ((K : ℝ) + 1) ^ (-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hK0 : 0 ≤ ((K : ℝ) + 1) ^ (-α) := by positivity
  refine ⟨⟨hvne, ϱ n₀, ?_⟩, ⟨?_, ?_⟩⟩
  · -- the `y`-tail
    set Q : ℝ := 1 + ((K : ℝ) + 1) / (2 * α - 1) with hQ
    have hQ0 : 0 < Q := by positivity
    have hsqQ : ∑ i, vo i ^ 2 ≤ a ^ (-(2 * α)) * Q := by
      refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hQ]
      have : a / (2 * α - 1) ≤ ((K : ℝ) + 1) / (2 * α - 1) :=
        div_le_div_of_nonneg_right haK hs1.le
      linarith
    have hnrm : nrm2 vo ≤ a ^ (-α) * Real.sqrt Q := by
      unfold nrm2
      have e : a ^ (-(2 * α)) * Q = (a ^ (-α) * Real.sqrt Q) ^ 2 := by
        rw [mul_pow, rpow_neg_sq ha0.le, Real.sq_sqrt hQ0.le]
      rw [e] at hsqQ
      calc Real.sqrt (∑ i, vo i ^ 2) ≤ Real.sqrt ((a ^ (-α) * Real.sqrt Q) ^ 2) :=
            Real.sqrt_le_sqrt hsqQ
        _ = a ^ (-α) * Real.sqrt Q := Real.sqrt_sq (by positivity)
    rw [hvn, abs_of_pos hP, rpow_neg_half hQ0]
    have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ0
    calc 1 / Real.sqrt Q * nrm2 vo ≤ 1 / Real.sqrt Q * (a ^ (-α) * Real.sqrt Q) :=
          mul_le_mul_of_nonneg_left hnrm (by positivity)
      _ = a ^ (-α) := by field_simp
  · -- the joint tail is nonzero
    intro h0
    have := congrFun h0 (Fin.natAdd k (ϱ n₀))
    simp only [pairVec, Fin.append_right, Pi.zero_apply] at this
    rw [hvn] at this
    linarith
  · -- the joint tail
    set Sinf : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * α)) with hS
    have hS1 : 1 ≤ Sinf := one_le_tsum_pow hα
    set W2 : ℝ := ∑ i, wb i ^ 2 with hW2
    have hW20 : 0 ≤ W2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hnw : nrm2 wb ^ 2 = W2 := by unfold nrm2; rw [Real.sq_sqrt hW20]
    rw [hnw]
    set B : ℝ := W2 + Sinf with hB
    have hB1 : 1 ≤ B := by linarith
    have hB0 : 0 < B := by linarith
    have hwsq := sum_sq_wo (M := M) hwb Hx
    rw [← hwo'] at hwsq
    rw [nrm2_pairVec, rpow_neg_half hB0, rpow_neg_half (by norm_num : (0 : ℝ) < 2)]
    set V : ℝ := ∑ i, vo i ^ 2 with hV
    set W : ℝ := ∑ i, wo i ^ 2 with hW
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB0
    have hcoef : 1 / Real.sqrt 2 * ((K : ℝ) + 1) ^ (-α) * (1 / Real.sqrt B) =
        ((K : ℝ) + 1) ^ (-α) / (Real.sqrt 2 * Real.sqrt B) := by field_simp
    rw [hcoef]
    by_cases hX : h ∈ Hx
    · -- `h ∈ H_x`: the norm is at most `√B`
      rw [if_pos hX] at hwsq
      refine ⟨Fin.natAdd k (ϱ n₀), ?_⟩
      simp only [pairVec, Fin.append_right]
      rw [hvn, abs_of_pos hP]
      have hT : Real.sqrt (W + V) ≤ Real.sqrt B := Real.sqrt_le_sqrt (by linarith)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h1 : ((K : ℝ) + 1) ^ (-α) * Real.sqrt (W + V) ≤ ((K : ℝ) + 1) ^ (-α) * Real.sqrt B :=
        mul_le_mul_of_nonneg_left hT hK0
      have h2 : 1 ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have h3 : ((K : ℝ) + 1) ^ (-α) * Real.sqrt B ≤ a ^ (-α) * (Real.sqrt 2 * Real.sqrt B) := by
        have : ((K : ℝ) + 1) ^ (-α) ≤ a ^ (-α) * Real.sqrt 2 := by nlinarith
        nlinarith
      linarith
    · rw [if_neg hX] at hwsq
      by_cases hMB : M ^ 2 ≤ B
      · -- the norm is at most `√2 √B`
        refine ⟨Fin.natAdd k (ϱ n₀), ?_⟩
        simp only [pairVec, Fin.append_right]
        rw [hvn, abs_of_pos hP]
        have hT : Real.sqrt (W + V) ≤ Real.sqrt 2 * Real.sqrt B := by
          rw [← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have h1 : ((K : ℝ) + 1) ^ (-α) * Real.sqrt (W + V) ≤
            ((K : ℝ) + 1) ^ (-α) * (Real.sqrt 2 * Real.sqrt B) := mul_le_mul_of_nonneg_left hT hK0
        have h2 : ((K : ℝ) + 1) ^ (-α) * (Real.sqrt 2 * Real.sqrt B) ≤
            a ^ (-α) * (Real.sqrt 2 * Real.sqrt B) := mul_le_mul_of_nonneg_right hKa (by positivity)
        linarith
      · -- the head coordinate
        push Not at hMB
        refine ⟨Fin.castAdd k h, ?_⟩
        simp only [pairVec, Fin.append_left]
        have hwh : wo h = M := by
          rw [hwo']
          simp [zeroOn, hX, hwb]
        rw [hwh]
        have hT : Real.sqrt (W + V) ≤ Real.sqrt 2 * |M| := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hsB1 : 1 ≤ Real.sqrt B := by
          rw [Real.le_sqrt (by norm_num) hB0.le]
          linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have h1 : ((K : ℝ) + 1) ^ (-α) * Real.sqrt (W + V) ≤ 1 * (Real.sqrt 2 * |M|) := by
          have := mul_le_mul hK1 hT (Real.sqrt_nonneg _) zero_le_one
          linarith
        have h2 : 1 * (Real.sqrt 2 * |M|) ≤ |M| * (Real.sqrt 2 * Real.sqrt B) := by
          have hM0 : 0 ≤ |M| := abs_nonneg M
          have : Real.sqrt 2 * |M| ≤ Real.sqrt 2 * |M| * Real.sqrt B :=
            le_mul_of_one_le_right (by positivity) hsB1
          linarith
        linarith

end Heads

end EpRigidity
