import EpRigidity.Proofs.V4.HeadsBasic

/-!
# Lemma 7.23 (fixed-regime gates are juntas of their head pair)

On the inner problem a gate with `H_x ∩ T = {h}`, `H_y ∩ T ⊆ {h}` reads
`[M x_h + M' y_h + s_T ≥ θ_out]`. By Hoeffding's inequality `|s_T − 𝔼 s_T| < (C/2)√(ln k) σ_T`
outside an event of `μ_{T,out}`-measure at most `2k^{−C²/2}`. An `h'`-move inside `T` changes
`s_T` by `δ_{w°}(ω)`, at most `2h₀‖w°‖_∞ ≤ 2h₀τ‖(w°, v°)‖₂ ≤ (C/4)√(ln k) σ_T` by (R2),
typicality and the lower bound on `t`. So every far configuration keeps its side of the threshold.
For `k = 1` the bound `2k^{−C²/2} = 2` is trivial.
-/

open Finset

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

theorem muG_le_one (T : Finset (Fin k)) (x₀ y₀ : BVec k) (P : BVec k → BVec k → Prop) :
    muG T x₀ y₀ P ≤ 1 := by
  rw [muG_eq]
  unfold prXY
  rw [div_le_one (by positivity)]
  have := card_le_univ (univ.filter fun p : BVec T.card × BVec T.card =>
    P (ext T x₀ p.1) (ext T y₀ p.2))
  rw [Fintype.card_prod, ActLemma.card_bvec] at this
  calc ((univ.filter fun p : BVec T.card × BVec T.card =>
        P (ext T x₀ p.1) (ext T y₀ p.2)).card : ℝ) ≤ ((2 ^ T.card * 2 ^ T.card : ℕ) : ℝ) := by
        exact_mod_cast this
    _ = 4 ^ T.card := by push_cast; rw [← mul_pow]; norm_num

theorem muG_nonneg (T : Finset (Fin k)) (x₀ y₀ : BVec k) (P : BVec k → BVec k → Prop) :
    0 ≤ muG T x₀ y₀ P := by
  unfold muG
  positivity

theorem muG_false (T : Finset (Fin k)) (x₀ y₀ : BVec k) : muG T x₀ y₀ (fun _ _ => False) = 0 := by
  unfold muG
  simp

/-- A configuration at distance more than `D` from the threshold keeps its side under a
perturbation of size at most `D`. -/
theorem side_iff {θ A s E D : ℝ} (hD : D < |θ - A - E|) (hs : |s - E| ≤ D) :
    θ ≤ A + s ↔ θ ≤ A + E := by
  have h0 := abs_nonneg (s - E)
  rcases le_or_gt 0 (θ - A - E) with h | h
  · rw [abs_of_nonneg h] at hD
    have := (abs_le.mp hs).2
    constructor <;> intro h' <;> linarith
  · rw [abs_of_neg h] at hD
    have := (abs_le.mp hs).1
    constructor <;> intro _ <;> linarith

/-- The `μ_{T,out}`-measure of a deviation of `s_T` from its mean (Hoeffding). -/
theorem muG_sT_dev (G : HeadGate k) (T : Finset (Fin k)) (x₀ y₀ : BVec k) (lam : ℝ)
    (hlam : 0 ≤ lam) (hpos : 0 < G.sqT T) :
    muG T x₀ y₀ (fun x y => lam ≤ |sT G T x y - EsT G T|) ≤
      2 * Real.exp (-(2 * lam ^ 2 / G.sqT T)) := by
  rw [muG_eq]
  set a : Fin T.card → ℝ := fun j => G.wo (T.equivFin.symm j) with ha
  set b : Fin T.card → ℝ := fun j => G.vo (T.equivFin.symm j) with hb
  have hsT : ∀ (u v : BVec T.card), sT G T (ext T x₀ u) (ext T y₀ v) =
      ∑ j, a j * bval u j + ∑ j, b j * bval v j := by
    intro u v
    unfold sT
    rw [Finset.sum_add_distrib, sum_T_ext T x₀ u G.wo, sum_T_ext T y₀ v G.vo]
  have hE : EsT G T = (∑ j, a j + ∑ j, b j) / 2 := by
    unfold EsT
    rw [sum_T_reindex T G.wo, sum_T_reindex T G.vo]
  have hV : G.sqT T = ∑ j, (a j ^ 2 + b j ^ 2) := by
    unfold HeadGate.sqT
    rw [sum_T_reindex T (fun i => G.wo i ^ 2 + G.vo i ^ 2)]
  have h := card_abs_tail_pair a b (G.sqT T) lam hpos hV.symm.le hlam
  unfold prXY
  rw [div_le_iff₀ (by positivity)]
  simp only [hsT, hE]
  linarith

/-- The perturbation of `s_T` by a move inside `T`. -/
theorem sT_moveApply (G : HeadGate k) {T I J : Finset (Fin k)} (hIJ : Disjoint I J)
    (hsub : I ∪ J ⊆ T) {x : BVec k} (hx : Applicable I J x) (y : BVec k) :
    sT G T (moveApply I J x) y - sT G T x y = ∑ i ∈ I, G.wo i - ∑ j ∈ J, G.wo j := by
  unfold sT
  rw [← Finset.sum_sub_distrib]
  have e : ∀ i ∈ T, G.wo i * bval (moveApply I J x) i + G.vo i * bval y i -
      (G.wo i * bval x i + G.vo i * bval y i) =
        (if i ∈ I then G.wo i else 0) - (if i ∈ J then G.wo i else 0) := by
    intro i _
    rw [FrameGrid.bval_moveApply hIJ hx]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem]
  rw [Finset.inter_eq_right.mpr (subset_union_left.trans hsub),
    Finset.inter_eq_right.mpr (subset_union_right.trans hsub)]

theorem agreeOut_moveApply {T I J : Finset (Fin k)} (hsub : I ∪ J ⊆ T) {x₀ y₀ x y : BVec k}
    (hag : agreeOut T x₀ y₀ x y) : agreeOut T x₀ y₀ (moveApply I J x) y := by
  intro i hi
  have hiI : i ∉ I := fun h => hi (hsub (mem_union_left J h))
  have hiJ : i ∉ J := fun h => hi (hsub (mem_union_right I h))
  refine ⟨?_, (hag i hi).2⟩
  rw [FrameBasic.moveApply_other x hiI hiJ]
  exact (hag i hi).1

theorem abs_delta_le {I J : Finset (Fin k)} {u : Fin k → ℝ} {B : ℝ} (hB : ∀ i, |u i| ≤ B)
    {h' : ℕ} (hm : IsMove h' I J) : |∑ i ∈ I, u i - ∑ j ∈ J, u j| ≤ 2 * h' * B := by
  have h1 : |∑ i ∈ I, u i| ≤ h' * B := by
    calc |∑ i ∈ I, u i| ≤ ∑ i ∈ I, |u i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum fun i _ => hB i
      _ = h' * B := by rw [Finset.sum_const, hm.1, nsmul_eq_mul]
  have h2 : |∑ j ∈ J, u j| ≤ h' * B := by
    calc |∑ j ∈ J, u j| ≤ ∑ j ∈ J, |u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ J, B := Finset.sum_le_sum fun i _ => hB i
      _ = h' * B := by rw [Finset.sum_const, hm.2.1, nsmul_eq_mul]
  calc |∑ i ∈ I, u i - ∑ j ∈ J, u j| ≤ |∑ i ∈ I, u i| + |∑ j ∈ J, u j| := abs_sub _ _
    _ ≤ _ := by linarith

/-- The move perturbation is at most `(C/4)√(ln k) σ_T`. -/
theorem move_pert_le {q t : ℕ} {τ C N σ : ℝ} (hk : 2 ≤ k) (hC : 1 ≤ C) (hτ : 0 < τ)
    (hN : 0 ≤ N) (hσ : 0 ≤ σ)
    (ht : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t)
    (htyp : t / (2 * k) * N ^ 2 ≤ σ ^ 2) :
    2 * ((q / 2 : ℕ) : ℝ) * (τ * N) ≤ C / 4 * Real.sqrt (Real.log k) * σ := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog : 0 < Real.log k := Real.log_pos hk1
  have hC2 : 0 < C ^ 2 * Real.log k := by positivity
  rw [div_le_iff₀ hC2] at ht
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at htyp
  set h0 : ℝ := ((q / 2 : ℕ) : ℝ)
  have h0n : 0 ≤ h0 := Nat.cast_nonneg _
  have hsq : (2 * h0 * (τ * N)) ^ 2 ≤ (C / 4 * Real.sqrt (Real.log k) * σ) ^ 2 := by
    have e : (C / 4 * Real.sqrt (Real.log k) * σ) ^ 2 = C ^ 2 / 16 * Real.log k * σ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hlog.le]
      ring
    rw [e]
    -- `C² ln k · 2kσ² ≥ C² ln k · t N² ≥ 128 h₀² τ² k N²`
    have h1 : 128 * h0 ^ 2 * τ ^ 2 * k * N ^ 2 ≤ C ^ 2 * Real.log k * (2 * k * σ ^ 2) := by
      calc 128 * h0 ^ 2 * τ ^ 2 * k * N ^ 2 ≤ t * (C ^ 2 * Real.log k) * N ^ 2 :=
            mul_le_mul_of_nonneg_right ht (sq_nonneg N)
        _ = C ^ 2 * Real.log k * (t * N ^ 2) := by ring
        _ ≤ C ^ 2 * Real.log k * (2 * k * σ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hC2.le
    nlinarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

end Heads

open Heads TP Classical

/-- **Lemma 7.23.** -/
theorem tp_lem_kh_fixed_holds : tp_lem_kh_fixed := by
  intro q k K t τ C G T h x₀ y₀ hq hK hτ hτ1 hC ht hG hx hy htyp hfix
  -- `k = 1`: the bound is `2`
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hk1 : k = 1 := by
      have : 0 < k := Fin.pos h
      omega
    refine ⟨fun _ _ => True, ?_, fun x y _ hX => absurd trivial hX⟩
    subst hk1
    rw [Nat.cast_one, Real.one_rpow]
    linarith [muG_le_one T x₀ y₀ (fun _ _ => True)]
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hlog : 0 < Real.log k := Real.log_pos hk1
  have hkpow : 0 < (k : ℝ) ^ (-(C ^ 2 / 2)) := Real.rpow_pos_of_pos (by linarith) _
  have hhT : h ∈ T := (mem_inter.mp (hx.symm ▸ mem_singleton_self h : h ∈ G.Hx ∩ T)).2
  have hhX : h ∈ G.Hx := (mem_inter.mp (hx.symm ▸ mem_singleton_self h : h ∈ G.Hx ∩ T)).1
  -- the case `σ_T = 0`
  by_cases hσ : sigT G T = 0
  · have hsq : G.sqT T = 0 := by rw [← sigT_sq, hσ]; ring
    have hzero : ∀ i ∈ T, G.wo i = 0 ∧ G.vo i = 0 := by
      intro i hi
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hsq i hi
      constructor <;> nlinarith [sq_nonneg (G.wo i), sq_nonneg (G.vo i)]
    have hs0 : ∀ x y, sT G T x y = 0 := by
      intro x y
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [(hzero i hi).1, (hzero i hi).2]
      ring
    have hE0 : EsT G T = 0 := by
      unfold EsT
      rw [Finset.sum_eq_zero fun i hi => (hzero i hi).1,
        Finset.sum_eq_zero fun i hi => (hzero i hi).2]
      ring
    refine ⟨fun _ _ => False, by rw [muG_false]; positivity, fun x y hag _ => ⟨?_, ?_⟩⟩
    · rw [fires_iff G hx hy hag, ellG_iff, hs0, hE0]
    · intro h' I J _ _ hm hsub _
      rw [fires_iff G hx hy (agreeOut_moveApply hsub hag), ellG_iff, hs0, hE0]
  -- the case `σ_T > 0`: every configuration is far
  have hfar : ∀ a b : Fin 2, IsFar C G T h x₀ y₀ a b := hfix.resolve_left hσ
  have hσpos : 0 < sigT G T := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hσ)
  have hsqpos : 0 < G.sqT T := by rw [← sigT_sq]; positivity
  have htail : G.tail ≠ 0 := by
    intro h0
    have : G.sqT univ = 0 := by rw [sqT_univ_eq, h0]; simp
    have := sqT_le_univ G T
    linarith
  have htyp' : t / (2 * k) * G.sqT univ ≤ G.sqT T := (htyp.resolve_left htail).1
  set σ := sigT G T with hσdef
  set N := Real.sqrt (G.sqT univ) with hNdef
  have hN2 : N ^ 2 = G.sqT univ := Real.sq_sqrt (sqT_nonneg G univ)
  have hσ2 : σ ^ 2 = G.sqT T := sigT_sq G T
  have hcoord := tail_coord_le hG ⟨h, hhX⟩ htail
  have hpert := move_pert_le (q := q) hk hC hτ (Real.sqrt_nonneg _) hσpos.le ht
    (by rw [hN2, hσ2]; exact htyp')
  set lam := C / 2 * Real.sqrt (Real.log k) * σ with hlam
  have hlam0 : 0 ≤ lam := by positivity
  refine ⟨fun x y => lam ≤ |sT G T x y - EsT G T|, ?_, ?_⟩
  · -- Hoeffding
    refine (muG_sT_dev G T x₀ y₀ lam hlam0 hsqpos).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 2
    rw [hlam, mul_pow, mul_pow, Real.sq_sqrt hlog.le, hσ2]
    field_simp
  · intro x y hag hX
    simp only [not_le] at hX
    have hD : ∀ a b : Fin 2, C * Real.sqrt (Real.log k) * σ <
        |thetaOut G T x₀ y₀ - (((a : ℕ) : ℝ) * G.g.w h + ((b : ℕ) : ℝ) * Mpr G h) - EsT G T| := by
      intro a b
      have := hfar a b
      unfold IsFar at this
      convert this using 2
      ring
    have hlamle : lam ≤ C * Real.sqrt (Real.log k) * σ := by
      rw [hlam]
      have : 0 ≤ C * Real.sqrt (Real.log k) * σ := by positivity
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [fires_iff G hx hy hag, ellG_iff]
      exact side_iff (hD (x h) (y h)) (hX.le.trans hlamle)
    · intro h' I J hh1 hh2 hm hsub happ
      rw [fires_iff G hx hy (agreeOut_moveApply hsub hag)]
      show _ ↔ thetaOut G T x₀ y₀ ≤ bval (moveApply I J x) h * G.g.w h + bval y h * Mpr G h +
        EsT G T
      refine side_iff (hD (moveApply I J x h) (y h)) ?_
      have hdiff := sT_moveApply G hm.2.2 hsub happ y
      have hB : |∑ i ∈ I, G.wo i - ∑ j ∈ J, G.wo j| ≤ 2 * h' * (τ * N) :=
        abs_delta_le (fun i => (hcoord i).1) hm
      have hh' : 2 * (h' : ℝ) * (τ * N) ≤ 2 * ((q / 2 : ℕ) : ℝ) * (τ * N) := by
        have : (h' : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hh2
        have : 0 ≤ τ * N := by positivity
        nlinarith
      have e : sT G T (moveApply I J x) y - EsT G T =
          (sT G T x y - EsT G T) + (∑ i ∈ I, G.wo i - ∑ j ∈ J, G.wo j) := by
        rw [← hdiff]
        ring
      rw [e]
      calc |(sT G T x y - EsT G T) + (∑ i ∈ I, G.wo i - ∑ j ∈ J, G.wo j)|
          ≤ |sT G T x y - EsT G T| + |∑ i ∈ I, G.wo i - ∑ j ∈ J, G.wo j| := abs_add_le _ _
        _ ≤ lam + C / 4 * Real.sqrt (Real.log k) * σ := by linarith
        _ ≤ C * Real.sqrt (Real.log k) * σ := by
            rw [hlam]
            have : 0 ≤ C * Real.sqrt (Real.log k) * σ := by positivity
            nlinarith

end EpRigidity
