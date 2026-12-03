import EpRigidity.Statements.S7Heads
import EpRigidity.Proofs.V4.ActLemma
import EpRigidity.Proofs.V4.FrameGrid
import EpRigidity.Proofs.M.Chernoff

/-!
# Bounded heads: tools

* Hoeffding's inequality on the cube in counting form: for `u ∈ ℝ^n`, `V ≥ ‖u‖₂²`, `V > 0` and
  `λ ≥ 0`, at most `2 · 2^n e^{−2λ²/V}` vectors `x` have `|⟨u, x⟩ − (∑ u_i)/2| ≥ λ`
  (exponential moment `∑_x e^{s⟨u,x⟩} = ∏_i (1 + e^{s u_i})` and
  `(1 + e^s)/2 ≤ e^{s/2 + s²/8}`); the version for pairs `(x, y)`.
* The uniform measure on `(x_T, y_T)` with a fixed outside is the uniform measure on
  `{0,1}^{|T|} × {0,1}^{|T|}` (`muG_eq`), via the extension `ext T x₀ a` of `a ∈ {0,1}^{|T|}` by `x₀`.
* The decomposition of a gate with `H_x ∩ T = {h}`, `H_y ∩ T ⊆ {h}` on the inner problem:
  `⟨w,x⟩ + ⟨v,y⟩ = θ − θ_out + M x_h + M' y_h + s_T(x, y)`.
* The claims after Definition 7.21.
-/

open Finset

namespace EpRigidity

namespace Heads

open TP Classical

/-! ## Hoeffding's inequality on the cube -/

theorem sum_exp_inner {n : ℕ} (u : Fin n → ℝ) (s : ℝ) :
    ∑ x : BVec n, Real.exp (s * ∑ i, u i * bval x i) = ∏ i, (1 + Real.exp (s * u i)) := by
  have h1 : ∀ x : BVec n, Real.exp (s * ∑ i, u i * bval x i) =
      ∏ i, Real.exp (s * (u i * (((x i : Fin 2) : ℕ) : ℝ))) := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum]
    rfl
  simp only [h1]
  have h2 := Fintype.prod_sum (fun (i : Fin n) (c : Fin 2) => Real.exp (s * (u i * ((c : ℕ) : ℝ))))
  rw [← h2]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp

theorem card_upper_tail {n : ℕ} (u : Fin n → ℝ) (V lam : ℝ) (hV : 0 < V)
    (huV : ∑ i, u i ^ 2 ≤ V) (hlam : 0 ≤ lam) :
    ((univ.filter fun x : BVec n => (∑ i, u i) / 2 + lam ≤ ∑ i, u i * bval x i).card : ℝ) ≤
      2 ^ n * Real.exp (-(2 * lam ^ 2 / V)) := by
  set s := 4 * lam / V with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 := ThmM.card_le_sum_exp (fun x : BVec n => ∑ i, u i * bval x i)
    ((∑ i, u i) / 2 + lam) s hs0
  rw [sum_exp_inner] at h1
  have hb : ∀ i, 1 + Real.exp (s * u i) ≤ 2 * Real.exp (s * u i / 2 + (s * u i) ^ 2 / 8) := by
    intro i
    have := ThmM.one_add_exp_half_le (s * u i)
    linarith
  have h2 : ∏ i, (1 + Real.exp (s * u i)) ≤
      2 ^ n * Real.exp (s * (∑ i, u i) / 2 + s ^ 2 * (∑ i, u i ^ 2) / 8) := by
    calc ∏ i, (1 + Real.exp (s * u i))
        ≤ ∏ i, (2 * Real.exp (s * u i / 2 + (s * u i) ^ 2 / 8)) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hb i)
      _ = 2 ^ n * Real.exp (∑ i, (s * u i / 2 + (s * u i) ^ 2 / 8)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
            Real.exp_sum]
      _ = _ := by
          congr 2
          have e : ∀ i, s * u i / 2 + (s * u i) ^ 2 / 8 = s / 2 * u i + s ^ 2 / 8 * u i ^ 2 :=
            fun i => by ring
          simp_rw [e]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
  have h3 : s ^ 2 * (∑ i, u i ^ 2) / 8 ≤ s ^ 2 * V / 8 := by
    have : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith
  have hexp : Real.exp (s * (∑ i, u i) / 2 + s ^ 2 * (∑ i, u i ^ 2) / 8) ≤
      Real.exp (s * ((∑ i, u i) / 2 + lam)) * Real.exp (-(2 * lam ^ 2 / V)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have e : s * ((∑ i, u i) / 2 + lam) + -(2 * lam ^ 2 / V) =
        s * (∑ i, u i) / 2 + s ^ 2 * V / 8 := by
      rw [hs]
      field_simp
      ring
    linarith
  have hpos : 0 < Real.exp (s * ((∑ i, u i) / 2 + lam)) := Real.exp_pos _
  have h4 : ((univ.filter fun x : BVec n => (∑ i, u i) / 2 + lam ≤ ∑ i, u i * bval x i).card : ℝ) *
      Real.exp (s * ((∑ i, u i) / 2 + lam)) ≤
      2 ^ n * Real.exp (-(2 * lam ^ 2 / V)) * Real.exp (s * ((∑ i, u i) / 2 + lam)) := by
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ 2 ^ n * (Real.exp (s * ((∑ i, u i) / 2 + lam)) * Real.exp (-(2 * lam ^ 2 / V))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h4 hpos

/-- **Hoeffding's inequality on the cube** (counting form). -/
theorem card_abs_tail {n : ℕ} (u : Fin n → ℝ) (V lam : ℝ) (hV : 0 < V)
    (huV : ∑ i, u i ^ 2 ≤ V) (hlam : 0 ≤ lam) :
    ((univ.filter fun x : BVec n => lam ≤ |∑ i, u i * bval x i - (∑ i, u i) / 2|).card : ℝ) ≤
      2 * 2 ^ n * Real.exp (-(2 * lam ^ 2 / V)) := by
  have hup := card_upper_tail u V lam hV huV hlam
  have hlo := card_upper_tail (fun i => -u i) V lam hV (by simpa using huV) hlam
  have hsub : (univ.filter fun x : BVec n => lam ≤ |∑ i, u i * bval x i - (∑ i, u i) / 2|) ⊆
      (univ.filter fun x : BVec n => (∑ i, u i) / 2 + lam ≤ ∑ i, u i * bval x i) ∪
      (univ.filter fun x : BVec n => (∑ i, -u i) / 2 + lam ≤ ∑ i, -u i * bval x i) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
    simp only [neg_mul, Finset.sum_neg_distrib]
    rcases le_abs'.mp hx with h | h
    · right; linarith
    · left; linarith
  have := (card_le_card hsub).trans (card_union_le _ _)
  have h' : ((univ.filter fun x : BVec n => lam ≤ |∑ i, u i * bval x i - (∑ i, u i) / 2|).card : ℝ)
      ≤ ((univ.filter fun x : BVec n => (∑ i, u i) / 2 + lam ≤ ∑ i, u i * bval x i).card : ℝ) +
        ((univ.filter fun x : BVec n => (∑ i, -u i) / 2 + lam ≤ ∑ i, -u i * bval x i).card : ℝ) := by
    exact_mod_cast this
  linarith

/-- Hoeffding's inequality for pairs `(x, y)`. -/
theorem card_abs_tail_pair {m : ℕ} (a b : Fin m → ℝ) (V lam : ℝ) (hV : 0 < V)
    (hab : ∑ i, (a i ^ 2 + b i ^ 2) ≤ V) (hlam : 0 ≤ lam) :
    ((univ.filter fun z : BVec m × BVec m =>
        lam ≤ |∑ i, a i * bval z.1 i + ∑ i, b i * bval z.2 i - (∑ i, a i + ∑ i, b i) / 2|).card : ℝ)
      ≤ 2 * 4 ^ m * Real.exp (-(2 * lam ^ 2 / V)) := by
  set u : Fin (m + m) → ℝ := pairVec a b with hu
  have hsum : ∑ j, u j = ∑ i, a i + ∑ i, b i := by
    rw [hu, Fin.sum_univ_add]
    simp only [pairVec, Fin.append_left, Fin.append_right]
  have hsq : ∑ j, u j ^ 2 = ∑ i, (a i ^ 2 + b i ^ 2) := by
    rw [hu, Fin.sum_univ_add, Finset.sum_add_distrib]
    simp only [pairVec, Fin.append_left, Fin.append_right]
  have hcube := card_abs_tail u V lam hV (hsq ▸ hab) hlam
  have himg : ((univ.filter fun z : BVec m × BVec m =>
        lam ≤ |∑ i, a i * bval z.1 i + ∑ i, b i * bval z.2 i - (∑ i, a i + ∑ i, b i) / 2|).image
        fun z => (Fin.append z.1 z.2 : BVec (m + m))) ⊆
      univ.filter fun x : BVec (m + m) => lam ≤ |∑ i, u i * bval x i - (∑ i, u i) / 2| := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hu, ActLemma.sum_pairVec_append, ← hu, hsum]
    exact hz
  have hc := card_le_card himg
  rw [card_image_of_injective _ ActLemma.pair_append_injective] at hc
  have h4 : (2 : ℝ) ^ (m + m) = 4 ^ m := by
    rw [pow_add, ← mul_pow]
    norm_num
  calc _ ≤ ((univ.filter fun x : BVec (m + m) =>
          lam ≤ |∑ i, u i * bval x i - (∑ i, u i) / 2|).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := hcube
    _ = _ := by rw [h4]

/-! ## The uniform measure on `(x_T, y_T)` with a fixed outside -/

variable {k : ℕ}

/-- `a ∈ {0,1}^{|T|}` on `T` and `x₀` off `T`. -/
noncomputable def ext (T : Finset (Fin k)) (x₀ : BVec k) (a : BVec T.card) : BVec k :=
  fun i => if h : i ∈ T then a (T.equivFin ⟨i, h⟩) else x₀ i

/-- The restriction of `x` to `T`. -/
noncomputable def res (T : Finset (Fin k)) (x : BVec k) : BVec T.card := fun j => x (T.equivFin.symm j)

theorem ext_out (T : Finset (Fin k)) (x₀ : BVec k) (a : BVec T.card) {i : Fin k} (hi : i ∉ T) :
    ext T x₀ a i = x₀ i := by
  simp [ext, hi]

theorem ext_symm (T : Finset (Fin k)) (x₀ : BVec k) (a : BVec T.card) (j : Fin T.card) :
    ext T x₀ a (T.equivFin.symm j) = a j := by
  simp [ext]

theorem ext_res (T : Finset (Fin k)) (x₀ x : BVec k) (hx : ∀ i, i ∉ T → x i = x₀ i) :
    ext T x₀ (res T x) = x := by
  funext i
  by_cases hi : i ∈ T
  · simp [ext, res, hi]
  · simp [ext, hi, hx i hi]

theorem res_ext (T : Finset (Fin k)) (x₀ : BVec k) (a : BVec T.card) : res T (ext T x₀ a) = a := by
  funext j
  simp only [res]
  exact ext_symm T x₀ a j

theorem card_agree_filter (T : Finset (Fin k)) (x₀ y₀ : BVec k) (P : BVec k → BVec k → Prop) :
    (univ.filter fun z : BVec k × BVec k => agreeOut T x₀ y₀ z.1 z.2 ∧ P z.1 z.2).card =
      (univ.filter fun z : BVec T.card × BVec T.card => P (ext T x₀ z.1) (ext T y₀ z.2)).card := by
  symm
  refine Finset.card_nbij' (fun z => (ext T x₀ z.1, ext T y₀ z.2))
    (fun z => (res T z.1, res T z.2)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨fun i hi => ⟨ext_out T x₀ z.1 hi, ext_out T y₀ z.2 hi⟩, hz⟩
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    rw [ext_res T x₀ z.1 (fun i hi => (hz.1 i hi).1), ext_res T y₀ z.2 (fun i hi => (hz.1 i hi).2)]
    exact hz.2
  · intro z _
    simp only [res_ext]
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
    simp only
    rw [ext_res T x₀ z.1 (fun i hi => (hz.1 i hi).1), ext_res T y₀ z.2 (fun i hi => (hz.1 i hi).2)]

/-- The uniform measure on `(x_T, y_T)` with the outside of `(x₀, y₀)` is the uniform measure on
`{0,1}^{|T|} × {0,1}^{|T|}`. -/
theorem muG_eq (T : Finset (Fin k)) (x₀ y₀ : BVec k) (P : BVec k → BVec k → Prop) :
    muG T x₀ y₀ P = prXY (fun a b : BVec T.card => P (ext T x₀ a) (ext T y₀ b)) := by
  unfold muG prXY
  rw [card_agree_filter]

theorem agreeOut_symm {T : Finset (Fin k)} {x₀ y₀ x y : BVec k} :
    agreeOut T x₀ y₀ x y ↔ agreeOut T x y x₀ y₀ := by
  unfold agreeOut
  constructor <;> intro h i hi <;> exact ⟨(h i hi).1.symm, (h i hi).2.symm⟩

theorem card_agree (T : Finset (Fin k)) (x y : BVec k) :
    (univ.filter fun z : BVec k × BVec k => agreeOut T x y z.1 z.2).card = 4 ^ T.card := by
  have h := card_agree_filter T x y (fun _ _ => True)
  simp only [and_true] at h
  rw [h, Finset.card_filter]
  simp only [if_true, Finset.sum_const, card_univ, Fintype.card_prod, ActLemma.card_bvec,
    smul_eq_mul, mul_one, ← mul_pow]
  norm_num

/-- Averaging `μ_{T,out}` over the outside gives the uniform measure. -/
theorem sum_muG (T : Finset (Fin k)) (P : BVec k → BVec k → Prop) :
    ∑ z₀ : BVec k × BVec k, muG T z₀.1 z₀.2 P = 4 ^ k * prXY P := by
  unfold muG prXY
  have h4 : (0 : ℝ) < 4 ^ T.card := by positivity
  have hk : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [← Finset.sum_div, mul_div_cancel₀ _ hk, div_eq_iff h4.ne']
  have e1 : ∀ z₀ : BVec k × BVec k,
      ((univ.filter fun z : BVec k × BVec k => agreeOut T z₀.1 z₀.2 z.1 z.2 ∧ P z.1 z.2).card : ℝ) =
        ∑ z : BVec k × BVec k, if agreeOut T z₀.1 z₀.2 z.1 z.2 ∧ P z.1 z.2 then 1 else 0 := by
    intro z₀
    rw [Finset.card_filter]
    push_cast
    rfl
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ z : BVec k × BVec k,
      (∑ z₀ : BVec k × BVec k, if agreeOut T z₀.1 z₀.2 z.1 z.2 ∧ P z.1 z.2 then (1 : ℝ) else 0) =
        if P z.1 z.2 then (4 : ℝ) ^ T.card else 0 := by
    intro z
    by_cases hP : P z.1 z.2
    · simp only [hP, and_true, if_true]
      rw [Finset.sum_boole]
      have hfc : (univ.filter fun x : BVec k × BVec k => agreeOut T x.1 x.2 z.1 z.2) =
          univ.filter fun x : BVec k × BVec k => agreeOut T z.1 z.2 x.1 x.2 :=
        Finset.filter_congr fun x _ => agreeOut_symm
      rw [hfc, card_agree]
      push_cast
      ring
    · simp [hP]
  simp only [e2]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem sum_T_reindex (T : Finset (Fin k)) (f : Fin k → ℝ) :
    ∑ i ∈ T, f i = ∑ j : Fin T.card, f (T.equivFin.symm j) := by
  rw [← Finset.sum_coe_sort T f]
  exact (Equiv.sum_comp T.equivFin.symm (fun i : T => f i)).symm

theorem sum_T_ext (T : Finset (Fin k)) (x₀ : BVec k) (a : BVec T.card) (f : Fin k → ℝ) :
    ∑ i ∈ T, f i * bval (ext T x₀ a) i = ∑ j, f (T.equivFin.symm j) * bval a j := by
  rw [sum_T_reindex T (fun i => f i * bval (ext T x₀ a) i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bval, ext_symm]

/-! ## Gates on the inner problem -/

/-- `s_T(x, y) = ⟨w°|_T, x⟩ + ⟨v°|_T, y⟩`. -/
noncomputable def sT (G : HeadGate k) (T : Finset (Fin k)) (x y : BVec k) : ℝ :=
  ∑ i ∈ T, (G.wo i * bval x i + G.vo i * bval y i)

theorem wo_of_mem {G : HeadGate k} {i : Fin k} (hi : i ∈ G.Hx) : G.wo i = 0 := by
  simp [HeadGate.wo, zeroOn, hi]

theorem wo_of_not_mem {G : HeadGate k} {i : Fin k} (hi : i ∉ G.Hx) : G.wo i = G.g.w i := by
  simp [HeadGate.wo, zeroOn, hi]

theorem vo_of_mem {G : HeadGate k} {i : Fin k} (hi : i ∈ G.Hy) : G.vo i = 0 := by
  simp [HeadGate.vo, zeroOn, hi]

theorem vo_of_not_mem {G : HeadGate k} {i : Fin k} (hi : i ∉ G.Hy) : G.vo i = G.g.v i := by
  simp [HeadGate.vo, zeroOn, hi]

/-- The decomposition of a gate with `H_x ∩ T = {h}` and `H_y ∩ T ⊆ {h}` on the inner problem. -/
theorem decomp (G : HeadGate k) {T : Finset (Fin k)} {h : Fin k} (hx : G.Hx ∩ T = {h})
    (hy : G.Hy ∩ T ⊆ {h}) {x₀ y₀ x y : BVec k} (hag : agreeOut T x₀ y₀ x y) :
    ∑ i, G.g.w i * bval x i + ∑ i, G.g.v i * bval y i =
      (G.g.θ - thetaOut G T x₀ y₀) + bval x h * G.g.w h + bval y h * Mpr G h + sT G T x y := by
  have hhT : h ∈ T := (mem_inter.mp (hx.symm ▸ mem_singleton_self h : h ∈ G.Hx ∩ T)).2
  have hhX : h ∈ G.Hx := (mem_inter.mp (hx.symm ▸ mem_singleton_self h : h ∈ G.Hx ∩ T)).1
  have hw : ∀ i ∈ T, G.g.w i * bval x i =
      G.wo i * bval x i + if i = h then bval x h * G.g.w h else 0 := by
    intro i hi
    by_cases hih : i = h
    · subst hih
      simp [wo_of_mem hhX, mul_comm]
    · have : i ∉ G.Hx := by
        intro hiX
        have : i ∈ G.Hx ∩ T := mem_inter.mpr ⟨hiX, hi⟩
        rw [hx] at this
        exact hih (mem_singleton.mp this)
      simp [wo_of_not_mem this, hih]
  have hv : ∀ i ∈ T, G.g.v i * bval y i =
      G.vo i * bval y i + if i = h then bval y h * Mpr G h else 0 := by
    intro i hi
    by_cases hih : i = h
    · subst hih
      by_cases hiY : i ∈ G.Hy
      · simp [vo_of_mem hiY, Mpr, hiY, mul_comm]
      · simp [vo_of_not_mem hiY, Mpr, hiY]
    · have : i ∉ G.Hy := by
        intro hiY
        have : i ∈ G.Hy ∩ T := mem_inter.mpr ⟨hiY, hi⟩
        exact hih (mem_singleton.mp (hy this))
      simp [vo_of_not_mem this, hih]
  have hsw : ∑ i ∈ T, G.g.w i * bval x i = ∑ i ∈ T, G.wo i * bval x i + bval x h * G.g.w h := by
    rw [Finset.sum_congr rfl hw, Finset.sum_add_distrib, Finset.sum_ite_eq' T h, if_pos hhT]
  have hsv : ∑ i ∈ T, G.g.v i * bval y i = ∑ i ∈ T, G.vo i * bval y i + bval y h * Mpr G h := by
    rw [Finset.sum_congr rfl hv, Finset.sum_add_distrib, Finset.sum_ite_eq' T h, if_pos hhT]
  have hout : ∑ i ∈ univ \ T, (G.g.w i * bval x i + G.g.v i * bval y i) =
      ∑ i ∈ univ \ T, (G.g.w i * bval x₀ i + G.g.v i * bval y₀ i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiT : i ∉ T := (mem_sdiff.mp hi).2
    simp only [bval, (hag i hiT).1, (hag i hiT).2]
  have hsplit : ∑ i, G.g.w i * bval x i + ∑ i, G.g.v i * bval y i =
      ∑ i ∈ univ \ T, (G.g.w i * bval x i + G.g.v i * bval y i) +
        (∑ i ∈ T, G.g.w i * bval x i + ∑ i ∈ T, G.g.v i * bval y i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_sdiff (subset_univ T)]
  rw [hsplit, hout, hsw, hsv]
  unfold thetaOut sT
  simp only [Finset.sum_add_distrib]
  ring

theorem fires_iff (G : HeadGate k) {T : Finset (Fin k)} {h : Fin k} (hx : G.Hx ∩ T = {h})
    (hy : G.Hy ∩ T ⊆ {h}) {x₀ y₀ x y : BVec k} (hag : agreeOut T x₀ y₀ x y) :
    G.g.fires x y ↔
      thetaOut G T x₀ y₀ ≤ bval x h * G.g.w h + bval y h * Mpr G h + sT G T x y := by
  unfold ThrGate.fires
  rw [decomp G hx hy hag]
  constructor <;> intro h <;> linarith

theorem ellG_iff (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k) (x₀ y₀ x y : BVec k) :
    ellG G T h x₀ y₀ (x h) (y h) ↔
      thetaOut G T x₀ y₀ ≤ bval x h * G.g.w h + bval y h * Mpr G h + EsT G T :=
  Iff.rfl

/-! ## Norms of the tail -/

theorem sqT_nonneg (G : HeadGate k) (T : Finset (Fin k)) : 0 ≤ G.sqT T :=
  Finset.sum_nonneg fun i _ => by positivity

theorem sigT_sq (G : HeadGate k) (T : Finset (Fin k)) : sigT G T ^ 2 = G.sqT T :=
  Real.sq_sqrt (sqT_nonneg G T)

theorem sqT_univ_eq (G : HeadGate k) : G.sqT univ = ∑ j, G.tail j ^ 2 := by
  unfold HeadGate.sqT HeadGate.tail
  rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  simp only [pairVec, Fin.append_left, Fin.append_right]

theorem nrm2_tail (G : HeadGate k) : nrm2 G.tail = Real.sqrt (G.sqT univ) := by
  unfold nrm2
  rw [sqT_univ_eq]

theorem tail_castAdd (G : HeadGate k) (i : Fin k) : G.tail (Fin.castAdd k i) = G.wo i := by
  simp only [HeadGate.tail, pairVec, Fin.append_left]

theorem tail_natAdd (G : HeadGate k) (i : Fin k) : G.tail (Fin.natAdd k i) = G.vo i := by
  simp only [HeadGate.tail, pairVec, Fin.append_right]

theorem pairVec_zero : pairVec (0 : Fin k → ℝ) 0 = 0 := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [pairVec, Fin.append_left, Fin.append_right, Pi.zero_apply]

theorem sqT_univ_pos (G : HeadGate k) (h : G.tail ≠ 0) : 0 < G.sqT univ := by
  rw [sqT_univ_eq]
  obtain ⟨j, hj⟩ : ∃ j, G.tail j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => G.tail j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ j))

theorem sqT_le_univ (G : HeadGate k) (T : Finset (Fin k)) : G.sqT T ≤ G.sqT univ :=
  Finset.sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ => by positivity

/-- (R2): the tail coordinates are at most `τ‖(w°, v°)‖₂`. -/
theorem tail_coord_le {K : ℕ} {τ : ℝ} {G : HeadGate k} (hG : InGKt K τ G) (hne : G.Hx.Nonempty)
    (ht : G.tail ≠ 0) (i : Fin k) :
    |G.wo i| ≤ τ * Real.sqrt (G.sqT univ) ∧ |G.vo i| ≤ τ * Real.sqrt (G.sqT univ) := by
  rcases hG.2.2.2 hne with h0 | ⟨_, hfl⟩
  · exact absurd h0 ht
  · rw [← sqT_univ_eq] at hfl
    have h1 := hfl (Fin.castAdd k i)
    have h2 := hfl (Fin.natAdd k i)
    rw [tail_castAdd] at h1
    rw [tail_natAdd] at h2
    exact ⟨h1, h2⟩

end Heads

open Heads TP Classical

/-! ## The claims after Definition 7.21 -/

/-- **The claims after Definition 7.21.** -/
theorem tp_def_GKt_holds : tp_def_GKt := by
  refine ⟨?_, ?_⟩
  · intro k K τ G hG hHx
    have hwo : G.wo = G.g.w := by
      funext i
      simp [HeadGate.wo, zeroOn, hHx]
    rcases hG.2.2.1 with h | h
    · left; rw [← hwo]; exact h
    · right; rw [← hwo]; exact h
  · intro k h h' τ
    simp only
    refine ⟨?_, ?_⟩
    · intro x y
      unfold ThrGate.fires
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]
      rcases Fin.exists_fin_two.mp ⟨x h, rfl⟩ with hx | hx <;>
        rcases Fin.exists_fin_two.mp ⟨y h', rfl⟩ with hy | hy <;>
        simp [bval, hx, hy] <;> norm_num
    · have hwo : (⟨⟨fun i => if i = h then 1 else 0, fun i => if i = h' then 1 else 0, 2⟩, {h}, {h'}⟩ :
          HeadGate k).wo = 0 := by
        funext i
        by_cases hi : i = h <;> simp [HeadGate.wo, zeroOn, hi]
      have hvo : (⟨⟨fun i => if i = h then 1 else 0, fun i => if i = h' then 1 else 0, 2⟩, {h}, {h'}⟩ :
          HeadGate k).vo = 0 := by
        funext i
        by_cases hi : i = h' <;> simp [HeadGate.vo, zeroOn, hi]
      refine ⟨by simp, by simp, Or.inl hwo, fun _ => Or.inl ?_⟩
      rw [HeadGate.tail, hwo, hvo, pairVec_zero]

end EpRigidity
