import EpRigidity.Proofs.V4.HeadsGated

/-!
# The inner problem of Theorem 7.22

Fix `T`, the outside `(x₀, y₀)` and a set `E ⊆ T` with `|E| ≤ |T|/2`. Every gate is either a
*junta gate* with head `h`, which outside an event `𝒳_l` equals `ℓ_l(x_h, y_h)` at `x` and at every
`x^ω` for moves `ω` inside `T` (Lemma 7.23), or has no `x`-head in `T ∖ E`. Lemma 7.19 applies with
`G = T`: the threshold part runs over the gates of the second kind with their actual cuts
(their coefficients are kept, those of the junta gates are set to `0`), and the junta data at `i`
are the increments of `∑_{l : h_l = i} c_l ℓ_l`:
`ℓ(1, y) − ℓ(0, y) = (ℓ(1,0) − ℓ(0,0)) + (ℓ(1,1) − ℓ(0,1) − ℓ(1,0) + ℓ(0,0)) y`.
A gate of the second kind is active only if its cut lies in the fixed window
`(−2h₀τ‖w°‖₂, 2h₀τ‖w°‖₂]`, since `ρ_{T∖E}(w) ≤ 2‖w°‖_∞ ≤ 2τ‖w°‖₂` by (R1); under the uniform
measure on `(x, y)` this has probability at most `4C_E h₀ τ ≤ 20.5h₀τ` (Lemma 7.11(a) given `x_{H_x}`).
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

/-! ## Jumps of threshold gates -/

theorem fires_moveApply_thr (g : ThrGate k) {I J : Finset (Fin k)} (hIJ : Disjoint I J)
    {x : BVec k} (hx : Applicable I J x) (y : BVec k) :
    g.fires (moveApply I J x) y ↔ thrCut g x y ≤ delta g.w I J := by
  unfold ThrGate.fires thrCut
  rw [FrameGrid.inner_moveApply g.w hIJ hx]
  constructor <;> intro h <;> linarith

theorem fires_thr (g : ThrGate k) (x y : BVec k) : g.fires x y ↔ thrCut g x y ≤ 0 := by
  unfold ThrGate.fires thrCut
  constructor <;> intro h <;> linarith

theorem jump_thr {p : ℕ} (g : ThrGate k) {I J : Finset (Fin k)} (hIJ : Disjoint I J) {x : BVec k}
    (hx : Applicable I J x) (y : BVec k) :
    ((if g.fires (moveApply I J x) y then 1 else 0 : ZMod p) - (if g.fires x y then 1 else 0)) =
      ((jumpT g.w (thrCut g x y) I J : ℤ) : ZMod p) := by
  unfold jumpT
  rw [if_congr (fires_moveApply_thr g hIJ hx y) rfl rfl, if_congr (fires_thr g x y) rfl rfl]
  push_cast
  split_ifs <;> simp

/-- `ρ_S(w) ≤ 2B` if `|w_i| ≤ B` on `S`. -/
theorem rho_le_of_bound {S : Finset (Fin k)} {w : Fin k → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ S, |w i| ≤ B) : rho S w ≤ 2 * B := by
  unfold rho
  split_ifs with hS
  · obtain ⟨i, hi, hi'⟩ := exists_mem_eq_sup' hS w
    obtain ⟨j, hj, hj'⟩ := exists_mem_eq_inf' hS w
    rw [hi', hj']
    have h1 := abs_le.mp (hB i hi)
    have h2 := abs_le.mp (hB j hj)
    linarith [h1.2, h2.1]
  · linarith

/-! ## The fixed activity window -/

/-- The half-width `2h₀τ‖w°‖₂` of the activity window. -/
noncomputable def winR (h₀ : ℕ) (τ : ℝ) (G : HeadGate k) : ℝ :=
  2 * h₀ * τ * Real.sqrt (∑ i, G.wo i ^ 2)

/-- The gates (with `c_l ≠ 0` and `w° ≠ 0`) whose cut lies in the fixed window. -/
noncomputable def Abar {N p : ℕ} (h₀ : ℕ) (τ : ℝ) (c : Fin N → ZMod p) (G : Fin N → HeadGate k)
    (x y : BVec k) : Finset (Fin N) :=
  univ.filter fun l => c l ≠ 0 ∧ (G l).wo ≠ 0 ∧
    -winR h₀ τ (G l) < thrCut (G l).g x y ∧ thrCut (G l).g x y ≤ winR h₀ τ (G l)

/-- Counting pairs by their second entry. -/
theorem card_filter_pairs' {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop) :
    (univ.filter fun p : α × β => P p.1 p.2).card =
      ∑ b : β, (univ.filter fun a : α => P a b).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]

/-- The window has probability at most `20.5h₀τ` (Lemma 7.11(a) given `x_{H_x}`). -/
theorem prXY_window {h₀ : ℕ} (hh : 1 ≤ h₀) {τ : ℝ} (G : HeadGate k) (hfl : IsFlat τ G.wo) :
    prXY (fun x y => -winR h₀ τ G < thrCut G.g x y ∧ thrCut G.g x y ≤ winR h₀ τ G) ≤
      20.5 * h₀ * τ := by
  obtain ⟨hne, hfl'⟩ := hfl
  set Nw := Real.sqrt (∑ i, G.wo i ^ 2) with hNw
  have hNpos : 0 < Nw := DT.nrm_pos hne
  obtain ⟨i0, hi0⟩ := ActLemma.exists_coord_ne_zero hne
  have hτN : 0 < τ * Nw := lt_of_lt_of_le (abs_pos.mpr hi0) (hfl' i0)
  have hτ : 0 < τ := by
    by_contra hc
    push Not at hc
    have : τ * Nw ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hNpos.le
    linarith
  have hh' : (1 : ℝ) ≤ h₀ := by exact_mod_cast hh
  set lam := winR h₀ τ G with hlam
  have hlam' : lam = 2 * h₀ * (τ * Nw) := by rw [hlam, winR]; ring
  have hlampos : 0 < lam := by rw [hlam']; positivity
  have hM : ∀ i, |G.wo i| ≤ 2 * π * lam := by
    intro i
    have h1 := hfl' i
    have h2 : τ * Nw ≤ 2 * π * lam := by
      rw [hlam']
      have hpi := pi_gt_three
      nlinarith
    linarith
  have hw0H : ∀ i ∈ G.Hx, G.wo i = 0 := fun i hi => wo_of_mem hi
  have hper : ∀ y : BVec k, ((univ.filter fun x : BVec k =>
      -lam < thrCut G.g x y ∧ thrCut G.g x y ≤ lam).card : ℝ) ≤ 2 * CE * lam / Nw * 2 ^ k := by
    intro y
    set zf : BVec k → ℝ := fun x =>
      G.g.θ - ∑ i, G.g.v i * bval y i - ∑ i, (G.g.w i - G.wo i) * bval x i with hzf
    have hzdep : ∀ x x' : BVec k, (∀ i ∈ G.Hx, x i = x' i) → zf x = zf x' := by
      intro x x' hxx
      simp only [hzf]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ G.Hx
      · simp only [bval, hxx i hi]
      · simp [wo_of_not_mem hi]
    have hc := ActLemma.card_window_cond G.wo G.Hx hw0H hne zf hzdep lam hlampos hM
    refine le_trans ?_ hc
    have hsub : (univ.filter fun x : BVec k => -lam < thrCut G.g x y ∧ thrCut G.g x y ≤ lam) ⊆
        univ.filter fun x : BVec k => |∑ i, G.wo i * bval x i - zf x| ≤ lam := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have heq : ∑ i, G.wo i * bval x i - zf x = -thrCut G.g x y := by
        simp only [hzf, thrCut]
        have : ∑ i, G.g.w i * bval x i =
            ∑ i, G.wo i * bval x i + ∑ i, (G.g.w i - G.wo i) * bval x i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        linarith
      rw [heq, abs_neg, abs_le]
      exact ⟨hx.1.le, hx.2⟩
    exact_mod_cast card_le_card hsub
  unfold prXY
  rw [card_filter_pairs' (fun x y => -lam < thrCut G.g x y ∧ thrCut G.g x y ≤ lam)]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have hb := ActLemma.bound_205 (h := (h₀ : ℝ)) hNpos (by positivity : 0 ≤ (h₀ : ℝ) * τ)
  refine le_trans (Finset.sum_le_sum fun y _ => (by convert hper y)) ?_
  calc ∑ _y : BVec k, 2 * CE * lam / Nw * 2 ^ k = 2 * CE * lam / Nw * 4 ^ k := by
        rw [Finset.sum_const, card_univ, ActLemma.card_bvec, nsmul_eq_mul]
        push_cast
        rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
        ring
    _ ≤ 20.5 * h₀ * τ * 4 ^ k := by
        rw [hlam']
        exact mul_le_mul_of_nonneg_right hb (by positivity)

/-! ## Junta data -/

/-- `ℓ_l(a, b) ∈ 𝔽_p`. -/
noncomputable def ellV (p : ℕ) (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k) (x₀ y₀ : BVec k)
    (a b : Fin 2) : ZMod p :=
  if ellG G T h x₀ y₀ a b then 1 else 0

/-- `ℓ(1,0) − ℓ(0,0)`. -/
noncomputable def alphaJ (p : ℕ) (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k)
    (x₀ y₀ : BVec k) : ZMod p :=
  ellV p G T h x₀ y₀ 1 0 - ellV p G T h x₀ y₀ 0 0

/-- `ℓ(1,1) − ℓ(0,1) − ℓ(1,0) + ℓ(0,0)`. -/
noncomputable def betaJ (p : ℕ) (G : HeadGate k) (T : Finset (Fin k)) (h : Fin k)
    (x₀ y₀ : BVec k) : ZMod p :=
  ellV p G T h x₀ y₀ 1 1 - ellV p G T h x₀ y₀ 0 1 - ellV p G T h x₀ y₀ 1 0 +
    ellV p G T h x₀ y₀ 0 0

/-- The junta coefficient `a_i`. -/
noncomputable def aJ {N p : ℕ} (c : Fin N → ZMod p) (G : Fin N → HeadGate k) (T : Finset (Fin k))
    (x₀ y₀ : BVec k) (J : Fin N → Prop) (hd : Fin N → Fin k) (i : Fin k) : ZMod p :=
  ∑ l, if J l ∧ hd l = i then c l * alphaJ p (G l) T (hd l) x₀ y₀ else 0

/-- The junta coefficient `c_i`. -/
noncomputable def cJ {N p : ℕ} (c : Fin N → ZMod p) (G : Fin N → HeadGate k) (T : Finset (Fin k))
    (x₀ y₀ : BVec k) (J : Fin N → Prop) (hd : Fin N → Fin k) (i : Fin k) : ZMod p :=
  ∑ l, if J l ∧ hd l = i then c l * betaJ p (G l) T (hd l) x₀ y₀ else 0

/-- The coefficients of the threshold part: `0` for the junta gates. -/
noncomputable def cMod {N p : ℕ} (c : Fin N → ZMod p) (J : Fin N → Prop) (l : Fin N) : ZMod p :=
  if J l then 0 else c l

/-- The jump of a function of the head pair under a move. -/
theorem junta_gate_jump {p : ℕ} (ℓ : Fin 2 → Fin 2 → ZMod p) (h : Fin k) {I J : Finset (Fin k)}
    (hIJ : Disjoint I J) {x : BVec k} (hx : Applicable I J x) (yh : Fin 2) :
    ℓ (moveApply I J x h) yh - ℓ (x h) yh =
      ((if h ∈ I then 1 else 0) - (if h ∈ J then 1 else 0)) *
        ((ℓ 1 0 - ℓ 0 0) + (ℓ 1 1 - ℓ 0 1 - ℓ 1 0 + ℓ 0 0) * ((yh : ℕ) : ZMod p)) := by
  have hy : ∀ b : Fin 2, ℓ 1 b - ℓ 0 b =
      (ℓ 1 0 - ℓ 0 0) + (ℓ 1 1 - ℓ 0 1 - ℓ 1 0 + ℓ 0 0) * ((b : ℕ) : ZMod p) := by
    intro b
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · simp
    · simp only [Fin.isValue, Fin.val_one, Nat.cast_one, mul_one]
      ring
  by_cases hI : h ∈ I
  · have hJ : h ∉ J := fun h' => disjoint_left.mp hIJ hI h'
    rw [FrameBasic.moveApply_mem_I x hI, hx.1 h hI, if_pos hI, if_neg hJ, ← hy yh]
    ring
  · by_cases hJ : h ∈ J
    · rw [FrameBasic.moveApply_mem_J hIJ x hJ, hx.2 h hJ, if_neg hI, if_pos hJ, ← hy yh]
      ring
    · rw [FrameBasic.moveApply_other x hI hJ, if_neg hI, if_neg hJ]
      ring

theorem sum_heads {N p : ℕ} (J : Fin N → Prop) (hd : Fin N → Fin k) (f : Fin N → Fin k → ZMod p)
    (I : Finset (Fin k)) :
    ∑ i ∈ I, ∑ l, (if J l ∧ hd l = i then f l i else 0) =
      ∑ l, if J l then (if hd l ∈ I then f l (hd l) else 0) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hJ : J l
  · simp only [hJ, true_and, if_true]
    rw [Finset.sum_ite_eq I (hd l) (fun i => f l i)]
  · simp [hJ]

/-- **The identity (J)** for the junta construction. -/
theorem junta_identity {N p : ℕ} (c : Fin N → ZMod p) (G : Fin N → HeadGate k)
    (T : Finset (Fin k)) (x₀ y₀ : BVec k) (J : Fin N → Prop) (hd : Fin N → Fin k) (x y : BVec k)
    {I J' : Finset (Fin k)} (hIJ : Disjoint I J') (hx : Applicable I J' x)
    (hjun : ∀ l, J l → ((G l).g.fires x y ↔ ellG (G l) T (hd l) x₀ y₀ (x (hd l)) (y (hd l))) ∧
      ((G l).g.fires (moveApply I J' x) y ↔
        ellG (G l) T (hd l) x₀ y₀ (moveApply I J' x (hd l)) (y (hd l)))) :
    khF false c G (moveApply I J' x) y - khF false c G x y =
      ∑ l ∈ univ.filter (fun l => cMod c J l ≠ 0),
          cMod c J l * ((jumpT (G l).g.w (thrCut (G l).g x y) I J' : ℤ) : ZMod p) +
        ∑ i ∈ I, (aJ c G T x₀ y₀ J hd i + cJ c G T x₀ y₀ J hd i * ((y i : ℕ) : ZMod p)) -
        ∑ j ∈ J', (aJ c G T x₀ y₀ J hd j + cJ c G T x₀ y₀ J hd j * ((y j : ℕ) : ZMod p)) := by
  -- the left side, gate by gate
  have hL : khF false c G (moveApply I J' x) y - khF false c G x y =
      ∑ l, (if J l then c l * (((if hd l ∈ I then 1 else 0) - (if hd l ∈ J' then 1 else 0)) *
          (alphaJ p (G l) T (hd l) x₀ y₀ + betaJ p (G l) T (hd l) x₀ y₀ *
            ((y (hd l) : ℕ) : ZMod p)))
        else cMod c J l * ((jumpT (G l).g.w (thrCut (G l).g x y) I J' : ℤ) : ZMod p)) := by
    unfold khF combo realize
    simp only [Bool.false_eq_true, if_false]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_sub]
    by_cases hJ : J l
    · rw [if_pos hJ]
      congr 1
      have h1 := hjun l hJ
      rw [if_congr h1.2 rfl rfl, if_congr h1.1 rfl rfl]
      have := junta_gate_jump (ellV p (G l) T (hd l) x₀ y₀) (hd l) hIJ hx (y (hd l))
      simp only [ellV] at this
      rw [this]
      rfl
    · rw [if_neg hJ, cMod, if_neg hJ, jump_thr (G l).g hIJ hx y]
  rw [hL]
  -- the threshold part
  have hT : ∑ l ∈ univ.filter (fun l => cMod c J l ≠ 0),
      cMod c J l * ((jumpT (G l).g.w (thrCut (G l).g x y) I J' : ℤ) : ZMod p) =
      ∑ l, if J l then 0 else
        cMod c J l * ((jumpT (G l).g.w (thrCut (G l).g x y) I J' : ℤ) : ZMod p) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hJ : J l
    · simp [cMod, hJ]
    · by_cases hc : cMod c J l = 0
      · simp [hc, hJ]
      · simp [hc, hJ]
  -- the junta part
  have hI : ∑ i ∈ I, (aJ c G T x₀ y₀ J hd i + cJ c G T x₀ y₀ J hd i * ((y i : ℕ) : ZMod p)) =
      ∑ l, if J l then (if hd l ∈ I then c l * (alphaJ p (G l) T (hd l) x₀ y₀ +
        betaJ p (G l) T (hd l) x₀ y₀ * ((y (hd l) : ℕ) : ZMod p)) else 0) else 0 := by
    have e : ∀ i ∈ I, aJ c G T x₀ y₀ J hd i + cJ c G T x₀ y₀ J hd i * ((y i : ℕ) : ZMod p) =
        ∑ l, (if J l ∧ hd l = i then c l * (alphaJ p (G l) T (hd l) x₀ y₀ +
          betaJ p (G l) T (hd l) x₀ y₀ * ((y i : ℕ) : ZMod p)) else 0) := by
      intro i _
      unfold aJ cJ
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e]
    rw [sum_heads J hd (fun l i => c l * (alphaJ p (G l) T (hd l) x₀ y₀ +
      betaJ p (G l) T (hd l) x₀ y₀ * ((y i : ℕ) : ZMod p))) I]
  have hJ' : ∑ j ∈ J', (aJ c G T x₀ y₀ J hd j + cJ c G T x₀ y₀ J hd j * ((y j : ℕ) : ZMod p)) =
      ∑ l, if J l then (if hd l ∈ J' then c l * (alphaJ p (G l) T (hd l) x₀ y₀ +
        betaJ p (G l) T (hd l) x₀ y₀ * ((y (hd l) : ℕ) : ZMod p)) else 0) else 0 := by
    have e : ∀ j ∈ J', aJ c G T x₀ y₀ J hd j + cJ c G T x₀ y₀ J hd j * ((y j : ℕ) : ZMod p) =
        ∑ l, (if J l ∧ hd l = j then c l * (alphaJ p (G l) T (hd l) x₀ y₀ +
          betaJ p (G l) T (hd l) x₀ y₀ * ((y j : ℕ) : ZMod p)) else 0) := by
      intro j _
      unfold aJ cJ
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e]
    rw [sum_heads J hd (fun l j => c l * (alphaJ p (G l) T (hd l) x₀ y₀ +
      betaJ p (G l) T (hd l) x₀ y₀ * ((y j : ℕ) : ZMod p))) J']
  rw [hT, hI, hJ', ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hJ : J l
  · simp only [hJ, if_true]
    split_ifs <;> ring
  · simp [hJ]

/-! ## Lemma 7.19 on the inner problem -/

theorem muGLevel_mono {q : ℕ} {b : ZMod q} {T : Finset (Fin k)} {x₀ y₀ : BVec k}
    {P Q : BVec k → BVec k → Prop} (hPQ : ∀ x y, agreeOut T x₀ y₀ x y → P x y → Q x y) :
    muGLevel q b T x₀ y₀ P ≤ muGLevel q b T x₀ y₀ Q := by
  unfold muGLevel
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz.1, hz.2.1, hPQ _ _ hz.1 hz.2.2⟩

/-- A gate of the threshold part is active only if its cut lies in the fixed window. -/
theorem closureActive_sub_Abar {N p : ℕ} (c : Fin N → ZMod p) (G : Fin N → HeadGate k) (τ : ℝ)
    (J : Fin N → Prop) (S : Finset (Fin k)) (hR1 : ∀ l, (G l).wo = 0 ∨ IsFlat τ (G l).wo)
    (hlight : ∀ l, ¬ J l → Disjoint (G l).Hx S) (h₀ : ℕ) (x y : BVec k) :
    closureActive h₀ S (fun l => (G l).g.w) (cMod c J) (fun l x y => thrCut (G l).g x y) x y ⊆
      Abar h₀ τ c G x y := by
  intro l hl
  simp only [closureActive, mem_filter, mem_univ, true_and] at hl
  obtain ⟨hc', hlo, hhi⟩ := hl
  have hJ : ¬ J l := fun h => hc' (by simp [cMod, h])
  have hc : c l ≠ 0 := by simpa [cMod, hJ] using hc'
  have hw : ∀ i ∈ S, (G l).g.w i = (G l).wo i := fun i hi =>
    (wo_of_not_mem fun hiX => disjoint_left.mp (hlight l hJ) hiX hi).symm
  have hh0 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have hpos : 0 < (h₀ : ℝ) * rho S (G l).g.w := by linarith
  rcases hR1 l with h0 | hfl
  · exfalso
    have hr : rho S (G l).g.w ≤ 2 * 0 :=
      rho_le_of_bound le_rfl fun i hi => by rw [hw i hi, h0]; simp
    nlinarith
  · obtain ⟨hne, hfl'⟩ := hfl
    have hNpos : 0 < Real.sqrt (∑ j, (G l).wo j ^ 2) := DT.nrm_pos hne
    obtain ⟨i0, hi0⟩ := ActLemma.exists_coord_ne_zero hne
    have hτN : 0 ≤ τ * Real.sqrt (∑ j, (G l).wo j ^ 2) :=
      (abs_nonneg _).trans (hfl' i0)
    have hr : rho S (G l).g.w ≤ 2 * (τ * Real.sqrt (∑ j, (G l).wo j ^ 2)) :=
      rho_le_of_bound hτN fun i hi => by rw [hw i hi]; exact hfl' i
    have hwin : (h₀ : ℝ) * rho S (G l).g.w ≤ winR h₀ τ (G l) := by
      unfold winR
      nlinarith
    simp only [Abar, mem_filter, mem_univ, true_and]
    exact ⟨hc, hne, by linarith, by linarith⟩

/-- **The inner problem**: Lemma 7.19 with `G = T`, the set `E`, the junta gates and the threshold
part. -/
theorem inner_bound {q p N g₀ : ℕ} {Cq cq : ℝ} (hJ : JuntaConst q g₀ Cq cq) (hp : p.Prime)
    (hpq : ¬ p ∣ q) (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q)
    (hvan : VanishesOn q r (khF false c G)) (τ : ℝ)
    (hR1 : ∀ l, (G l).wo = 0 ∨ IsFlat τ (G l).wo) (T E : Finset (Fin k)) (hET : E ⊆ T)
    (hE2 : 2 * E.card ≤ T.card) (hg₀ : g₀ ≤ T.card) (x₀ y₀ : BVec k) (J : Fin N → Prop)
    (hd : Fin N → Fin k) (X : Fin N → BVec k → BVec k → Prop)
    (hjun : ∀ l, J l → ∀ x y, agreeOut T x₀ y₀ x y → ¬ X l x y →
      ((G l).g.fires x y ↔ ellG (G l) T (hd l) x₀ y₀ (x (hd l)) (y (hd l))) ∧
      ∀ (h' : ℕ) (I J' : Finset (Fin k)), 1 ≤ h' → h' ≤ q / 2 → IsMove h' I J' → I ∪ J' ⊆ T →
        Applicable I J' x →
        ((G l).g.fires (moveApply I J' x) y ↔
          ellG (G l) T (hd l) x₀ y₀ (moveApply I J' x (hd l)) (y (hd l))))
    (hlight : ∀ l, ¬ J l → Disjoint (G l).Hx (T \ E))
    (ε : ℝ) (a m' : ℕ) (hε : 0 < ε) (hε1 : ε < 1) (hm1 : 1 ≤ m')
    (hm : 2 * q * p * (1 + 3 * (T.card : ℝ) ^ (2 * (q / 2)) * N) ^ a *
      Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε)
    (hA : ∀ b : ZMod q, b ≠ r →
      muGLevel q b T x₀ y₀ (fun x y => a < (Abar (q / 2) τ c G x y).card) ≤ ε)
    (hX : ∀ b : ZMod q, b ≠ r → muGLevel q b T x₀ y₀ (fun x y => ∃ l, J l ∧ X l x y) ≤ ε) :
    muG T x₀ y₀ (fun x y => khF false c G x y ≠ 0) ≤
      Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / T.card + 1 / Real.sqrt T.card) := by
  have hvan' : ∀ x y, agreeOut T x₀ y₀ x y → OnLevel q r x y → khF false c G x y = 0 :=
    fun x y _ h => hvan x y h
  have hJid : ∀ x y, agreeOut T x₀ y₀ x y → ¬ (∃ l, J l ∧ X l x y) → ∀ h : ℕ, 1 ≤ h →
      h ≤ q / 2 → ∀ I J', IsMove h I J' → I ∪ J' ⊆ T \ E → Applicable I J' x →
        khF false c G (moveApply I J' x) y - khF false c G x y =
          ∑ l ∈ univ.filter (fun l => cMod c J l ≠ 0), cMod c J l *
              ((jumpT ((fun l => (G l).g.w) l) ((fun l x y => thrCut (G l).g x y) l x y) I J' : ℤ) :
                ZMod p) +
            ∑ i ∈ I, (aJ c G T x₀ y₀ J hd i + cJ c G T x₀ y₀ J hd i * ((y i : ℕ) : ZMod p)) -
            ∑ j ∈ J', (aJ c G T x₀ y₀ J hd j + cJ c G T x₀ y₀ J hd j * ((y j : ℕ) : ZMod p)) := by
    intro x y hag hXu h hh1 hh2 I J' hm hsub happ
    refine junta_identity c G T x₀ y₀ J hd x y hm.2.2 happ fun l hl => ?_
    have hXl : ¬ X l x y := fun h => hXu ⟨l, hl, h⟩
    obtain ⟨h1, h2⟩ := hjun l hl x y hag hXl
    exact ⟨h1, h2 h I J' hh1 hh2 hm (hsub.trans sdiff_subset) happ⟩
  have hAct : ∀ b : ZMod q, b ≠ r → muGLevel q b T x₀ y₀ (fun x y =>
      a < (closureActive (q / 2) (T \ E) (fun l => (G l).g.w) (cMod c J)
        (fun l x y => thrCut (G l).g x y) x y).card) ≤ ε := by
    intro b hb
    refine le_trans (muGLevel_mono fun x y _ hlt => ?_) (hA b hb)
    exact lt_of_lt_of_le hlt (card_le_card (closureActive_sub_Abar c G τ J (T \ E) hR1 hlight
      (q / 2) x y))
  exact (hJ p hp hpq k E T hET hE2 x₀ y₀ (khF false c G) r hvan' N (fun l => (G l).g.w)
    (cMod c J) (fun l x y => thrCut (G l).g x y) (aJ c G T x₀ y₀ J hd) (cJ c G T x₀ y₀ J hd)
    (fun x y => ∃ l, J l ∧ X l x y) hJid ε a m' hε hε1 hm1 hm hAct hX hg₀).1

end Heads

end EpRigidity
