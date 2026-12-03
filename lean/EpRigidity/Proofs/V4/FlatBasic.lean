import EpRigidity.Proofs.V4.ActFinal
import EpRigidity.Statements.S7Flat

/-!
# Basic facts for gates with few active members

* `prXY_swap`: exchanging `x` and `y` preserves the uniform measure on pairs, and
  `onLevel_swap`: `⟨x,y⟩ = ⟨y,x⟩`, so a function vanishing on `L_r` still vanishes after the
  exchange (`vanishesOn_swap`).
* A threshold gate `[⟨w,x⟩ + ⟨v,y⟩ ≥ θ]` is the `x`-threshold gate `[⟨w,x⟩ ≥ θ − ⟨v,y⟩]`
  (`ThrGate.toDir`), and at `(y, x)` it is the `x`-threshold gate `[⟨v,x⟩ ≥ θ − ⟨w,y⟩]`
  (`swapDir`).
* `prXY_active_flat`: Lemma 7.11(b) for an `x`-threshold gate with an arbitrary threshold
  function `t(y)`, a head set `H` and a grid `G` disjoint from `H`: if `w°` is `τ`-flat, the gate is
  `G`-active for `h`-moves with probability at most `20.5 h τ`.
* Flatness is invariant under exchanging the two halves of `(w, v)`, and forces `τ > 0`.
-/

open Finset

namespace EpRigidity

namespace FlatBasic

open TP Classical

variable {k : ℕ}

theorem card_bvec_real : ((Fintype.card (BVec k) : ℕ) : ℝ) = 2 ^ k := by
  rw [ActLemma.card_bvec]
  push_cast
  ring

theorem four_pow_eq (k : ℕ) : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]
  norm_num

/-- Exchanging `x` and `y` preserves the uniform measure. -/
theorem prXY_swap (P : BVec k → BVec k → Prop) : prXY (fun x y => P y x) = prXY P := by
  unfold prXY
  congr 2
  refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    exact hp
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    exact hp
  · intro p _
    simp
  · intro p _
    simp

theorem prXY_congr {P Q : BVec k → BVec k → Prop} (h : ∀ x y, P x y ↔ Q x y) :
    prXY P = prXY Q := by
  have : P = Q := funext fun x => funext fun y => propext (h x y)
  rw [this]

theorem prXY_mono {P Q : BVec k → BVec k → Prop} (h : ∀ x y, P x y → Q x y) :
    prXY P ≤ prXY Q := by
  unfold prXY
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun p hp => by
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact h _ _ hp

theorem prXY_nonneg (P : BVec k → BVec k → Prop) : 0 ≤ prXY P := by
  unfold prXY
  positivity

theorem prXY_le_one (P : BVec k → BVec k → Prop) : prXY P ≤ 1 := by
  unfold prXY
  rw [div_le_one (by positivity)]
  have h1 : (univ.filter fun p : BVec k × BVec k => P p.1 p.2).card ≤
      (univ : Finset (BVec k × BVec k)).card := Finset.card_le_card (filter_subset _ _)
  have h2 : ((univ : Finset (BVec k × BVec k)).card : ℝ) = 4 ^ k := by
    rw [card_univ, Fintype.card_prod, ActLemma.card_bvec]
    push_cast
    rw [four_pow_eq]
  rw [← h2]
  exact_mod_cast h1

theorem ip_comm' (x y : BVec k) : ip x y = ip y x := by
  unfold ip
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

theorem onLevel_swap {q : ℕ} {r : ZMod q} {x y : BVec k} : OnLevel q r y x ↔ OnLevel q r x y := by
  unfold OnLevel
  rw [ip_comm']

theorem vanishesOn_swap {α : Type*} [Zero α] {q : ℕ} {r : ZMod q} {F : BVec k → BVec k → α}
    (h : VanishesOn q r F) : VanishesOn q r (fun x y => F y x) :=
  fun x y hxy => h y x (onLevel_swap.mpr hxy)

/-! ## Threshold gates as `x`-threshold gates -/

theorem toDir_fires (g : ThrGate k) (x y : BVec k) : g.toDir.fires x y ↔ g.fires x y := by
  unfold DirGate.fires ThrGate.toDir ThrGate.fires
  constructor <;> intro h <;> simp only at h ⊢ <;> linarith

/-- The `x`-threshold gate `[⟨v, x⟩ ≥ θ − ⟨w, y⟩]`: the gate `g` at `(y, x)`. -/
noncomputable def swapDir (g : ThrGate k) : DirGate k :=
  ⟨g.v, fun y => g.θ - ∑ i, g.w i * bval y i⟩

theorem swapDir_fires (g : ThrGate k) (x y : BVec k) : (swapDir g).fires x y ↔ g.fires y x := by
  unfold DirGate.fires swapDir ThrGate.fires
  constructor <;> intro h <;> simp only at h ⊢ <;> linarith

theorem cut_toDir (g : ThrGate k) (x y : BVec k) : cut g.toDir x y = thrCut g x y := by
  unfold cut ThrGate.toDir thrCut
  simp only
  ring

theorem cut_swapDir (g : ThrGate k) (x y : BVec k) : cut (swapDir g) x y = thrCut g y x := rfl

theorem actX_eq (h : ℕ) (g : ThrGate k) :
    actX h g = prXY fun x y => IsActiveG univ h g.toDir x y := by
  unfold actX IsActiveG
  refine prXY_congr fun x y => ?_
  rw [cut_toDir]
  rfl

theorem actY_eq (h : ℕ) (g : ThrGate k) :
    actY h g = prXY fun x y => IsActiveG univ h (swapDir g) x y := by
  unfold actY IsActiveG
  rw [← prXY_swap]
  refine prXY_congr fun x y => ?_
  rw [cut_swapDir]
  rfl

/-! ## Flatness -/

theorem isFlat_pos {n : ℕ} {τ : ℝ} {u : Fin n → ℝ} (h : IsFlat τ u) : 0 < τ := by
  obtain ⟨j, hj⟩ := ActLemma.exists_coord_ne_zero h.1
  have hpos : 0 < Real.sqrt (∑ i, u i ^ 2) := by
    refine Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (Finset.single_le_sum
      (f := fun i => u i ^ 2) (fun i _ => sq_nonneg (u i)) (mem_univ j)))
  have h1 := h.2 j
  have h2 : 0 < |u j| := abs_pos.mpr hj
  by_contra hτ
  push Not at hτ
  have : τ * Real.sqrt (∑ i, u i ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hτ hpos.le
  linarith

theorem sum_sq_pairVec (w v : Fin k → ℝ) :
    ∑ j, pairVec w v j ^ 2 = ∑ i, w i ^ 2 + ∑ i, v i ^ 2 := by
  unfold pairVec
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem isFlat_pairVec_swap {τ : ℝ} {w v : Fin k → ℝ} (h : IsFlat τ (pairVec w v)) :
    IsFlat τ (pairVec v w) := by
  obtain ⟨hne, hle⟩ := h
  have hs : ∑ j, pairVec v w j ^ 2 = ∑ j, pairVec w v j ^ 2 := by
    rw [sum_sq_pairVec, sum_sq_pairVec]
    ring
  refine ⟨?_, ?_⟩
  · intro h0
    apply hne
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have := congrFun h0 (Fin.natAdd k i)
      simp only [pairVec, Fin.append_right, Pi.zero_apply] at this
      simp only [pairVec, Fin.append_left, Pi.zero_apply]
      exact this
    · have := congrFun h0 (Fin.castAdd k i)
      simp only [pairVec, Fin.append_left, Pi.zero_apply] at this
      simp only [pairVec, Fin.append_right, Pi.zero_apply]
      exact this
  · intro j
    rw [hs]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have := hle (Fin.natAdd k i)
      simp only [pairVec, Fin.append_right] at this
      simp only [pairVec, Fin.append_left]
      exact this
    · have := hle (Fin.castAdd k i)
      simp only [pairVec, Fin.append_left] at this
      simp only [pairVec, Fin.append_right]
      exact this

/-! ## Activity of flat gates (Lemma 7.11(b) with an arbitrary threshold function) -/

/-- Lemma 7.11(b) for an `x`-threshold gate `[⟨u,x⟩ ≥ t(y)]` whose direction is `τ`-flat after
the coordinates in `H` are set to `0`, on a grid `G` disjoint from `H`. -/
theorem prXY_active_flat (g : DirGate k) (H G : Finset (Fin k)) (hGH : Disjoint G H) (h : ℕ)
    (hh : 1 ≤ h) {τ : ℝ} (hflat : IsFlat τ (zeroOn H g.u)) :
    prXY (fun x y => IsActiveG G h g x y) ≤ 20.5 * (h : ℝ) * τ := by
  have hh' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hb := tp_lem_act_b_holds k g.u H G τ (h : ℝ) hGH hh' hflat (BVec k)
    (fun ω _ => g.t ω) (fun _ _ _ _ => rfl)
  rw [div_le_iff₀ (by positivity), ActLemma.card_bvec] at hb
  push_cast at hb
  have hle : (univ.filter fun p : BVec k × BVec k => IsActiveG G h g p.1 p.2).card ≤
      (univ.filter fun p : BVec k × BVec k =>
        -((h : ℝ) * rho G g.u) < g.t p.1 - ∑ i, g.u i * bval p.2 i ∧
          g.t p.1 - ∑ i, g.u i * bval p.2 i ≤ (h : ℝ) * rho G g.u).card := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact hp
    · intro p _ p' _ h
      exact Prod.swap_injective h
  unfold prXY
  rw [div_le_iff₀ (by positivity)]
  calc ((univ.filter fun p : BVec k × BVec k => IsActiveG G h g p.1 p.2).card : ℝ)
      ≤ ((univ.filter fun p : BVec k × BVec k =>
        -((h : ℝ) * rho G g.u) < g.t p.1 - ∑ i, g.u i * bval p.2 i ∧
          g.t p.1 - ∑ i, g.u i * bval p.2 i ≤ (h : ℝ) * rho G g.u).card : ℝ) := by
        exact_mod_cast hle
    _ ≤ 20.5 * (h : ℝ) * τ * (2 ^ k * 2 ^ k) := by
        convert hb using 1
    _ = 20.5 * (h : ℝ) * τ * 4 ^ k := by rw [four_pow_eq]

/-- A gate with zero range on `G` is never `G`-active. -/
theorem not_active_of_rho_zero (G : Finset (Fin k)) (h : ℕ) (g : DirGate k) (hr : rho G g.u = 0)
    (x y : BVec k) : ¬ IsActiveG G h g x y := by
  unfold IsActiveG
  rw [hr]
  intro ⟨h1, h2⟩
  simp only [mul_zero, neg_zero] at h1 h2
  linarith

/-- `log (N k / ε) ≥ 0` for natural `N, k` and `ε ∈ (0, 1)`. -/
theorem log_nonneg_of_nat (N m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 ≤ Real.log ((N : ℝ) * m / ε) := by
  rcases Nat.eq_zero_or_pos (N * m) with h0 | hpos
  · have : ((N : ℝ) * m) = 0 := by exact_mod_cast h0
    rw [this, zero_div, Real.log_zero]
  · apply Real.log_nonneg
    rw [le_div_iff₀ hε0, one_mul]
    have : (1 : ℝ) ≤ (N : ℝ) * m := by exact_mod_cast hpos
    linarith

end FlatBasic

end EpRigidity
