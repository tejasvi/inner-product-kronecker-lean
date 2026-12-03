import EpRigidity.Proofs.V4.HTAvg

/-!
# Remark 7.31(c): the inner problem with added regular gates

Besides the family in `𝒫` we allow `x`-threshold gates `[⟨u_j,x⟩ ≥ θ_j(y)]` with `τ`-flat
directions and arbitrary thresholds. They have no head, so on every move their jump is
`T_{u_j, d_j}(ω)` with the cut `d_j = θ_j(y) − ⟨u_j,x⟩`, and they join the threshold part of
Lemma 7.19 (the combined family is indexed by `Fin (N + N_r)`). On moves inside `S` such a gate is
active only if `|d_j| ≤ 2h₀τ‖u_j‖₂`, since `ρ_S(u_j) ≤ 2‖u_j‖_∞ ≤ 2τ‖u_j‖₂`; by Lemma 7.11(a) for
each fixed `y` this window has probability at most `4C_Eh₀τ ≤ 20.5h₀τ`.
-/

open Finset

namespace EpRigidity

namespace HTRem

open TP Classical HTInner HTAvg

variable {k : ℕ}

theorem jump_dir {p : ℕ} (g : DirGate k) {I J : Finset (Fin k)} (hIJ : Disjoint I J)
    {x : BVec k} (hx : Applicable I J x) (y : BVec k) :
    ((if g.fires (moveApply I J x) y then 1 else 0 : ZMod p) - (if g.fires x y then 1 else 0)) =
      ((jumpT g.u (cut g x y) I J : ℤ) : ZMod p) := by
  have h0 : g.fires x y ↔ cut g x y ≤ 0 := by
    unfold DirGate.fires cut
    constructor <;> intro h <;> linarith
  unfold jumpT
  rw [if_congr (FrameGrid.fires_moveApply_iff g hIJ hx y) rfl rfl, if_congr h0 rfl rfl]
  push_cast
  split_ifs <;> simp

/-- The fixed window `2h₀τ‖u‖₂` of a regular gate. -/
noncomputable def winRg (h₀ : ℕ) (τ : ℝ) (g : DirGate k) : ℝ :=
  2 * h₀ * τ * Real.sqrt (∑ i, g.u i ^ 2)

/-- The regular gates (with `c_j ≠ 0`) whose cut lies in the fixed window. -/
noncomputable def AbarR {Nr p : ℕ} (h₀ : ℕ) (τ : ℝ) (cr : Fin Nr → ZMod p)
    (gr : Fin Nr → DirGate k) (x y : BVec k) : Finset (Fin Nr) :=
  univ.filter fun j => cr j ≠ 0 ∧ |cut (gr j) x y| ≤ winRg h₀ τ (gr j)

/-- The window probability of a regular gate. -/
theorem prXY_winRg {h₀ : ℕ} (hh : 1 ≤ h₀) {τ : ℝ} (g : DirGate k) (hfl : IsFlat τ g.u) :
    prXY (fun x y => |cut g x y| ≤ winRg h₀ τ g) ≤ 20.5 * h₀ * τ := by
  obtain ⟨hne, hb⟩ := hfl
  have hτ := FlatBasic.isFlat_pos ⟨hne, hb⟩
  have hNpos : 0 < Real.sqrt (∑ i, g.u i ^ 2) := by
    obtain ⟨j, hj⟩ := ActLemma.exists_coord_ne_zero hne
    refine Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (Finset.single_le_sum
      (f := fun i => g.u i ^ 2) (fun i _ => sq_nonneg (g.u i)) (mem_univ j)))
  have hh' : (1 : ℝ) ≤ h₀ := by exact_mod_cast hh
  set lam := winRg h₀ τ g with hlam
  have hlam0 : 0 < lam := by rw [hlam]; unfold winRg; positivity
  have hM : ∀ i, |g.u i| ≤ 2 * Real.pi * lam := by
    intro i
    refine le_trans (hb i) ?_
    rw [hlam]
    unfold winRg
    have h1 : 1 ≤ 2 * Real.pi * (2 * h₀) := by nlinarith [Real.pi_gt_three]
    have h2 : 0 ≤ τ * Real.sqrt (∑ i, g.u i ^ 2) := by positivity
    have e : 2 * Real.pi * (2 * h₀ * τ * Real.sqrt (∑ i, g.u i ^ 2)) =
        (2 * Real.pi * (2 * h₀)) * (τ * Real.sqrt (∑ i, g.u i ^ 2)) := by ring
    rw [e]
    exact le_mul_of_one_le_left h2 h1
  -- for each `y`
  have hy : ∀ y : BVec k, ((univ.filter fun x : BVec k => |cut g x y| ≤ lam).card : ℝ) ≤
      2 * CE * lam / Real.sqrt (∑ i, g.u i ^ 2) * 2 ^ k := by
    intro y
    have h := ActLemma.card_window_bvec_sharp g.u hne (g.t y) lam hlam0 hM
    refine le_trans (le_of_eq ?_) h
    congr 2
    refine Finset.filter_congr fun x _ => ?_
    unfold cut
    rw [abs_sub_comm]
  have hval : 2 * CE * lam / Real.sqrt (∑ i, g.u i ^ 2) = 4 * CE * h₀ * τ := by
    rw [hlam]
    unfold winRg
    field_simp
    ring
  unfold prXY
  rw [div_le_iff₀ (by positivity), Heads.card_filter_pairs' (fun x y => |cut g x y| ≤ lam)]
  push_cast
  calc ∑ y : BVec k, ((univ.filter fun x : BVec k => |cut g x y| ≤ lam).card : ℝ)
      ≤ ∑ _y : BVec k, 2 * CE * lam / Real.sqrt (∑ i, g.u i ^ 2) * 2 ^ k :=
        Finset.sum_le_sum fun y _ => hy y
    _ = 4 * CE * h₀ * τ * (2 ^ k * 2 ^ k) := by
        rw [Finset.sum_const, card_univ, ActLemma.card_bvec, nsmul_eq_mul, hval]
        push_cast
        ring
    _ ≤ 20.5 * h₀ * τ * 4 ^ k := by
        rw [FlatBasic.four_pow_eq]
        have := ActLemma.CE_lt
        have : 0 ≤ (h₀ : ℝ) * τ * (2 ^ k * 2 ^ k) := by positivity
        nlinarith

/-- The cut of a regular gate active on `S` lies in the fixed window. -/
theorem active_reg {τ : ℝ} (g : DirGate k) (hfl : IsFlat τ g.u) (S : Finset (Fin k)) (h₀ : ℕ)
    {x y : BVec k} (hlo : -(h₀ * rho S g.u) < cut g x y) (hhi : cut g x y ≤ h₀ * rho S g.u) :
    |cut g x y| ≤ winRg h₀ τ g := by
  obtain ⟨hne, hb⟩ := hfl
  have hτN : 0 ≤ τ * Real.sqrt (∑ j, g.u j ^ 2) := by
    obtain ⟨i0, _⟩ := ActLemma.exists_coord_ne_zero hne
    exact (abs_nonneg _).trans (hb i0)
  have hr : rho S g.u ≤ 2 * (τ * Real.sqrt (∑ j, g.u j ^ 2)) :=
    FlatLO.rho_le_two_mul S g.u hτN fun i _ => hb i
  have hh0 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have : (h₀ : ℝ) * rho S g.u ≤ winRg h₀ τ g := by
    unfold winRg
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-! ## The combined family -/

theorem sum_split {N Nr p : ℕ} (c : Fin N → ZMod p) (cr : Fin Nr → ZMod p)
    (f : Fin (N + Nr) → ZMod p) :
    ∑ l ∈ univ.filter (fun l => Fin.append c cr l ≠ 0), Fin.append c cr l * f l =
      ∑ l ∈ univ.filter (fun l => c l ≠ 0), c l * f (Fin.castAdd Nr l) +
        ∑ j ∈ univ.filter (fun j => cr j ≠ 0), cr j * f (Fin.natAdd N j) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The weights, coefficients and cuts of the combined threshold part. -/
noncomputable def wC {N Nr : ℕ} (G : Fin N → PGate k) (gr : Fin Nr → DirGate k) :
    Fin (N + Nr) → Fin k → ℝ :=
  Fin.append (fun l => (G l).g.w) (fun j => (gr j).u)

noncomputable def dC {N Nr : ℕ} (G : Fin N → PGate k) (gr : Fin Nr → DirGate k) :
    Fin (N + Nr) → BVec k → BVec k → ℝ :=
  Fin.append (fun l x y => thrCut (G l).g x y) (fun j x y => cut (gr j) x y)

/-- `F = ∑ c_l g_l + ∑ c'_j g'_j`. -/
noncomputable def FPR {N Nr p : ℕ} (c : Fin N → ZMod p) (G : Fin N → PGate k)
    (cr : Fin Nr → ZMod p) (gr : Fin Nr → DirGate k) (x y : BVec k) : ZMod p :=
  combo c (fun l x y => (G l).g.fires x y) x y + combo cr (fun j x y => (gr j).fires x y) x y

theorem combo_dir_jump {Nr p : ℕ} (cr : Fin Nr → ZMod p) (gr : Fin Nr → DirGate k)
    {I J : Finset (Fin k)} (hIJ : Disjoint I J) {x : BVec k} (hx : Applicable I J x) (y : BVec k) :
    combo cr (fun j x y => (gr j).fires x y) (moveApply I J x) y -
        combo cr (fun j x y => (gr j).fires x y) x y =
      ∑ j ∈ univ.filter (fun j => cr j ≠ 0), cr j * ((jumpT (gr j).u (cut (gr j) x y) I J : ℤ) :
        ZMod p) := by
  unfold combo
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, jump_dir (gr j) hIJ hx y]
  split_ifs with h
  · rfl
  · push Not at h
    rw [h, zero_mul]

/-- **The inner problem with added regular gates.** -/
theorem inner_bound_PR {q p N Nr g₀ : ℕ} {Cq cq : ℝ} (hJ : JuntaConst q g₀ Cq cq)
    (hp : p.Prime) (hpq : ¬ p ∣ q) {α β c₀ c₁ ε₀ τ : ℝ} (hα : 1 / 2 < α) (hβ : 1 / 2 < β)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) (hε₀ : 0 < ε₀) (G : Fin N → PGate k) (B : Finset (Fin k))
    (hP : InP α β c₀ c₁ ε₀ B G) (gr : Fin Nr → DirGate k) (hfl : ∀ j, IsFlat τ (gr j).u)
    (c : Fin N → ZMod p) (cr : Fin Nr → ZMod p) (r : ZMod q)
    (hvan : VanishesOn q r (FPR c G cr gr))
    (T E : Finset (Fin k)) (hTB : T ⊆ B) (hET : E ⊆ T) (hE2 : 2 * E.card ≤ T.card)
    (hg₀ : g₀ ≤ T.card) (x₀ y₀ : BVec k) (J : Fin N → Prop) (hd : Fin N → Fin k)
    (X : Fin N → BVec k → BVec k → Prop) (hJhd : ∀ l, J l → (G l).head = some (hd l))
    (hjun : ∀ l, J l → ∀ x y, agreeOut T x₀ y₀ x y → ¬ X l x y →
      ((G l).g.fires x y ↔ (G l).ell T (hd l) x₀ y₀ (x (hd l)) (y (hd l))) ∧
      ∀ (h' : ℕ) (I J' : Finset (Fin k)), 1 ≤ h' → h' ≤ q / 2 → IsMove h' I J' → I ∪ J' ⊆ T →
        Applicable I J' x →
        ((G l).g.fires (moveApply I J' x) y ↔
          (G l).ell T (hd l) x₀ y₀ (moveApply I J' x (hd l)) (y (hd l))))
    (hlight : ∀ l, ¬ J l → ∀ i ∈ T \ E, (G l).head ≠ some i)
    (ε : ℝ) (a m' : ℕ) (hε : 0 < ε) (hε1 : ε < 1) (hm1 : 1 ≤ m')
    (hm : 2 * q * p * (1 + 3 * (T.card : ℝ) ^ (2 * (q / 2)) * ((N + Nr : ℕ) : ℝ)) ^ a *
      Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε)
    (hA : ∀ b : ZMod q, b ≠ r → muGLevel q b T x₀ y₀ (fun x y =>
      a < (AbarP (q / 2) c₁ ε₀ α c G x y).card + (AbarR (q / 2) τ cr gr x y).card) ≤ ε)
    (hX : ∀ b : ZMod q, b ≠ r → muGLevel q b T x₀ y₀ (fun x y => ∃ l, J l ∧ X l x y) ≤ ε) :
    muG T x₀ y₀ (fun x y => FPR c G cr gr x y ≠ 0) ≤
      Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / T.card + 1 / Real.sqrt T.card) := by
  set G' : Fin N → HeadGate k := fun l => toHG (G l) with hG'
  have hF : khF false c G' = combo c fun l x y => (G l).g.fires x y := khF_toHG c G
  have hvan' : ∀ x y, agreeOut T x₀ y₀ x y → OnLevel q r x y → FPR c G cr gr x y = 0 :=
    fun x y _ h => hvan x y h
  have hJid : ∀ x y, agreeOut T x₀ y₀ x y → ¬ (∃ l, J l ∧ X l x y) → ∀ h : ℕ, 1 ≤ h →
      h ≤ q / 2 → ∀ I J', IsMove h I J' → I ∪ J' ⊆ T \ E → Applicable I J' x →
        FPR c G cr gr (moveApply I J' x) y - FPR c G cr gr x y =
          ∑ l ∈ univ.filter (fun l => Fin.append (Heads.cMod c J) cr l ≠ 0),
              Fin.append (Heads.cMod c J) cr l *
                ((jumpT (wC G gr l) (dC G gr l x y) I J' : ℤ) : ZMod p) +
            ∑ i ∈ I, (Heads.aJ c G' T x₀ y₀ J hd i +
              Heads.cJ c G' T x₀ y₀ J hd i * ((y i : ℕ) : ZMod p)) -
            ∑ j ∈ J', (Heads.aJ c G' T x₀ y₀ J hd j +
              Heads.cJ c G' T x₀ y₀ J hd j * ((y j : ℕ) : ZMod p)) := by
    intro x y hag hXu h hh1 hh2 I J' hmv hsub happ
    have hP' := Heads.junta_identity c G' T x₀ y₀ J hd x y hmv.2.2 happ fun l hl => by
      have hXl : ¬ X l x y := fun h => hXu ⟨l, hl, h⟩
      obtain ⟨h1, h2⟩ := hjun l hl x y hag hXl
      have e := ellG_toHG (hJhd l hl) T x₀ y₀
      refine ⟨?_, ?_⟩
      · rw [e]
        exact h1
      · rw [e]
        exact h2 h I J' hh1 hh2 hmv (hsub.trans sdiff_subset) happ
    rw [hF] at hP'
    have e2 : ∀ l, (G' l).g = (G l).g := fun l => rfl
    simp only [e2] at hP'
    have hR := combo_dir_jump cr gr hmv.2.2 happ y
    rw [sum_split]
    simp only [wC, dC, Fin.append_left, Fin.append_right]
    unfold FPR
    have e : combo c (fun l x y => (G l).g.fires x y) (moveApply I J' x) y +
        combo cr (fun j x y => (gr j).fires x y) (moveApply I J' x) y -
        (combo c (fun l x y => (G l).g.fires x y) x y +
          combo cr (fun j x y => (gr j).fires x y) x y) =
        (combo c (fun l x y => (G l).g.fires x y) (moveApply I J' x) y -
          combo c (fun l x y => (G l).g.fires x y) x y) +
        (combo cr (fun j x y => (gr j).fires x y) (moveApply I J' x) y -
          combo cr (fun j x y => (gr j).fires x y) x y) := by ring
    rw [e, hP', hR]
    ring
  have hAct : ∀ b : ZMod q, b ≠ r → muGLevel q b T x₀ y₀ (fun x y =>
      a < (closureActive (q / 2) (T \ E) (wC G gr) (Fin.append (Heads.cMod c J) cr)
        (dC G gr) x y).card) ≤ ε := by
    intro b hb
    refine le_trans (Heads.muGLevel_mono fun x y _ hlt => lt_of_lt_of_le hlt ?_) (hA b hb)
    -- the combined active set
    have hsub : closureActive (q / 2) (T \ E) (wC G gr) (Fin.append (Heads.cMod c J) cr)
        (dC G gr) x y ⊆ (AbarP (q / 2) c₁ ε₀ α c G x y).map (Fin.castAddEmb Nr) ∪
          (AbarR (q / 2) τ cr gr x y).map (Fin.natAddEmb N) := by
      intro l' hl'
      simp only [closureActive, mem_filter, mem_univ, true_and] at hl'
      refine Fin.addCases (fun l hl' => ?_) (fun j hl' => ?_) l' hl'
      · simp only [wC, dC, Fin.append_left] at hl'
        refine mem_union_left _ (mem_map.mpr ⟨l, ?_, rfl⟩)
        exact closureActive_sub_AbarP hα hβ hc₀ hc₀₁ hε₀ G B hP c J (T \ E)
          (sdiff_subset.trans hTB) hlight (q / 2) x y
          (by simp only [closureActive, mem_filter, mem_univ, true_and]; exact hl')
      · simp only [wC, dC, Fin.append_right] at hl'
        refine mem_union_right _ (mem_map.mpr ⟨j, ?_, rfl⟩)
        simp only [AbarR, mem_filter, mem_univ, true_and]
        exact ⟨hl'.1, active_reg (gr j) (hfl j) (T \ E) (q / 2) hl'.2.1 hl'.2.2⟩
    calc (closureActive (q / 2) (T \ E) (wC G gr) (Fin.append (Heads.cMod c J) cr)
          (dC G gr) x y).card
        ≤ ((AbarP (q / 2) c₁ ε₀ α c G x y).map (Fin.castAddEmb Nr) ∪
            (AbarR (q / 2) τ cr gr x y).map (Fin.natAddEmb N)).card := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ = (AbarP (q / 2) c₁ ε₀ α c G x y).card + (AbarR (q / 2) τ cr gr x y).card := by
          rw [card_map, card_map]
  exact (hJ p hp hpq k E T hET hE2 x₀ y₀ (FPR c G cr gr) r hvan' (N + Nr) (wC G gr)
    (Fin.append (Heads.cMod c J) cr) (dC G gr) (Heads.aJ c G' T x₀ y₀ J hd)
    (Heads.cJ c G' T x₀ y₀ J hd) (fun x y => ∃ l, J l ∧ X l x y) hJid ε a m' hε hε1 hm1 hm hAct
    hX hg₀).1

end HTRem

end EpRigidity
