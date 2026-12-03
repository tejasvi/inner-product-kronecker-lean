import EpRigidity.Statements.S7RD
import EpRigidity.Proofs.V4.FrameAdditive

/-!
# The rows of `W_θ` at an input of the set (Step 3 of the proofs of Theorem 7.57 and Corollary 7.58)

Let `θ` consist of the gates with directions `v_l` that are active at `(x, y)`, with cuts `g_l` moved to the grid
(`MovedCut`: the comparisons of `g_l` with the differences `v_l(i) − v_l(j)`, `i ≠ j`, and with `0` agree with
those of the cut `d_l`, strictly at the differences). Then for `i ≠ j`,
`W_θ[i, j] = ∑_l T^{d_l}_{v_l}[i, j] + κ` with `κ = ∑_{l∈A} [g_l ≤ 0]`, because an inactive gate does not jump
and `U^{g_l}_l[i, j] = T^{d_l}_{v_l}[i, j] + [g_l ≤ 0]` (`W_active`). By the swap formula the sum of the jumps
is the change of `L` under the swap `x ↦ x^{ij}`.
* Level `0`, `q ≥ 2` (Theorem 7.63(b)): `W_θ[i, j] = y_i + y_j + κ` on `x̄ × x`, so every row of `W_θ` lies in
  `{β, β + 𝟙}` with `β = y_x`, and `W_θ ∈ 𝓔` (`rows_level0`).
* Level `1`, `q ≥ 3` (Theorem 7.63(a)), for a circuit made of additive gates, the gates with directions `v_l`
  and further gates `g'_s`: the additive gates contribute `α(i) + β'(j)`, so
  `W_θ + M = (𝟙 + y_{x̄}) ⊗ y_x − α ⊗ 𝟙 − 𝟙 ⊗ β' + κ` on `x̄ × x`, where `M` is the sum of the jump matrices of
  the active gates `g'_s`. Every row of `W_θ + M` lies in `{β, β + 𝟙, β + y_x, β + y_x + 𝟙}`, so
  `W_θ + M ∈ 𝓔` (`rows_level1`).
-/

open Finset

namespace EpRigidity

namespace RDMainRows

open TP Classical

variable {k N : ℕ}

/-- For a moved cut, `U^g_v[i, j] = T^d_v[i, j] + [g ≤ 0]` over `𝔽₂` (`i ≠ j`). -/
theorem U_moved {v : Fin k → ℝ} {d g : ℝ} (h : MovedCut k v d g) {i j : Fin k} (hij : i ≠ j) :
    (if g < v i - v j then (1 : ZMod 2) else 0) = jumpNC v d i j + (if g ≤ 0 then 1 else 0) := by
  unfold jumpNC
  rw [if_congr (h.2.2.2 i j hij).2 rfl rfl, if_congr h.2.2.1 rfl rfl]
  ring

/-- `W_θ` of the active gates with moved cuts: the sum of all jumps plus a constant. -/
theorem W_active (v : Fin N → Fin k → ℝ) (t : Fin N → BVec k → ℝ) (x y : BVec k) (g : Fin N → ℝ)
    (hmove : ∀ l, ActiveNC (⟨v l, t l⟩ : DirGate k) x y →
      MovedCut k (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) (g l))
    {i j : Fin k} (hij : i ≠ j) :
    WθRD v ⟨univ.filter fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y, g⟩ i j =
      ∑ l, jumpNC (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) i j +
        ∑ l ∈ univ.filter (fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y),
          (if g l ≤ 0 then (1 : ZMod 2) else 0) := by
  unfold WθRD
  have e1 : ∑ l, jumpNC (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) i j =
      ∑ l ∈ univ.filter (fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y),
        jumpNC (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) i j := by
    rw [sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rfl
    · exact FrameAdditive.jumpNC_inactive (⟨v l, t l⟩ : DirGate k) h i j
  rw [e1, ← sum_add_distrib]
  exact sum_congr rfl fun l hl => U_moved (hmove l (mem_filter.mp hl).2) hij

/-- **Rows at level `0`.** -/
theorem rows_level0 {q : ℕ} (hq : 2 ≤ q) (v : Fin N → Fin k → ℝ) (t : Fin N → BVec k → ℝ)
    (α : ZMod 2) (x y : BVec k) (hlev : IPq q x y)
    (hC : parL (fun l => (⟨v l, t l⟩ : DirGate k)) x y = α ↔ IPq q x y)
    (hsw : ∀ i j, x i = 0 → x j = 1 →
      (parL (fun l => (⟨v l, t l⟩ : DirGate k)) (bswap x i j) y = α ↔ IPq q (bswap x i j) y))
    (g : Fin N → ℝ)
    (hmove : ∀ l, ActiveNC (⟨v l, t l⟩ : DirGate k) x y →
      MovedCut k (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) (g l)) :
    InE x (WθRD v ⟨univ.filter fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y, g⟩ + 0) := by
  have hM2 := (FrameBasic.nc_thm_M2_holds q k N _ α x y hC hsw).2 hq
    ((FrameBasic.IPq_iff_cast x y).mp hlev)
  set κ : ZMod 2 := ∑ l ∈ univ.filter (fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y),
    (if g l ≤ 0 then (1 : ZMod 2) else 0) with hκ
  refine ⟨0, fun j => zb (y j), fun i hi => ⟨zb (y i) + κ, 0, fun j hj => ?_⟩⟩
  have hij : i ≠ j := DT.bswap_ne hi hj
  have hS : ∑ l, jumpNC (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) i j = zb (y i) + zb (y j) :=
    (FrameAdditive.parL_swap (fun l => (⟨v l, t l⟩ : DirGate k)) hi hj).symm.trans (hM2 i j hi hj)
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [W_active v t x y g hmove hij, hS]
  ring

/-- `L` of two families of gates side by side. -/
theorem parL_append {N₁ N₂ : ℕ} (g₁ : Fin N₁ → DirGate k) (g₂ : Fin N₂ → DirGate k) (x y : BVec k) :
    parL (Fin.append g₁ g₂) x y = parL g₁ x y + parL g₂ x y := by
  unfold parL
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The jump matrix of the gates `g'`: the sum over the active ones. -/
noncomputable def jumpSum {Ne : ℕ} (ge : Fin Ne → DirGate k) (x y : BVec k) : Fin k → Fin k → ZMod 2 :=
  fun i j => ∑ s ∈ univ.filter (fun s => ActiveNC (ge s) x y), jumpNC (ge s).u (cut (ge s) x y) i j

theorem jumpSum_eq {Ne : ℕ} (ge : Fin Ne → DirGate k) (x y : BVec k) (i j : Fin k) :
    jumpSum ge x y i j = ∑ s, jumpNC (ge s).u (cut (ge s) x y) i j := by
  unfold jumpSum
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rfl
  · exact (FrameAdditive.jumpNC_inactive (ge s) h i j).symm

/-- **Rows at level `1`** for additive gates, the gates with directions `v_l`, and further gates `g'`. -/
theorem rows_level1 {q Na Ne : ℕ} (hq : 3 ≤ q) (ga : Fin Na → DirGate k)
    (hadd : ∀ j, IsAdditiveDir (ga j).u) (v : Fin N → Fin k → ℝ) (t : Fin N → BVec k → ℝ)
    (ge : Fin Ne → DirGate k) (α : ZMod 2) (x y : BVec k) (hlev : OnLevel q 1 x y)
    (hC : parL ga x y + parL (fun l => (⟨v l, t l⟩ : DirGate k)) x y + parL ge x y = α ↔ IPq q x y)
    (hsw : ∀ i j, x i = 0 → x j = 1 →
      (parL ga (bswap x i j) y + parL (fun l => (⟨v l, t l⟩ : DirGate k)) (bswap x i j) y +
          parL ge (bswap x i j) y = α ↔ IPq q (bswap x i j) y))
    (g : Fin N → ℝ)
    (hmove : ∀ l, ActiveNC (⟨v l, t l⟩ : DirGate k) x y →
      MovedCut k (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) (g l)) :
    InE x (WθRD v ⟨univ.filter fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y, g⟩ + jumpSum ge x y) := by
  set gG : Fin N → DirGate k := fun l => (⟨v l, t l⟩ : DirGate k) with hgG
  set G := Fin.append (Fin.append ga gG) ge with hG
  have hPG : ∀ x' : BVec k, parL G x' y = parL ga x' y + parL gG x' y + parL ge x' y := fun x' => by
    rw [hG, parL_append, parL_append]
  have hM2 := (FrameBasic.nc_thm_M2_holds q k _ G α x y (by rw [hPG]; exact hC)
    (fun i j hi hj => by rw [hPG]; exact hsw i j hi hj)).1 hq hlev
  choose αf βf hαβ using fun a => hadd a x (cut (ga a) x y)
  set κ : ZMod 2 := ∑ l ∈ univ.filter (fun l => ActiveNC (⟨v l, t l⟩ : DirGate k) x y),
    (if g l ≤ 0 then (1 : ZMod 2) else 0) with hκ
  refine ⟨fun j => zb (y j), fun j => -(∑ a, βf a j),
    fun i hi => ⟨κ - ∑ a, αf a i, 1 + zb (y i), fun j hj => ?_⟩⟩
  have hij : i ≠ j := DT.bswap_ne hi hj
  have hM := hM2 i j hi hj
  rw [hPG, hPG] at hM
  have e1 := FrameAdditive.parL_swap (y := y) ga hi hj
  have e2 := FrameAdditive.parL_swap (y := y) gG hi hj
  have e3 := FrameAdditive.parL_swap (y := y) ge hi hj
  have hA : ∑ a, jumpNC (ga a).u (cut (ga a) x y) i j = ∑ a, αf a i + ∑ a, βf a j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => hαβ a i j hi hj
  have hS : ∑ l, jumpNC (v l) (cut (⟨v l, t l⟩ : DirGate k) x y) i j =
      ∑ l, jumpNC (gG l).u (cut (gG l) x y) i j := rfl
  simp only [Pi.add_apply]
  rw [W_active v t x y g hmove hij, jumpSum_eq, hS]
  rw [hA] at e1
  linear_combination hM - e1 - e2 - e3

end RDMainRows

end EpRigidity
