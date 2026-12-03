import EpRigidity.Proofs.V4.HTFixed
import EpRigidity.Proofs.V4.HTGated
import EpRigidity.Proofs.V4.HeadsInner

/-!
# The inner problem of Theorem 7.27

Fix `T ⊆ B`, the outside `(x₀, y₀)` and `E ⊆ T` with `|E| ≤ |T|/2`. A gate with data in `𝒫` is the
gate with head sets `H_x = H_y = {h(g)}` (`toHG`). Every gate is either a *junta gate* with head
`h ∈ T`, which outside an event `𝒳_l` equals `ℓ_l(x_h, y_h)` at `x` and at every `x^ω` for moves
inside `T` (Lemma 7.29), or its head is not in `T ∖ E`. Lemma 7.19 applies with `G = T` (the junta
identity is that of the proof of Theorem 7.22). A gate of the second kind with `c_l ≠ 0` is active
for moves inside `T ∖ E` only if `w°_l ≠ 0` and `|d_l| ≤ 2h₀c₁ε₀^{−α}s^x_lk^{−α}`: on `T ∖ E` its
weights are body weights, at most `c₁ε₀^{−α}s^x_lk^{−α}` by (23) of Section 7.6, and the range vanishes if
`w°_l = 0` (Lemma 7.28). This window does not depend on `T`.
-/

open Finset

namespace EpRigidity

namespace HTInner

open TP Classical

variable {k : ℕ}

/-- The gate with head sets `H_x = H_y = {h(g)}`. -/
def toHG (G : PGate k) : HeadGate k := ⟨G.g, G.head.toFinset, G.head.toFinset⟩

theorem zeroOn_toFinset (hd : Option (Fin k)) (u : Fin k → ℝ) :
    zeroOn hd.toFinset u = zeroAt hd u := by
  funext i
  rcases hd with _ | h
  · simp [zeroOn, zeroAt]
  · simp only [zeroOn, zeroAt, Option.toFinset_some, mem_singleton, Option.some.injEq]
    by_cases hi : i = h
    · simp [hi]
    · simp [hi, Ne.symm hi]

theorem toHG_wo (G : PGate k) : (toHG G).wo = G.wo := by
  unfold HeadGate.wo PGate.wo toHG
  rw [zeroOn_toFinset]

theorem toHG_vo (G : PGate k) : (toHG G).vo = G.vo := by
  unfold HeadGate.vo PGate.vo toHG
  rw [zeroOn_toFinset]

theorem khF_toHG {N p : ℕ} (c : Fin N → ZMod p) (G : Fin N → PGate k) :
    khF false c (fun l => toHG (G l)) = combo c fun l x y => (G l).g.fires x y := by
  unfold khF realize toHG
  simp

theorem ellG_toHG {G : PGate k} {h : Fin k} (hh : G.head = some h) (T : Finset (Fin k))
    (x₀ y₀ : BVec k) (a b : Fin 2) :
    ellG (toHG G) T h x₀ y₀ a b ↔ G.ell T h x₀ y₀ a b := by
  have hM : Mpr (toHG G) h = G.g.v h := by simp [Mpr, toHG, hh]
  have hE : EsT (toHG G) T = G.EsT T := by
    unfold EsT PGate.EsT
    rw [toHG_wo, toHG_vo]
  unfold ellG PGate.ell
  rw [hM, hE]
  rfl

/-- The fixed activity window `2h₀c₁ε₀^{−α}s^x k^{−α}` of Lemma 7.28. -/
noncomputable def winP (h₀ : ℕ) (c₁ ε₀ α : ℝ) (G : PGate k) : ℝ :=
  2 * h₀ * c₁ * ε₀ ^ (-α) * G.sx * (k : ℝ) ^ (-α)

/-- The gates (with `c_l ≠ 0` and `w°_l ≠ 0`) whose cut lies in the fixed window. -/
noncomputable def AbarP {N p : ℕ} (h₀ : ℕ) (c₁ ε₀ α : ℝ) (c : Fin N → ZMod p)
    (G : Fin N → PGate k) (x y : BVec k) : Finset (Fin N) :=
  univ.filter fun l => c l ≠ 0 ∧ (G l).wo ≠ 0 ∧ |thrCut (G l).g x y| ≤ winP h₀ c₁ ε₀ α (G l)

/-- A gate of the threshold part is active only if its cut lies in the fixed window. -/
theorem closureActive_sub_AbarP {α β c₀ c₁ ε₀ : ℝ} (hα : 1 / 2 < α) (hβ : 1 / 2 < β)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) (hε₀ : 0 < ε₀) {N p : ℕ} (G : Fin N → PGate k)
    (B : Finset (Fin k)) (hP : InP α β c₀ c₁ ε₀ B G) (c : Fin N → ZMod p) (J : Fin N → Prop)
    (S : Finset (Fin k)) (hSB : S ⊆ B) (hlight : ∀ l, ¬ J l → ∀ i ∈ S, (G l).head ≠ some i)
    (h₀ : ℕ) (x y : BVec k) :
    closureActive h₀ S (fun l => (G l).g.w) (Heads.cMod c J) (fun l x y => thrCut (G l).g x y)
      x y ⊆ AbarP h₀ c₁ ε₀ α c G x y := by
  intro l hl
  simp only [closureActive, mem_filter, mem_univ, true_and] at hl
  obtain ⟨hc', hlo, hhi⟩ := hl
  have hJ : ¬ J l := fun h => hc' (by simp [Heads.cMod, h])
  have hc : c l ≠ 0 := by simpa [Heads.cMod, hJ] using hc'
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  have hsx := HTLight.sx_nonneg (hP.1 l).1
  set Bw : ℝ := c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α) with hBw
  have hBw0 : 0 ≤ Bw := by positivity
  have hwS : ∀ i ∈ S, (G l).g.w i = (G l).wo i := fun i hi => HTLight.w_eq_wo (hlight l hJ i hi)
  have hh0 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
  have hpos : 0 < (h₀ : ℝ) * rho S (G l).g.w := by linarith
  by_cases hwo : (G l).wo = 0
  · exfalso
    have hr : rho S (G l).g.w = 0 :=
      FlatLO.rho_eq_zero_of _ _ fun i hi => by rw [hwS i hi, hwo]; rfl
    rw [hr, mul_zero] at hpos
    exact lt_irrefl _ hpos
  · have hr : rho S (G l).g.w ≤ 2 * Bw := by
      refine FlatLO.rho_le_two_mul _ _ hBw0 fun i hi => ?_
      rw [hwS i hi]
      exact (HTDefP.part_ii α β c₀ c₁ ε₀ k B G hα hβ hc₀ hc₀₁ hε₀ hP l i (hSB hi)
        (hlight l hJ i hi)).1.2
    simp only [AbarP, mem_filter, mem_univ, true_and]
    refine ⟨hc, hwo, ?_⟩
    have hwin : (h₀ : ℝ) * rho S (G l).g.w ≤ winP h₀ c₁ ε₀ α (G l) := by
      unfold winP
      have := mul_le_mul_of_nonneg_left hr hh0
      calc (h₀ : ℝ) * rho S (G l).g.w ≤ h₀ * (2 * Bw) := this
        _ = 2 * h₀ * c₁ * ε₀ ^ (-α) * (G l).sx * (k : ℝ) ^ (-α) := by rw [hBw]; ring
    rw [abs_le]
    constructor <;> linarith

/-- **The inner problem**: Lemma 7.19 with `G = T`, the set `E`, the junta gates and the threshold
part. -/
theorem inner_bound_P {q p N g₀ : ℕ} {Cq cq : ℝ} (hJ : JuntaConst q g₀ Cq cq) (hp : p.Prime)
    (hpq : ¬ p ∣ q) {α β c₀ c₁ ε₀ : ℝ} (hα : 1 / 2 < α) (hβ : 1 / 2 < β) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ c₁) (hε₀ : 0 < ε₀) (G : Fin N → PGate k) (B : Finset (Fin k))
    (hP : InP α β c₀ c₁ ε₀ B G) (c : Fin N → ZMod p) (r : ZMod q)
    (hvan : VanishesOn q r (combo c fun l x y => (G l).g.fires x y))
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
    (hm : 2 * q * p * (1 + 3 * (T.card : ℝ) ^ (2 * (q / 2)) * N) ^ a *
      Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε)
    (hA : ∀ b : ZMod q, b ≠ r →
      muGLevel q b T x₀ y₀ (fun x y => a < (AbarP (q / 2) c₁ ε₀ α c G x y).card) ≤ ε)
    (hX : ∀ b : ZMod q, b ≠ r → muGLevel q b T x₀ y₀ (fun x y => ∃ l, J l ∧ X l x y) ≤ ε) :
    muG T x₀ y₀ (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0) ≤
      Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / T.card + 1 / Real.sqrt T.card) := by
  set G' : Fin N → HeadGate k := fun l => toHG (G l) with hG'
  have hF : khF false c G' = combo c fun l x y => (G l).g.fires x y := khF_toHG c G
  have hvan' : ∀ x y, agreeOut T x₀ y₀ x y → OnLevel q r x y → khF false c G' x y = 0 :=
    fun x y _ h => by rw [hF]; exact hvan x y h
  have hJid : ∀ x y, agreeOut T x₀ y₀ x y → ¬ (∃ l, J l ∧ X l x y) → ∀ h : ℕ, 1 ≤ h →
      h ≤ q / 2 → ∀ I J', IsMove h I J' → I ∪ J' ⊆ T \ E → Applicable I J' x →
        khF false c G' (moveApply I J' x) y - khF false c G' x y =
          ∑ l ∈ univ.filter (fun l => Heads.cMod c J l ≠ 0), Heads.cMod c J l *
              ((jumpT ((fun l => (G' l).g.w) l) ((fun l x y => thrCut (G' l).g x y) l x y) I J' :
                ℤ) : ZMod p) +
            ∑ i ∈ I, (Heads.aJ c G' T x₀ y₀ J hd i +
              Heads.cJ c G' T x₀ y₀ J hd i * ((y i : ℕ) : ZMod p)) -
            ∑ j ∈ J', (Heads.aJ c G' T x₀ y₀ J hd j +
              Heads.cJ c G' T x₀ y₀ J hd j * ((y j : ℕ) : ZMod p)) := by
    intro x y hag hXu h hh1 hh2 I J' hmv hsub happ
    refine Heads.junta_identity c G' T x₀ y₀ J hd x y hmv.2.2 happ fun l hl => ?_
    have hXl : ¬ X l x y := fun h => hXu ⟨l, hl, h⟩
    obtain ⟨h1, h2⟩ := hjun l hl x y hag hXl
    have e := ellG_toHG (hJhd l hl) T x₀ y₀
    refine ⟨?_, ?_⟩
    · rw [e]
      exact h1
    · rw [e]
      exact h2 h I J' hh1 hh2 hmv (hsub.trans sdiff_subset) happ
  have hAct : ∀ b : ZMod q, b ≠ r → muGLevel q b T x₀ y₀ (fun x y =>
      a < (closureActive (q / 2) (T \ E) (fun l => (G' l).g.w) (Heads.cMod c J)
        (fun l x y => thrCut (G' l).g x y) x y).card) ≤ ε := by
    intro b hb
    refine le_trans (Heads.muGLevel_mono fun x y _ hlt => ?_) (hA b hb)
    exact lt_of_lt_of_le hlt (card_le_card (closureActive_sub_AbarP hα hβ hc₀ hc₀₁ hε₀ G B hP c
      J (T \ E) (sdiff_subset.trans hTB) hlight (q / 2) x y))
  have h := (hJ p hp hpq k E T hET hE2 x₀ y₀ (khF false c G') r hvan' N (fun l => (G' l).g.w)
    (Heads.cMod c J) (fun l x y => thrCut (G' l).g x y) (Heads.aJ c G' T x₀ y₀ J hd)
    (Heads.cJ c G' T x₀ y₀ J hd) (fun x y => ∃ l, J l ∧ X l x y) hJid ε a m' hε hε1 hm1 hm hAct
    hX hg₀).1
  rw [hF] at h
  exact h

end HTInner

end EpRigidity
