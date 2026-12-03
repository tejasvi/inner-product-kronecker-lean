import EpRigidity.Proofs.V4.HeadsInner
import EpRigidity.Proofs.V4.HeadsRandT

/-!
# Theorem 7.22: the inner problem at a good restriction

For `(T, out)` we classify the gates: a gate is *fixed-regime* if `H_x ∩ T = {h}`, `T` is typical,
`H_y ∩ T ⊆ {h}` and all four head configurations are far; it is *excluded or gated* if it has an
`x`-head in `T` and is not fixed-regime. `E` is the union of `H_x ∩ T` over the excluded and gated
gates. The fixed-regime gates are juntas of their head pair outside `𝒳_l` (Lemma 7.23); every
other gate has no `x`-head in `T ∖ E`. If `|T| ≥ g₀`, every level has mass at least `1/(2q)`,
`|E| ≤ |T|/2`, `2q μ(|Ā| > a) ≤ ε` and `4qNk^{−C²/2} ≤ ε`, Lemma 7.19 bounds `μ_{T,out}(F ≠ 0)`.
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

/-- The gate is fixed-regime at `(T, out)` (with its head `h`). -/
def FRg (t C : ℝ) (G : HeadGate k) (T : Finset (Fin k)) (x₀ y₀ : BVec k) : Prop :=
  ∃ h, G.Hx ∩ T = {h} ∧ Typical t G T ∧ G.Hy ∩ T ⊆ {h} ∧ FixedRegime C G T h x₀ y₀

/-- The gate is excluded or gated at `(T, out)`. -/
def BadG (t C : ℝ) (G : HeadGate k) (T : Finset (Fin k)) (x₀ y₀ : BVec k) : Prop :=
  (G.Hx ∩ T).Nonempty ∧ ¬ FRg t C G T x₀ y₀

/-- The excluded set `E`: the union of `H_x ∩ T` over the excluded and gated gates. -/
noncomputable def Eset {N : ℕ} (t C : ℝ) (G : Fin N → HeadGate k) (T : Finset (Fin k))
    (x₀ y₀ : BVec k) : Finset (Fin k) :=
  (univ.filter fun l => BadG t C (G l) T x₀ y₀).biUnion fun l => (G l).Hx ∩ T

theorem Eset_subset {N : ℕ} (t C : ℝ) (G : Fin N → HeadGate k) (T : Finset (Fin k))
    (x₀ y₀ : BVec k) : Eset t C G T x₀ y₀ ⊆ T := by
  intro i hi
  simp only [Eset, mem_biUnion, mem_filter, mem_univ, true_and] at hi
  obtain ⟨l, _, hl⟩ := hi
  exact (mem_inter.mp hl).2

theorem light_of_not_FRg {N : ℕ} {t C : ℝ} {G : Fin N → HeadGate k} {T : Finset (Fin k)}
    {x₀ y₀ : BVec k} {l : Fin N} (hl : ¬ FRg t C (G l) T x₀ y₀) :
    Disjoint (G l).Hx (T \ Eset t C G T x₀ y₀) := by
  rw [Finset.disjoint_left]
  intro i hiX hiTE
  have hiT := (mem_sdiff.mp hiTE).1
  have hiE := (mem_sdiff.mp hiTE).2
  apply hiE
  simp only [Eset, mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨l, ⟨⟨i, mem_inter.mpr ⟨hiX, hiT⟩⟩, hl⟩, mem_inter.mpr ⟨hiX, hiT⟩⟩

/-- The union bound for `μ_{T,out}`. -/
theorem muG_exists_le {N : ℕ} (T : Finset (Fin k)) (x₀ y₀ : BVec k)
    (P : Fin N → BVec k → BVec k → Prop) :
    muG T x₀ y₀ (fun x y => ∃ l, P l x y) ≤ ∑ l, muG T x₀ y₀ (P l) := by
  unfold muG
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (univ.filter fun z : BVec k × BVec k => agreeOut T x₀ y₀ z.1 z.2 ∧ ∃ l, P l z.1 z.2) ⊆
      univ.biUnion fun l => univ.filter fun z : BVec k × BVec k =>
        agreeOut T x₀ y₀ z.1 z.2 ∧ P l z.1 z.2 := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨hag, l, hl⟩ := hz
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨l, hag, hl⟩
  have h2 := (card_le_card hsub).trans card_biUnion_le
  have h3 : ((univ.filter fun z : BVec k × BVec k =>
      agreeOut T x₀ y₀ z.1 z.2 ∧ ∃ l, P l z.1 z.2).card : ℝ) ≤
      ∑ l, ((univ.filter fun z : BVec k × BVec k =>
        agreeOut T x₀ y₀ z.1 z.2 ∧ P l z.1 z.2).card : ℝ) := by exact_mod_cast h2
  convert h3 using 3
  ext z
  simp

/-- A fixed-regime gate is a junta of its head pair (Lemma 7.23). -/
theorem fr_junta {q K : ℕ} {t : ℕ} {τ C : ℝ} (hq : 2 ≤ q) (hK : 1 ≤ K) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hC : 1 ≤ C) (ht : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t)
    {G : HeadGate k} (hG : InGKt K τ G) {T : Finset (Fin k)} {x₀ y₀ : BVec k}
    (hfr : FRg t C G T x₀ y₀) :
    ∃ X : BVec k → BVec k → Prop, muG T x₀ y₀ X ≤ 2 * (k : ℝ) ^ (-(C ^ 2 / 2)) ∧
      ∀ x y, agreeOut T x₀ y₀ x y → ¬ X x y →
        (G.g.fires x y ↔ ellG G T (Classical.choose hfr) x₀ y₀ (x (Classical.choose hfr))
          (y (Classical.choose hfr))) ∧
        ∀ (h' : ℕ) (I J : Finset (Fin k)), 1 ≤ h' → h' ≤ q / 2 → IsMove h' I J → I ∪ J ⊆ T →
          Applicable I J x →
          (G.g.fires (moveApply I J x) y ↔ ellG G T (Classical.choose hfr) x₀ y₀
            (moveApply I J x (Classical.choose hfr)) (y (Classical.choose hfr))) := by
  obtain ⟨hx, htyp, hy, hfix⟩ := Classical.choose_spec hfr
  exact tp_lem_kh_fixed_holds q k K t τ C G T (Classical.choose hfr) x₀ y₀ hq hK hτ hτ1 hC ht hG
    hx hy htyp hfix

/-- **The inner problem at a good restriction.** -/
theorem muG_good {q p N g₀ K : ℕ} {Cq cq : ℝ} (hJ : JuntaConst q g₀ Cq cq) (hq : 2 ≤ q)
    (hp : p.Prime) (hpq : ¬ p ∣ q) {τ C ε : ℝ} {t : ℕ} (hk : 0 < k) (hK : 1 ≤ K) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hC : 1 ≤ C) (hε : 0 < ε) (hε1 : ε < 1)
    (ht : 128 * ((q / 2 : ℕ) : ℝ) ^ 2 * τ ^ 2 * k / (C ^ 2 * Real.log k) ≤ t)
    (G : Fin N → HeadGate k) (c : Fin N → ZMod p) (r : ZMod q) (hG : ∀ l, InGKt K τ (G l))
    (hvan : VanishesOn q r (khF false c G)) (T : Finset (Fin k)) (x₀ y₀ : BVec k)
    (hlev : lamQ q ^ T.card ≤ 1 / (2 * q)) (hg₀ : g₀ ≤ T.card)
    (hE2 : 2 * (Eset t C G T x₀ y₀).card ≤ T.card) (a m' : ℕ) (hm1 : 1 ≤ m')
    (hm : 2 * q * p * (1 + 3 * (T.card : ℝ) ^ (2 * (q / 2)) * N) ^ a *
      Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε)
    (hA : 2 * q * muG T x₀ y₀ (fun x y => a < (Abar (q / 2) τ c G x y).card) ≤ ε)
    (hX : 4 * q * N * (k : ℝ) ^ (-(C ^ 2 / 2)) ≤ ε) :
    muG T x₀ y₀ (fun x y => khF false c G x y ≠ 0) ≤
      Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / T.card + 1 / Real.sqrt T.card) := by
  set J : Fin N → Prop := fun l => FRg t C (G l) T x₀ y₀ with hJdef
  set hd : Fin N → Fin k := fun l => if h : J l then Classical.choose h else ⟨0, hk⟩ with hhd
  set X : Fin N → BVec k → BVec k → Prop := fun l =>
    if h : J l then Classical.choose (fr_junta hq hK hτ hτ1 hC ht (hG l) h) else fun _ _ => False
    with hXdef
  have hXl : ∀ l, J l → muG T x₀ y₀ (X l) ≤ 2 * (k : ℝ) ^ (-(C ^ 2 / 2)) ∧
      ∀ x y, agreeOut T x₀ y₀ x y → ¬ X l x y →
        ((G l).g.fires x y ↔ ellG (G l) T (hd l) x₀ y₀ (x (hd l)) (y (hd l))) ∧
        ∀ (h' : ℕ) (I J' : Finset (Fin k)), 1 ≤ h' → h' ≤ q / 2 → IsMove h' I J' → I ∪ J' ⊆ T →
          Applicable I J' x →
          ((G l).g.fires (moveApply I J' x) y ↔
            ellG (G l) T (hd l) x₀ y₀ (moveApply I J' x (hd l)) (y (hd l))) := by
    intro l hl
    have hX' : X l = Classical.choose (fr_junta hq hK hτ hτ1 hC ht (hG l) hl) := by
      simp only [hXdef, dif_pos hl]
    have hd' : hd l = Classical.choose hl := by simp only [hhd, dif_pos hl]
    rw [hX', hd']
    exact Classical.choose_spec (fr_junta hq hK hτ hτ1 hC ht (hG l) hl)
  have hR1 : ∀ l, (G l).wo = 0 ∨ IsFlat τ (G l).wo := fun l => (hG l).2.2.1
  have hlight : ∀ l, ¬ J l → Disjoint (G l).Hx (T \ Eset t C G T x₀ y₀) :=
    fun l hl => light_of_not_FRg hl
  have hAlev : ∀ b : ZMod q, b ≠ r →
      muGLevel q b T x₀ y₀ (fun x y => a < (Abar (q / 2) τ c G x y).card) ≤ ε :=
    fun b _ => (muGLevel_le hq hlev x₀ y₀ b _).trans hA
  have hXsum : muG T x₀ y₀ (fun x y => ∃ l, J l ∧ X l x y) ≤
      N * (2 * (k : ℝ) ^ (-(C ^ 2 / 2))) := by
    refine (muG_exists_le T x₀ y₀ (fun l x y => J l ∧ X l x y)).trans ?_
    calc ∑ l, muG T x₀ y₀ (fun x y => J l ∧ X l x y)
        ≤ ∑ _l : Fin N, 2 * (k : ℝ) ^ (-(C ^ 2 / 2)) := by
          refine Finset.sum_le_sum fun l _ => ?_
          by_cases hl : J l
          · refine le_trans ?_ (hXl l hl).1
            unfold muG
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast card_le_card fun z hz => by
              simp only [mem_filter, mem_univ, true_and] at hz ⊢
              exact ⟨hz.1, hz.2.2⟩
          · have : muG T x₀ y₀ (fun x y => J l ∧ X l x y) = 0 := by
              unfold muG
              simp [hl]
            rw [this]
            positivity
      _ = N * (2 * (k : ℝ) ^ (-(C ^ 2 / 2))) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hXlev : ∀ b : ZMod q, b ≠ r → muGLevel q b T x₀ y₀ (fun x y => ∃ l, J l ∧ X l x y) ≤ ε := by
    intro b _
    refine (muGLevel_le hq hlev x₀ y₀ b _).trans ?_
    have hq0 : (0 : ℝ) ≤ 2 * q := by positivity
    calc 2 * q * muG T x₀ y₀ (fun x y => ∃ l, J l ∧ X l x y)
        ≤ 2 * q * (N * (2 * (k : ℝ) ^ (-(C ^ 2 / 2)))) := mul_le_mul_of_nonneg_left hXsum hq0
      _ = 4 * q * N * (k : ℝ) ^ (-(C ^ 2 / 2)) := by ring
      _ ≤ ε := hX
  exact inner_bound hJ hp hpq G c r hvan τ hR1 T (Eset t C G T x₀ y₀) (Eset_subset t C G T x₀ y₀)
    hE2 hg₀ x₀ y₀ J hd X (fun l hl => (hXl l hl).2) hlight ε a m' hε hε1 hm1 hm hAlev hXlev

end Heads

end EpRigidity
