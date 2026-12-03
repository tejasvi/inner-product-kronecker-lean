import EpRigidity.Proofs.V4.HTInner
import EpRigidity.Proofs.V4.HeadsMain3

/-!
# Theorem 7.27: the averaging over the restriction

For `T ⊆ B` with `|T| = t` and an outside `(x₀, y₀)`, let `E` be the set of heads `h ∈ T` of gated
gates and call a gate with head `h ∈ T` that is fixed-regime a junta gate.
* Pointwise (`pointwise`): if `2|E| ≤ t` and `μ_{T,out}(|Ā| > a | L_b) ≤ ε` for every `b ≠ r`, the
  inner problem gives `μ_{T,out}(F ≠ 0) ≤ C_q(ε + (v + ln p)/t + t^{−1/2})`; otherwise one of
  `2|E|/t` and `∑_{b≠r} μ(|Ā| > a | L_b)/ε ≤ 2q² μ(|Ā| > a)/ε` exceeds `1 ≥ μ_{T,out}(F ≠ 0)`. The
  event of Lemma 7.19 for the junta gates has conditional measure at most
  `2q·N·2k^{−C²/2} ≤ ε` by Lemma 7.29.
* Averaging (`avg_bound`): `Pr[F ≠ 0] = 𝔼_out μ_{T,out}(F ≠ 0)` for every `T`; summing the pointwise
  bound over the outside and over the uniform `t`-subsets `T` of `B`, a head lies in `T` with
  probability `t/|B|`, a gate with its head in `T` is gated with probability at most `β_g`
  (Lemma 7.30), and `Pr[|Ā| > a] ≤ 𝔼|Ā|/(a + 1) ≤ N C_A k^{−α}/(a + 1)` (Lemma 7.28). Hence
  `Pr[F ≠ 0] ≤ C_q(ε + (v + ln p)/t + t^{−1/2}) + 2Nβ_g/|B| + 2q²NC_Ak^{−α}/((a + 1)ε)`.
-/

open Finset

namespace EpRigidity

namespace HTAvg

open TP Classical HTInner

variable {k : ℕ}

/-- The heads of the gated gates at `(T, out)`. -/
noncomputable def Eset {N : ℕ} (C : ℝ) (G : Fin N → PGate k) (T : Finset (Fin k))
    (x₀ y₀ : BVec k) : Finset (Fin k) :=
  T.filter fun h => ∃ l, (G l).head = some h ∧ ¬ (G l).FixedRegime C T h x₀ y₀

/-- The junta gates at `(T, out)`. -/
def Jg {N : ℕ} (C : ℝ) (G : Fin N → PGate k) (T : Finset (Fin k)) (x₀ y₀ : BVec k)
    (l : Fin N) : Prop :=
  ∃ h, (G l).head = some h ∧ h ∈ T ∧ (G l).FixedRegime C T h x₀ y₀

/-- The conclusion of Lemma 7.29 for one gate. -/
def FixedConcl {N : ℕ} (q : ℕ) (C : ℝ) (G : Fin N → PGate k) (T : Finset (Fin k)) (l : Fin N)
    (h : Fin k) (x₀ y₀ : BVec k) : Prop :=
  ∃ X : BVec k → BVec k → Prop, muG T x₀ y₀ X ≤ 2 * (k : ℝ) ^ (-(C ^ 2 / 2)) ∧
    ∀ x y, agreeOut T x₀ y₀ x y → ¬ X x y →
      ((G l).g.fires x y ↔ (G l).ell T h x₀ y₀ (x h) (y h)) ∧
      ∀ (h' : ℕ) (I J : Finset (Fin k)), 1 ≤ h' → h' ≤ q / 2 → IsMove h' I J → I ∪ J ⊆ T →
        Applicable I J x →
        ((G l).g.fires (moveApply I J x) y ↔ (G l).ell T h x₀ y₀ (moveApply I J x h) (y h))

theorem ind_le_div {P : Prop} {u v : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (h : P → v ≤ u) :
    Heads.ind P ≤ u / v := by
  by_cases hP : P
  · rw [Heads.ind_pos hP, le_div_iff₀ hv, one_mul]
    exact h hP
  · rw [Heads.ind_neg hP]
    positivity

/-- **The pointwise bound** at `(T, out)`. -/
theorem pointwise {q p N g₀ : ℕ} {Cq cq : ℝ} (hJ : JuntaConst q g₀ Cq cq) (hCq : 0 ≤ Cq)
    (hp : p.Prime) (hpq : ¬ p ∣ q) (hq : 2 ≤ q) {α β c₀ c₁ ε₀ C : ℝ} (hα : 1 / 2 < α)
    (hβ : 1 / 2 < β) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) (hε₀ : 0 < ε₀) (G : Fin N → PGate k)
    (B : Finset (Fin k)) (hP : InP α β c₀ c₁ ε₀ B G) (c : Fin N → ZMod p) (r : ZMod q)
    (hvan : VanishesOn q r (combo c fun l x y => (G l).g.fires x y)) (T : Finset (Fin k))
    (hTB : T ⊆ B) (hT1 : 1 ≤ T.card) (hg₀ : g₀ ≤ T.card) (hlev : lamQ q ^ T.card ≤ 1 / (2 * q))
    (x₀ y₀ : BVec k)
    (hfix : ∀ l h, (G l).head = some h → h ∈ T → (G l).FixedRegime C T h x₀ y₀ →
      FixedConcl q C G T l h x₀ y₀)
    (ε : ℝ) (a m' : ℕ) (hε : 0 < ε) (hε1 : ε < 1) (hm1 : 1 ≤ m')
    (hm : 2 * q * p * (1 + 3 * (T.card : ℝ) ^ (2 * (q / 2)) * N) ^ a *
      Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε)
    (hXε : 2 * q * (N * (2 * (k : ℝ) ^ (-(C ^ 2 / 2)))) ≤ ε) :
    muG T x₀ y₀ (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0) ≤
      Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / T.card + 1 / Real.sqrt T.card) +
        2 * (Eset C G T x₀ y₀).card / T.card +
        2 * q ^ 2 / ε * muG T x₀ y₀ (fun x y => a < (AbarP (q / 2) c₁ ε₀ α c G x y).card) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hTr : (0 : ℝ) < T.card := by exact_mod_cast hT1
  set Bnd : ℝ := Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / T.card +
    1 / Real.sqrt T.card) with hBnd
  have hBnd0 : 0 ≤ Bnd := by
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    positivity
  set μA : ℝ := muG T x₀ y₀ (fun x y => a < (AbarP (q / 2) c₁ ε₀ α c G x y).card) with hμA
  have hμA0 : 0 ≤ μA := Heads.muG_nonneg _ _ _ _
  have hE0 : (0 : ℝ) ≤ 2 * (Eset C G T x₀ y₀).card / T.card := by positivity
  have hle1 := Heads.muG_le_one T x₀ y₀
    (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0)
  -- bad case 1: too many gated heads
  by_cases hbad1 : T.card < 2 * (Eset C G T x₀ y₀).card
  · have : 1 ≤ 2 * ((Eset C G T x₀ y₀).card : ℝ) / T.card := by
      rw [le_div_iff₀ hTr, one_mul]
      exact_mod_cast hbad1.le
    have : 0 ≤ 2 * (q : ℝ) ^ 2 / ε * μA := by positivity
    linarith
  -- bad case 2: the activity hypothesis of Lemma 7.19 fails at some level
  by_cases hbad2 : ∃ b : ZMod q, b ≠ r ∧ ε <
      muGLevel q b T x₀ y₀ (fun x y => a < (AbarP (q / 2) c₁ ε₀ α c G x y).card)
  · obtain ⟨b, _, hb⟩ := hbad2
    have h1 := Heads.muGLevel_le hq hlev x₀ y₀ b
      (fun x y => a < (AbarP (q / 2) c₁ ε₀ α c G x y).card)
    have h2 : 1 ≤ 2 * (q : ℝ) ^ 2 / ε * μA := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε, one_mul]
      have : 2 * (q : ℝ) * μA ≤ 2 * q ^ 2 * μA := by
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
        have : (q : ℝ) ≤ q ^ 2 := by nlinarith
        nlinarith
      linarith
    linarith
  -- the good case: Lemma 7.19 on the inner problem
  push Not at hbad1 hbad2
  -- the junta gates and their events
  have hXex : ∀ l, ∃ Xl : BVec k → BVec k → Prop,
      (∀ h, (G l).head = some h → h ∈ T → (G l).FixedRegime C T h x₀ y₀ →
        muG T x₀ y₀ Xl ≤ 2 * (k : ℝ) ^ (-(C ^ 2 / 2)) ∧
        ∀ x y, agreeOut T x₀ y₀ x y → ¬ Xl x y →
          ((G l).g.fires x y ↔ (G l).ell T h x₀ y₀ (x h) (y h)) ∧
          ∀ (h' : ℕ) (I J : Finset (Fin k)), 1 ≤ h' → h' ≤ q / 2 → IsMove h' I J → I ∪ J ⊆ T →
            Applicable I J x →
            ((G l).g.fires (moveApply I J x) y ↔ (G l).ell T h x₀ y₀ (moveApply I J x h) (y h))) ∧
      (¬ Jg C G T x₀ y₀ l → Xl = fun _ _ => False) := by
    intro l
    by_cases hj : Jg C G T x₀ y₀ l
    · obtain ⟨h, hh, hhT, hfr⟩ := hj
      obtain ⟨X, hX1, hX2⟩ := hfix l h hh hhT hfr
      refine ⟨X, fun h' hh' _ _ => ?_, fun hn => absurd ⟨h, hh, hhT, hfr⟩ hn⟩
      have : h' = h := Option.some.inj (hh'.symm.trans hh)
      subst this
      exact ⟨hX1, hX2⟩
    · exact ⟨fun _ _ => False, fun h hh hhT hfr => absurd ⟨h, hh, hhT, hfr⟩ hj, fun _ => rfl⟩
  choose X hX using hXex
  have hT0 : 0 < k := by
    obtain ⟨i, _⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    exact Fin.pos i
  set hd : Fin N → Fin k := fun l => ((G l).head).getD ⟨0, hT0⟩ with hhd
  have hJhd : ∀ l, Jg C G T x₀ y₀ l → (G l).head = some (hd l) := by
    intro l ⟨h, hh, _, _⟩
    simp [hhd, hh]
  have hjun : ∀ l, Jg C G T x₀ y₀ l → ∀ x y, agreeOut T x₀ y₀ x y → ¬ X l x y →
      ((G l).g.fires x y ↔ (G l).ell T (hd l) x₀ y₀ (x (hd l)) (y (hd l))) ∧
      ∀ (h' : ℕ) (I J' : Finset (Fin k)), 1 ≤ h' → h' ≤ q / 2 → IsMove h' I J' → I ∪ J' ⊆ T →
        Applicable I J' x →
        ((G l).g.fires (moveApply I J' x) y ↔
          (G l).ell T (hd l) x₀ y₀ (moveApply I J' x (hd l)) (y (hd l))) := by
    intro l hj x y hag hXl
    obtain ⟨h, hh, hhT, hfr⟩ := hj
    have hhd' : hd l = h := by simp [hhd, hh]
    rw [hhd']
    exact ((hX l).1 h hh hhT hfr).2 x y hag hXl
  have hlight : ∀ l, ¬ Jg C G T x₀ y₀ l → ∀ i ∈ T \ Eset C G T x₀ y₀, (G l).head ≠ some i := by
    intro l hj i hi hh
    rw [mem_sdiff] at hi
    by_cases hfr : (G l).FixedRegime C T i x₀ y₀
    · exact hj ⟨i, hh, hi.1, hfr⟩
    · exact hi.2 (mem_filter.mpr ⟨hi.1, l, hh, hfr⟩)
  -- the event of the junta gates
  have hXb : ∀ b : ZMod q, b ≠ r →
      muGLevel q b T x₀ y₀ (fun x y => ∃ l, Jg C G T x₀ y₀ l ∧ X l x y) ≤ ε := by
    intro b _
    refine le_trans (Heads.muGLevel_le hq hlev x₀ y₀ b _) ?_
    have h1 : muG T x₀ y₀ (fun x y => ∃ l, Jg C G T x₀ y₀ l ∧ X l x y) ≤
        ∑ l, muG T x₀ y₀ (fun x y => Jg C G T x₀ y₀ l ∧ X l x y) := Heads.muG_exists_le _ _ _ _
    have h2 : ∀ l, muG T x₀ y₀ (fun x y => Jg C G T x₀ y₀ l ∧ X l x y) ≤
        2 * (k : ℝ) ^ (-(C ^ 2 / 2)) := by
      intro l
      by_cases hj : Jg C G T x₀ y₀ l
      · obtain ⟨h, hh, hhT, hfr⟩ := hj
        have hle : muG T x₀ y₀ (fun x y => Jg C G T x₀ y₀ l ∧ X l x y) ≤ muG T x₀ y₀ (X l) := by
          unfold muG
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card fun z hz => by
            simp only [mem_filter, mem_univ, true_and] at hz ⊢
            exact ⟨hz.1, hz.2.2⟩
        exact le_trans hle ((hX l).1 h hh hhT hfr).1
      · have : (fun x y => Jg C G T x₀ y₀ l ∧ X l x y) = fun _ _ => False := by
          funext x y
          simp [hj]
        rw [this, Heads.muG_false]
        positivity
    have h3 : ∑ l, muG T x₀ y₀ (fun x y => Jg C G T x₀ y₀ l ∧ X l x y) ≤
        N * (2 * (k : ℝ) ^ (-(C ^ 2 / 2))) := by
      calc _ ≤ ∑ _l : Fin N, 2 * (k : ℝ) ^ (-(C ^ 2 / 2)) := Finset.sum_le_sum fun l _ => h2 l
        _ = N * (2 * (k : ℝ) ^ (-(C ^ 2 / 2))) := by
            rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 2 * (q : ℝ) * muG T x₀ y₀ (fun x y => ∃ l, Jg C G T x₀ y₀ l ∧ X l x y) ≤
        2 * q * (N * (2 * (k : ℝ) ^ (-(C ^ 2 / 2)))) :=
      mul_le_mul_of_nonneg_left (le_trans h1 h3) (by positivity)
    linarith
  have hin := inner_bound_P hJ hp hpq hα hβ hc₀ hc₀₁ hε₀ G B hP c r hvan T
    (Eset C G T x₀ y₀) hTB (filter_subset _ _) hbad1 hg₀ x₀ y₀ (Jg C G T x₀ y₀) hd X hJhd hjun
    hlight ε a m' hε hε1 hm1 hm (fun b hb => hbad2 b hb) hXb
  have : 0 ≤ 2 * (q : ℝ) ^ 2 / ε * μA := by positivity
  linarith

/-! ## The averaging -/

/-- A coordinate `h ∈ B` lies in `t·#𝒯/|B|` of the `t`-subsets of `B`. -/
theorem card_mem_powersetCard (B : Finset (Fin k)) {h : Fin k} (hh : h ∈ B) {t : ℕ} (ht : 1 ≤ t) :
    (((B.powersetCard t).filter fun T => h ∈ T).card : ℝ) * B.card =
      t * (B.powersetCard t).card := by
  have hbij : ((B.powersetCard t).filter fun T => h ∈ T).card =
      ((B.erase h).powersetCard (t - 1)).card := by
    refine Finset.card_nbij' (fun T => T.erase h) (fun S => insert h S) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
      refine ⟨Finset.erase_subset_erase h hT.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hT.2, hT.1.2]
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hhS : h ∉ S := fun h' => by simpa using hS.1 h'
      refine ⟨⟨Finset.insert_subset hh (hS.1.trans (Finset.erase_subset h B)), ?_⟩,
        Finset.mem_insert_self h S⟩
      rw [Finset.card_insert_of_notMem hhS, hS.2]
      omega
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
      exact Finset.insert_erase hT.2
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS
      have hhS : h ∉ S := fun h' => by simpa using hS.1 h'
      exact Finset.erase_insert hhS
  rw [hbij, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_erase_of_mem hh]
  have hB : 1 ≤ B.card := Finset.card_pos.mpr ⟨h, hh⟩
  obtain ⟨n, hn⟩ : ∃ n, B.card = n + 1 := ⟨B.card - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [hn, hs, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have := Nat.add_one_mul_choose_eq n s
  have h' : ((n.choose s : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) * ((n + 1).choose (s + 1) : ℕ) := by
    exact_mod_cast (by linarith [this] : n.choose s * (n + 1) = (s + 1) * (n + 1).choose (s + 1))
  push_cast at h' ⊢
  linarith

/-- Markov's inequality for the size of a random set of gates. -/
theorem markov_card {N : ℕ} (S : BVec k → BVec k → Finset (Fin N)) (a : ℕ) :
    prXY (fun x y => a < (S x y).card) * (a + 1) ≤ ∑ l, prXY (fun x y => l ∈ S x y) := by
  simp only [Heads.prXY_eq_sum_ind]
  rw [← Finset.sum_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Heads.card_eq_sum_ind]
  by_cases h : a < (S z.1 z.2).card
  · rw [Heads.ind_pos h, one_mul]
    have : a + 1 ≤ (S z.1 z.2).card := h
    exact_mod_cast this
  · rw [Heads.ind_neg h, zero_mul]
    positivity

/-- The number of gates with their head in `T`. -/
noncomputable def nHT {N : ℕ} (G : Fin N → PGate k) (T : Finset (Fin k)) : ℝ :=
  ∑ l, Heads.ind (∃ h, (G l).head = some h ∧ h ∈ T)

/-- Summing `|E|` over the outside. -/
theorem sum_out_Eset {N : ℕ} (C : ℝ) (G : Fin N → PGate k) (T : Finset (Fin k)) {βg : ℝ}
    (hβ : ∀ l h, (G l).head = some h → h ∈ T → prXY (fun x y => ¬ (G l).FixedRegime C T h x y) ≤ βg) :
    ∑ z : BVec k × BVec k, ((Eset C G T z.1 z.2).card : ℝ) ≤ 4 ^ k * (βg * nHT G T) := by
  set Q : Fin N → BVec k → BVec k → Prop := fun l x y => ∃ h, (G l).head = some h ∧ h ∈ T ∧
    ¬ (G l).FixedRegime C T h x y with hQ
  have h1 : ∀ z : BVec k × BVec k, ((Eset C G T z.1 z.2).card : ℝ) ≤ ∑ l, Heads.ind (Q l z.1 z.2) := by
    intro z
    have hsub : Eset C G T z.1 z.2 ⊆ (univ.filter fun l => Q l z.1 z.2).biUnion
        fun l => ((G l).head).toFinset := by
      intro h hh
      simp only [Eset, mem_filter] at hh
      obtain ⟨hT, l, hl, hnf⟩ := hh
      exact mem_biUnion.mpr ⟨l, mem_filter.mpr ⟨mem_univ l, h, hl, hT, hnf⟩, by simp [hl]⟩
    have h2 := (card_le_card hsub).trans card_biUnion_le
    have h3 : ∑ l ∈ univ.filter (fun l => Q l z.1 z.2), (((G l).head).toFinset.card : ℝ) ≤
        ∑ l, Heads.ind (Q l z.1 z.2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hl : Q l z.1 z.2
      · rw [if_pos hl, Heads.ind_pos hl, Option.card_toFinset]
        rcases (G l).head with _ | _ <;> simp
      · rw [if_neg hl, Heads.ind_neg hl]
    have h2' : ((Eset C G T z.1 z.2).card : ℝ) ≤
        ∑ l ∈ univ.filter (fun l => Q l z.1 z.2), (((G l).head).toFinset.card : ℝ) := by
      exact_mod_cast h2
    linarith
  have h3 : ∀ l, ∑ z : BVec k × BVec k, Heads.ind (Q l z.1 z.2) ≤
      4 ^ k * (if ∃ h, (G l).head = some h ∧ h ∈ T then βg else 0) := by
    intro l
    have e : ∑ z : BVec k × BVec k, Heads.ind (Q l z.1 z.2) = 4 ^ k * prXY (Q l) := by
      rw [Heads.prXY_eq_sum_ind]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hl : ∃ h, (G l).head = some h ∧ h ∈ T
    · obtain ⟨h, hh, hhT⟩ := hl
      rw [if_pos ⟨h, hh, hhT⟩]
      refine le_trans (FlatBasic.prXY_mono fun x y hq => ?_) (hβ l h hh hhT)
      obtain ⟨h', hh', _, hn⟩ := hq
      have : h' = h := Option.some.inj (hh'.symm.trans hh)
      rwa [this] at hn
    · rw [if_neg hl]
      have : prXY (Q l) = prXY (fun _ _ : BVec k => False) :=
        FlatBasic.prXY_congr fun x y => ⟨fun ⟨h, hh, hhT, _⟩ => hl ⟨h, hh, hhT⟩, False.elim⟩
      rw [this]
      unfold prXY
      simp
  calc ∑ z : BVec k × BVec k, ((Eset C G T z.1 z.2).card : ℝ)
      ≤ ∑ z : BVec k × BVec k, ∑ l, Heads.ind (Q l z.1 z.2) := Finset.sum_le_sum fun z _ => h1 z
    _ = ∑ l, ∑ z : BVec k × BVec k, Heads.ind (Q l z.1 z.2) := Finset.sum_comm
    _ ≤ ∑ l, 4 ^ k * (if ∃ h, (G l).head = some h ∧ h ∈ T then βg else 0) :=
        Finset.sum_le_sum fun l _ => h3 l
    _ = 4 ^ k * (βg * nHT G T) := by
        unfold nHT
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : ∃ h, (G l).head = some h ∧ h ∈ T
        · rw [if_pos hl, Heads.ind_pos hl, mul_one]
        · rw [if_neg hl, Heads.ind_neg hl, mul_zero, mul_zero, mul_zero]

/-- The expected number of gates with their head in a uniform `t`-subset of `B`. -/
theorem sum_nHT {N : ℕ} (G : Fin N → PGate k) (B : Finset (Fin k)) {t : ℕ} (ht : 1 ≤ t) :
    ∑ T ∈ B.powersetCard t, nHT G T ≤ N * (t * (B.powersetCard t).card / B.card) := by
  have hB0 : (0 : ℝ) ≤ t * (B.powersetCard t).card / B.card := by positivity
  calc ∑ T ∈ B.powersetCard t, nHT G T
      = ∑ l, ∑ T ∈ B.powersetCard t, Heads.ind (∃ h, (G l).head = some h ∧ h ∈ T) := by
        unfold nHT
        exact Finset.sum_comm
    _ ≤ ∑ _l : Fin N, (t * (B.powersetCard t).card / B.card : ℝ) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rcases hhd : (G l).head with _ | h
        · simp only [reduceCtorEq, false_and, exists_false]
          rw [Finset.sum_eq_zero fun T _ => Heads.ind_neg (fun h => h)]
          exact hB0
        · have e : ∀ T : Finset (Fin k), (∃ h', some h = some h' ∧ h' ∈ T) ↔ h ∈ T := by
            intro T
            constructor
            · intro hx
              obtain ⟨h', hh', hT⟩ := hx
              rwa [Option.some.inj hh']
            · intro hT
              exact ⟨h, rfl, hT⟩
          simp only [e]
          have hsum : ∑ T ∈ B.powersetCard t, Heads.ind (h ∈ T) =
              (((B.powersetCard t).filter fun T => h ∈ T).card : ℝ) := by
            rw [Finset.card_filter]
            push_cast
            refine Finset.sum_congr rfl fun T _ => ?_
            unfold Heads.ind
            split_ifs <;> simp_all
          rw [hsum]
          by_cases hhB : h ∈ B
          · have hBpos : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨h, hhB⟩
            rw [le_div_iff₀ hBpos, card_mem_powersetCard B hhB ht]
          · have : ((B.powersetCard t).filter fun T => h ∈ T) = ∅ :=
              Finset.filter_false_of_mem fun T hT hhT =>
                hhB ((Finset.mem_powersetCard.mp hT).1 hhT)
            rw [this, Finset.card_empty, Nat.cast_zero]
            exact hB0
    _ = N * (t * (B.powersetCard t).card / B.card) := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The displayed bound of the proof of Theorem 7.27.** -/
theorem avg_bound {q p N g₀ : ℕ} {Cq cq : ℝ} (hJ : JuntaConst q g₀ Cq cq) (hCq : 0 ≤ Cq)
    (hp : p.Prime) (hpq : ¬ p ∣ q) (hq : 2 ≤ q) {α β c₀ c₁ ε₀ C : ℝ} (hα : 1 / 2 < α)
    (hβ : 1 / 2 < β) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) (hε₀ : 0 < ε₀) (G : Fin N → PGate k)
    (B : Finset (Fin k)) (hP : InP α β c₀ c₁ ε₀ B G) (c : Fin N → ZMod p) (r : ZMod q)
    (hvan : VanishesOn q r (combo c fun l x y => (G l).g.fires x y)) (t : ℕ) (ht1 : 1 ≤ t)
    (htB : t ≤ B.card) (hg₀ : g₀ ≤ t) (hlev : lamQ q ^ t ≤ 1 / (2 * q))
    (hfix : ∀ T ⊆ B, T.card = t → ∀ x₀ y₀ l h, (G l).head = some h → h ∈ T →
      (G l).FixedRegime C T h x₀ y₀ → FixedConcl q C G T l h x₀ y₀)
    (βg : ℝ) (hβ0 : 0 ≤ βg)
    (hβg : ∀ T ⊆ B, T.card = t → ∀ l h, (G l).head = some h → h ∈ T →
      prXY (fun x y => ¬ (G l).FixedRegime C T h x y) ≤ βg)
    (CA : ℝ) (hCA0 : 0 ≤ CA)
    (hCA : ∀ l, (G l).wo ≠ 0 →
      prXY (fun x y => |thrCut (G l).g x y| ≤ winP (q / 2) c₁ ε₀ α (G l)) ≤ CA * (k : ℝ) ^ (-α))
    (ε : ℝ) (a m' : ℕ) (hε : 0 < ε) (hε1 : ε < 1) (hm1 : 1 ≤ m')
    (hm : 2 * q * p * (1 + 3 * (t : ℝ) ^ (2 * (q / 2)) * N) ^ a *
      Real.exp (-(m' : ℝ) / 16 ^ (q / 2)) ≤ ε)
    (hXε : 2 * q * (N * (2 * (k : ℝ) ^ (-(C ^ 2 / 2)))) ≤ ε) :
    prXY (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0) ≤
      Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / t + 1 / Real.sqrt t) +
        2 * N * βg / B.card + 2 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) / (ε * (a + 1)) := by
  set Fp := prXY (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0) with hFp
  set PA := prXY (fun x y => a < (AbarP (q / 2) c₁ ε₀ α c G x y).card) with hPA
  set Bnd : ℝ := Cq * (ε + (((2 * (q / 2) * m' : ℕ) : ℝ) + Real.log p) / t + 1 / Real.sqrt t)
    with hBnd
  have htr : (0 : ℝ) < t := by exact_mod_cast ht1
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  -- the bound for each `T`
  have hT : ∀ T ∈ B.powersetCard t, Fp ≤ Bnd + 2 * βg * nHT G T / t + 2 * q ^ 2 / ε * PA := by
    intro T hTm
    obtain ⟨hTB, hTc⟩ := Finset.mem_powersetCard.mp hTm
    have hsum := Heads.sum_muG T
      (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0)
    have hsumA := Heads.sum_muG T (fun x y => a < (AbarP (q / 2) c₁ ε₀ α c G x y).card)
    have hpt : ∀ z₀ : BVec k × BVec k,
        muG T z₀.1 z₀.2 (fun x y => combo c (fun l x y => (G l).g.fires x y) x y ≠ 0) ≤
          Bnd + 2 * (Eset C G T z₀.1 z₀.2).card / t +
            2 * q ^ 2 / ε * muG T z₀.1 z₀.2 (fun x y => a < (AbarP (q / 2) c₁ ε₀ α c G x y).card) := by
      intro z₀
      have := pointwise hJ hCq hp hpq hq hα hβ hc₀ hc₀₁ hε₀ G B hP c r hvan T hTB (by omega)
        (by omega) (by rwa [hTc]) z₀.1 z₀.2 (fun l h hh hhT hfr => hfix T hTB hTc z₀.1 z₀.2 l h hh
          hhT hfr) ε a m' hε hε1 hm1 (by rwa [hTc]) hXε
      rw [hTc] at this
      exact this
    have hE := sum_out_Eset C G T (hβg T hTB hTc)
    have h1 : 4 ^ k * Fp ≤ ∑ z₀ : BVec k × BVec k, (Bnd + 2 * (Eset C G T z₀.1 z₀.2).card / t +
        2 * q ^ 2 / ε * muG T z₀.1 z₀.2 (fun x y => a < (AbarP (q / 2) c₁ ε₀ α c G x y).card)) := by
      rw [← hsum]
      exact Finset.sum_le_sum fun z₀ _ => hpt z₀
    have h2 : ∑ z₀ : BVec k × BVec k, (Bnd + 2 * (Eset C G T z₀.1 z₀.2).card / t +
        2 * q ^ 2 / ε * muG T z₀.1 z₀.2 (fun x y => a < (AbarP (q / 2) c₁ ε₀ α c G x y).card)) =
        4 ^ k * Bnd + 2 / t * ∑ z₀ : BVec k × BVec k, ((Eset C G T z₀.1 z₀.2).card : ℝ) +
          2 * q ^ 2 / ε * (4 ^ k * PA) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
        hsumA, card_univ, Fintype.card_prod, ActLemma.card_bvec, Finset.mul_sum]
      push_cast
      rw [FlatBasic.four_pow_eq, nsmul_eq_mul]
      push_cast
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun z₀ _ => ?_
        ring
    have h3 : 4 ^ k * Fp ≤ 4 ^ k * (Bnd + 2 * βg * nHT G T / t + 2 * q ^ 2 / ε * PA) := by
      have : 2 / t * ∑ z₀ : BVec k × BVec k, ((Eset C G T z₀.1 z₀.2).card : ℝ) ≤
          2 / t * (4 ^ k * (βg * nHT G T)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      calc 4 ^ k * Fp ≤ _ := h1
        _ = _ := h2
        _ ≤ 4 ^ k * Bnd + 2 / t * (4 ^ k * (βg * nHT G T)) + 2 * q ^ 2 / ε * (4 ^ k * PA) := by
            linarith
        _ = 4 ^ k * (Bnd + 2 * βg * nHT G T / t + 2 * q ^ 2 / ε * PA) := by
            field_simp
    exact le_of_mul_le_mul_left h3 h4k
  -- averaging over `T`
  have hne : (B.powersetCard t).Nonempty := Finset.powersetCard_nonempty.mpr htB
  have hcard : (0 : ℝ) < (B.powersetCard t).card := by exact_mod_cast hne.card_pos
  have hBpos : (0 : ℝ) < B.card := by
    have : 0 < B.card := by omega
    exact_mod_cast this
  have havg : (B.powersetCard t).card * Fp ≤ (B.powersetCard t).card * (Bnd + 2 * q ^ 2 / ε * PA) +
      2 * βg / t * ∑ T ∈ B.powersetCard t, nHT G T := by
    have := Finset.sum_le_sum hT
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at this
    have e : ∑ T ∈ B.powersetCard t, 2 * βg * nHT G T / t =
        2 * βg / t * ∑ T ∈ B.powersetCard t, nHT G T := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      ring
    rw [e] at this
    linarith
  have hnHT := sum_nHT G B ht1
  have hmid : 2 * βg / t * ∑ T ∈ B.powersetCard t, nHT G T ≤
      (B.powersetCard t).card * (2 * N * βg / B.card) := by
    calc 2 * βg / t * ∑ T ∈ B.powersetCard t, nHT G T
        ≤ 2 * βg / t * (N * (t * (B.powersetCard t).card / B.card)) :=
          mul_le_mul_of_nonneg_left hnHT (by positivity)
      _ = (B.powersetCard t).card * (2 * N * βg / B.card) := by
          field_simp
  have hFp : Fp ≤ Bnd + 2 * q ^ 2 / ε * PA + 2 * N * βg / B.card := by
    have : (B.powersetCard t).card * Fp ≤
        (B.powersetCard t).card * (Bnd + 2 * q ^ 2 / ε * PA + 2 * N * βg / B.card) := by
      nlinarith
    exact le_of_mul_le_mul_left this hcard
  -- Markov for the active gates
  have hPA : PA * (a + 1) ≤ N * (CA * (k : ℝ) ^ (-α)) := by
    have hm := markov_card (AbarP (q / 2) c₁ ε₀ α c G) a
    refine le_trans hm ?_
    calc ∑ l, prXY (fun x y => l ∈ AbarP (q / 2) c₁ ε₀ α c G x y)
        ≤ ∑ _l : Fin N, CA * (k : ℝ) ^ (-α) := by
          refine Finset.sum_le_sum fun l _ => ?_
          by_cases hwo : (G l).wo = 0
          · have : prXY (fun x y => l ∈ AbarP (q / 2) c₁ ε₀ α c G x y) =
                prXY (fun _ _ : BVec k => False) := FlatBasic.prXY_congr fun x y => by
              simp [AbarP, hwo]
            have h0 : prXY (fun _ _ : BVec k => False) = 0 := by
              unfold prXY
              simp
            rw [this, h0]
            positivity
          · refine le_trans (FlatBasic.prXY_mono fun x y hl => ?_) (hCA l hwo)
            simp only [AbarP, mem_filter, mem_univ, true_and] at hl
            exact hl.2.2
      _ = N * (CA * (k : ℝ) ^ (-α)) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hPA' : 2 * q ^ 2 / ε * PA ≤ 2 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) / (ε * (a + 1)) := by
    have ha1 : (0 : ℝ) < a + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hε (by positivity)]
    have : 2 * (q : ℝ) ^ 2 * PA * (a + 1) ≤ 2 * q ^ 2 * (N * (CA * (k : ℝ) ^ (-α))) := by
      have := mul_le_mul_of_nonneg_left hPA (show (0 : ℝ) ≤ 2 * q ^ 2 by positivity)
      linarith
    nlinarith
  linarith

end HTAvg

end EpRigidity
