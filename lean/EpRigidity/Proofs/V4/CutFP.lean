import EpRigidity.Proofs.V4.CutPW
import EpRigidity.Proofs.V4.CutSelfBound

/-!
# Lemma 7.47: the on-part of a row is spread out

Let `X = ∑_{l∈A^C} X_l(z_l)` for independent fresh values.
1. Fourier inversion: `[X = v] ≤ [X = v on C] = 2^{−n}∑_{Z⊆C}(−1)^{⟨Z, X + v⟩}`, and by independence
   `𝔼(−1)^{⟨Z,X⟩} = ∏_l φ_l(Z)`, so `Pr[X = v] ≤ 2^{−n}∑_Z ∏_l |φ_l(Z)|`.
2. By Lemma 7.46, `∏_l |φ_l(Z)| ≤ exp(−2∑_l pairMass_l(odd)) = exp(−2∑_g W_g[|Z ∩ g| odd])`
   (pooling the pair intervals by their value `g`), which is `∏_g (1 − t_g[|Z ∩ g| odd])
   = 𝔼_K ∏_{g∈K}[|Z ∩ g| even]`; averaging over `Z` gives `𝔼_K 2^{−rank K}` (orthogonality count).
3. `𝔼 2^{−rank K} ≤ e^{−μ/2} ≤ 2e^{−μ/8}` by the moment bound for the rank.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace Cut

open TP Classical

variable {k : ℕ}

/-! ## Fourier inversion -/

theorem fourier_point (C : Finset (Fin k)) (w v : Fin k → ZMod 2) :
    (if w = v then (1 : ℝ) else 0) ≤
      (1 / 2 ^ C.card : ℝ) * ∑ Z ∈ C.powerset, eps (∑ i ∈ Z, (w i + v i)) := by
  rw [sum_powerset_eps C (fun i => w i + v i)]
  have h2 : (0 : ℝ) < 2 ^ C.card := by positivity
  split_ifs with h1 h2'
  · rw [one_div, inv_mul_cancel₀ h2.ne']
  · exfalso; apply h2'; intro i _; rw [h1]
    have : ∀ a : ZMod 2, a + a = 0 := by decide
    exact this (v i)
  · positivity
  · simp

theorem eps_split (Z : Finset (Fin k)) {ι : Type*} (s : Finset ι) (g : ι → Fin k → ZMod 2)
    (v : Fin k → ZMod 2) :
    eps (∑ i ∈ Z, ((∑ l ∈ s, g l) i + v i)) =
      eps (∑ i ∈ Z, v i) * ∏ l ∈ s, eps (∑ i ∈ Z, g l i) := by
  rw [Finset.sum_add_distrib, eps_add, mul_comm]
  congr 1
  simp_rw [Finset.sum_apply]
  rw [Finset.sum_comm, eps_sum]

theorem eps_indVec (Z b : Finset (Fin k)) :
    eps (∑ i ∈ Z, indVec b i) = if Even (Z ∩ b).card then 1 else -1 := by
  rw [sum_indVec]
  unfold eps
  by_cases h : Even (Z ∩ b).card
  · simp [h, ZMod.natCast_eq_zero_iff_even.2 h]
  · have : ((Z ∩ b).card : ZMod 2) ≠ 0 := fun h' => h (ZMod.natCast_eq_zero_iff_even.1 h')
    simp [h, this]

theorem phi_eq_sum (f : ℝ → Finset (Fin k)) (hf : ∀ b, MeasurableSet {U | f U = b})
    (Z : Finset (Fin k)) :
    unif01.real {U | Even (Z ∩ f U).card} - unif01.real {U | Odd (Z ∩ f U).card} =
      ∑ b, unif01.real {U | f U = b} * eps (∑ i ∈ Z, indVec b i) := by
  rw [real_eq_sum unif01 f hf (fun a => Even (Z ∩ a).card),
    real_eq_sum unif01 f hf (fun a => Odd (Z ∩ a).card), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eps_indVec]
  rcases Nat.even_or_odd (Z ∩ b).card with h | h
  · have h' : ¬ Odd (Z ∩ b).card := Nat.not_odd_iff_even.2 h
    simp [h, h']
  · have h' : ¬ Even (Z ∩ b).card := Nat.not_even_iff_odd.2 h
    simp [h, h']

/-- **Fourier bound.** `Pr[∑_{l∈S} X_l = v] ≤ 2^{−n}∑_{Z⊆C}∏_{l∈S}|φ_l(Z)|`. -/
theorem fourier_bound {N : ℕ} (f : Fin N → ℝ → Finset (Fin k))
    (hf : ∀ l b, MeasurableSet {U | f l U = b}) (S : Finset (Fin N)) (C : Finset (Fin k))
    (v : Fin k → ZMod 2) :
    (weightLaw (Fin N)).real {z | ∑ l ∈ S, indVec (f l (z l)) = v} ≤
      (∑ Z ∈ C.powerset, ∏ l ∈ S,
        |unif01.real {U | Even (Z ∩ f l U).card} - unif01.real {U | Odd (Z ∩ f l U).card}|) /
        2 ^ C.card := by
  have hP := pi_real_eq_sum f hf (fun a => ∑ l ∈ S, indVec (a l) = v)
  rw [hP]
  set p : Fin N → Finset (Fin k) → ℝ := fun l b => unif01.real {U | f l U = b} with hp
  have hp0 : ∀ l b, 0 ≤ p l b := fun l b => measureReal_nonneg
  have hp1 : ∀ l, ∑ b, p l b = 1 := fun l => sum_fiber unif01 (f l) (hf l)
  -- the character attached to `Z` and `l`
  set c : Finset (Fin k) → Fin N → Finset (Fin k) → ℝ := fun Z l b =>
    if l ∈ S then eps (∑ i ∈ Z, indVec b i) else 1 with hc
  have step1 : ∀ a : Fin N → Finset (Fin k),
      (if ∑ l ∈ S, indVec (a l) = v then ∏ l, p l (a l) else 0) ≤
        (1 / 2 ^ C.card : ℝ) * ∑ Z ∈ C.powerset,
          eps (∑ i ∈ Z, v i) * ∏ l, (p l (a l) * c Z l (a l)) := by
    intro a
    have hprod0 : 0 ≤ ∏ l, p l (a l) := Finset.prod_nonneg fun l _ => hp0 l (a l)
    have h1 := fourier_point C (∑ l ∈ S, indVec (a l)) v
    have e : ∀ Z, eps (∑ i ∈ Z, v i) * ∏ l, (p l (a l) * c Z l (a l)) =
        (∏ l, p l (a l)) * eps (∑ i ∈ Z, ((∑ l ∈ S, indVec (a l)) i + v i)) := by
      intro Z
      rw [eps_split, Finset.prod_mul_distrib, hc]
      simp only
      rw [Fintype.prod_ite_mem S (fun l => eps (∑ i ∈ Z, indVec (a l) i))]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, mul_left_comm]
    calc (if ∑ l ∈ S, indVec (a l) = v then ∏ l, p l (a l) else 0)
        = (∏ l, p l (a l)) * (if ∑ l ∈ S, indVec (a l) = v then (1 : ℝ) else 0) := by
          split_ifs <;> simp
      _ ≤ (∏ l, p l (a l)) * ((1 / 2 ^ C.card : ℝ) *
            ∑ Z ∈ C.powerset, eps (∑ i ∈ Z, ((∑ l ∈ S, indVec (a l)) i + v i))) :=
          mul_le_mul_of_nonneg_left h1 hprod0
  refine (Finset.sum_le_sum fun a _ => step1 a).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  -- the independence step
  have step2 : ∀ Z : Finset (Fin k), ∑ a : Fin N → Finset (Fin k), ∏ l, (p l (a l) * c Z l (a l))
      = ∏ l ∈ S, (unif01.real {U | Even (Z ∩ f l U).card} -
          unif01.real {U | Odd (Z ∩ f l U).card}) := by
    intro Z
    rw [← Fintype.prod_sum (fun l b => p l b * c Z l b)]
    rw [← Fintype.prod_ite_mem S]
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases hl : l ∈ S
    · rw [if_pos hl, phi_eq_sum (f l) (hf l) Z]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : c Z l b = eps (∑ i ∈ Z, indVec b i) := by rw [hc]; exact if_pos hl
      rw [this]
    · rw [if_neg hl]
      have e : ∀ b, p l b * c Z l b = p l b := by
        intro b
        have : c Z l b = 1 := by rw [hc]; exact if_neg hl
        rw [this, mul_one]
      simp_rw [e]
      exact hp1 l
  simp_rw [step2]
  rw [one_div, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun Z _ => ?_
  calc eps (∑ i ∈ Z, v i) * ∏ l ∈ S, (unif01.real {U | Even (Z ∩ f l U).card} -
        unif01.real {U | Odd (Z ∩ f l U).card})
      ≤ |eps (∑ i ∈ Z, v i) * ∏ l ∈ S, (unif01.real {U | Even (Z ∩ f l U).card} -
          unif01.real {U | Odd (Z ∩ f l U).card})| := le_abs_self _
    _ = ∏ l ∈ S, |unif01.real {U | Even (Z ∩ f l U).card} -
          unif01.real {U | Odd (Z ∩ f l U).card}| := by
        rw [abs_mul, Finset.abs_prod]
        have : |eps (∑ i ∈ Z, v i)| = 1 := by unfold eps; split_ifs <;> simp
        rw [this, one_mul]

/-! ## Pooling the pair intervals -/

theorem meas_pair {β : Type*} [Fintype β] (f : ℝ → β) (hf : ∀ b, MeasurableSet {U | f U = b})
    (P : β → β → Prop) : MeasurableSet {p : ℝ × ℝ | P (f p.1) (f p.2)} := by
  have : {p : ℝ × ℝ | P (f p.1) (f p.2)} = ⋃ ab ∈ (univ.filter fun ab : β × β => P ab.1 ab.2),
      {U | f U = ab.1} ×ˢ {U | f U = ab.2} := by
    ext p; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun ab _ => (hf ab.1).prod (hf ab.2)

/-- `pairMass(Q) = ∑_{g⊆C} [Q g] pairMass(· = g)`. -/
theorem pairMass_pool (α : ℝ) (u : Fin k → ℝ) (C : Finset (Fin k)) (γ : ℝ)
    (Q : Finset (Fin k) → Prop) [DecidablePred Q] :
    pairMass α u C γ Q =
      ∑ g ∈ C.powerset, if Q g then pairMass α u C γ (fun g' => g' = g) else 0 := by
  unfold pairMass
  have hset : {p : ℝ × ℝ | Xsuf u C γ (rpW α k p.2) ⊂ Xsuf u C γ (rpW α k p.1) ∧
      Q (Xsuf u C γ (rpW α k p.1) \ Xsuf u C γ (rpW α k p.2))} =
      ⋃ g ∈ C.powerset.filter Q, {p : ℝ × ℝ | Xsuf u C γ (rpW α k p.2) ⊂ Xsuf u C γ (rpW α k p.1) ∧
        Xsuf u C γ (rpW α k p.1) \ Xsuf u C γ (rpW α k p.2) = g} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, ⟨(Finset.sdiff_subset).trans (xsuf_subset u C γ _), h2⟩, h1, rfl⟩
    · rintro ⟨g, ⟨_, hQ⟩, h1, rfl⟩
      exact ⟨h1, hQ⟩
  rw [hset, measureReal_biUnion_finset, Finset.sum_filter]
  · intro g _ g' _ hgg'
    refine Set.disjoint_left.2 fun p h1 h2 => hgg' ?_
    exact h1.2.symm.trans h2.2
  · intro g _
    exact meas_pair (sufMap α u C γ) (sufMap_meas α u C γ) (fun a b => b ⊂ a ∧ a \ b = g)

theorem pairMass_nonneg (α : ℝ) (u : Fin k → ℝ) (C : Finset (Fin k)) (γ : ℝ)
    (Q : Finset (Fin k) → Prop) : 0 ≤ pairMass α u C γ Q :=
  measureReal_nonneg

theorem Wg_nonneg (α : ℝ) {N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (g : Finset (Fin k)) : 0 ≤ Wg α u θ x g :=
  Finset.sum_nonneg fun _ _ => pairMass_nonneg _ _ _ _ _

theorem tg_isProb (α : ℝ) {N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k) :
    IsProb (tg α u θ x) := by
  intro g
  unfold tg
  have h0 := Wg_nonneg α u θ x g
  have h1 : Real.exp (-2 * Wg α u θ x g) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 0 < Real.exp (-2 * Wg α u θ x g) := Real.exp_pos _
  constructor <;> linarith

/-- The product over the on gates of `exp(−2 pairMass(odd))` as an expectation over `K`. -/
theorem prod_exp_eq (α : ℝ) {N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (Z : Finset (Fin k)) :
    ∏ l ∈ θ.AC, Real.exp (-2 * pairMass α (u l) (colSet x) (θ.γ l) fun g => Odd (Z ∩ g).card) =
      ∑ K ∈ (colSet x).powerset.powerset, lawK (tg α u θ x) (colSet x).powerset K *
        (if ∀ g ∈ K, Even (Z ∩ g).card then 1 else 0) := by
  set G := (colSet x).powerset
  set t := tg α u θ x
  set o : Finset (Fin k) → ℝ := fun g => if Odd (Z ∩ g).card then 1 else 0 with ho
  -- pooling
  have hpool : ∑ l ∈ θ.AC, pairMass α (u l) (colSet x) (θ.γ l) (fun g => Odd (Z ∩ g).card) =
      ∑ g ∈ G, Wg α u θ x g * o g := by
    simp_rw [pairMass_pool α _ (colSet x) _ (fun g => Odd (Z ∩ g).card)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold Wg
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _l _ => ?_
    simp only [ho]
    split_ifs <;> simp
  rw [← Real.exp_sum, ← Finset.mul_sum, hpool, Finset.mul_sum, Real.exp_sum]
  have h1 : ∀ g ∈ G, Real.exp (-2 * (Wg α u θ x g * o g)) = t g * (1 - o g) + (1 - t g) := by
    intro g _
    simp only [ho, t, tg]
    split_ifs <;> simp
  rw [Finset.prod_congr rfl h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [Finset.prod_mul_distrib]
  unfold lawK
  have h2 : ∏ g ∈ K, (1 - o g) = if ∀ g ∈ K, Even (Z ∩ g).card then 1 else 0 := by
    split_ifs with h
    · refine Finset.prod_eq_one fun g hg => ?_
      have : ¬ Odd (Z ∩ g).card := Nat.not_odd_iff_even.2 (h g hg)
      simp [ho, this]
    · push Not at h
      obtain ⟨g, hg, hng⟩ := h
      refine Finset.prod_eq_zero hg ?_
      have : Odd (Z ∩ g).card := Nat.not_even_iff_odd.1 hng
      simp [ho, this]
  rw [h2]
  ring

/-- **Lemma 7.47.** -/
theorem tp_lem_fp_holds : tp_lem_fp := by
  intro α C₁ k N u θ x v hα _
  set C := colSet x with hC
  set G := C.powerset with hG
  set t := tg α u θ x with ht
  have htp : IsProb t := tg_isProb α u θ x
  refine ⟨?_, ?_, ?_⟩
  · -- Fourier
    exact fourier_bound (fun l U => Xsuf (u l) C (θ.γ l) (rpW α k U))
      (fun l b => xsuf_fiber_meas (u l) C (θ.γ l) (measurable_rpW α k) b) θ.AC C v
  · -- Lemma 7.46 and the orthogonality count
    have hZ : ∀ Z ∈ C.powerset, ∏ l ∈ θ.AC, |phiOn α (u l) C (θ.γ l) Z| ≤
        ∑ K ∈ G.powerset, lawK t G K * (if ∀ g ∈ K, Even (Z ∩ g).card then 1 else 0) := by
      intro Z hZ
      rw [← prod_exp_eq]
      refine Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l _ => ?_
      exact tp_lem_pw_holds α k (u l) C Z (θ.γ l) hα (Finset.mem_powerset.1 hZ)
    have h2pos : (0 : ℝ) < 2 ^ C.card := by positivity
    rw [div_le_iff₀ h2pos]
    calc ∑ Z ∈ C.powerset, ∏ l ∈ θ.AC, |phiOn α (u l) C (θ.γ l) Z|
        ≤ ∑ Z ∈ C.powerset, ∑ K ∈ G.powerset,
            lawK t G K * (if ∀ g ∈ K, Even (Z ∩ g).card then 1 else 0) :=
          Finset.sum_le_sum hZ
      _ = ∑ K ∈ G.powerset, lawK t G K *
            ∑ Z ∈ C.powerset, (if ∀ g ∈ K, Even (Z ∩ g).card then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ K ∈ G.powerset, lawK t G K * ((2 : ℝ) ^ C.card * (1 / 2 : ℝ) ^ rk2 K) := by
          refine Finset.sum_congr rfl fun K hK => ?_
          rw [orth_count C K (Finset.mem_powerset.1 hK)]
      _ = (∑ K ∈ G.powerset, lawK t G K * (1 / 2 : ℝ) ^ rk2 K) * 2 ^ C.card := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun K _ => ?_
          ring
  · -- the moment bound
    have h := half_rank_le htp G
    have hμ : muθ α u θ x = EK t G (fun K => (rk2 K : ℝ)) := rfl
    have hμ0 : 0 ≤ muθ α u θ x := by rw [hμ]; exact EK_rank_nonneg htp G
    change EK t G (fun K => (1 / 2 : ℝ) ^ rk2 K) ≤ _
    refine h.trans ?_
    rw [← hμ]
    have : Real.exp (-(muθ α u θ x / 2)) ≤ Real.exp (-(muθ α u θ x / 8)) :=
      Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (-(muθ α u θ x / 8))]

end Cut

end EpRigidity
