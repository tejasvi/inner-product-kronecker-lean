import EpRigidity.Proofs.V4.HeadsMain1

/-!
# Theorem 7.22: the expected size of the excluded set

An excluded or gated gate contributes `|H_x ∩ T| ≤ K` coordinates to `E`, and only if it is
atypical (probability at most `2e^{−t/(19kτ²)}`), or two of its at most `2K` head coordinates lie in
`T` (probability at most `(2K)²ρ²/2`), or `H_x ∩ T = {h}`, `T` is typical and the gate is gated
(then it contributes `1`; the head lies in `T` with probability at most `Kρ`, and Lemma 7.24
bounds the probability of being gated over the outside). With `ρ = t/k`:
`𝔼|E| ≤ ∑_l (2Ke^{−t/(19kτ²)} + 2K³ρ² + Kρβ_l)`, where `β_l = 82C√(t ln k/k)` in general and
`β_l = 2k^{−2C²}` for globally fixed-regime gates.
-/

open Finset Real

namespace EpRigidity

namespace Heads

open TP Classical

variable {k : ℕ}

/-- The indicator `[P]`. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by unfold ind; rw [if_pos h]

theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by unfold ind; rw [if_neg h]

theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_pos hP, ind_pos (h hP)]
  · rw [ind_neg hP]; exact ind_nonneg Q

theorem sum_ind {α : Type*} [Fintype α] (P : α → Prop) :
    ∑ a, ind (P a) = ((univ.filter P).card : ℝ) := by
  unfold ind
  rw [Finset.sum_boole]

theorem prT_eq (ρ : ℝ) (P : Finset (Fin k) → Prop) : prT ρ P = ET ρ (fun T => ind (P T)) := rfl

/-- `𝔼_{T,out} f`. -/
noncomputable def ETO (ρ : ℝ) (f : Finset (Fin k) → BVec k → BVec k → ℝ) : ℝ :=
  ET ρ fun T => (∑ z : BVec k × BVec k, f T z.1 z.2) / 4 ^ k

theorem ETO_mono {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {f g : Finset (Fin k) → BVec k → BVec k → ℝ}
    (hfg : ∀ T x y, f T x y ≤ g T x y) : ETO ρ f ≤ ETO ρ g := by
  unfold ETO
  refine ET_mono h0 h1 fun T => ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun z _ => hfg T z.1 z.2

theorem ETO_add (ρ : ℝ) (f g : Finset (Fin k) → BVec k → BVec k → ℝ) :
    ETO ρ (fun T x y => f T x y + g T x y) = ETO ρ f + ETO ρ g := by
  unfold ETO
  rw [← ET_add]
  congr 1
  funext T
  rw [Finset.sum_add_distrib, add_div]

theorem ETO_const_mul (ρ a : ℝ) (f : Finset (Fin k) → BVec k → BVec k → ℝ) :
    ETO ρ (fun T x y => a * f T x y) = a * ETO ρ f := by
  unfold ETO
  rw [← ET_const_mul]
  congr 1
  funext T
  rw [← Finset.mul_sum, mul_div_assoc]

theorem ETO_sum {ι : Type*} (s : Finset ι) (ρ : ℝ) (f : ι → Finset (Fin k) → BVec k → BVec k → ℝ) :
    ETO ρ (fun T x y => ∑ i ∈ s, f i T x y) = ∑ i ∈ s, ETO ρ (f i) := by
  unfold ETO
  rw [← ET_sum]
  congr 1
  funext T
  rw [Finset.sum_comm, Finset.sum_div]

theorem ETO_of_T (ρ : ℝ) (f : Finset (Fin k) → ℝ) : ETO ρ (fun T _ _ => f T) = ET ρ f := by
  unfold ETO
  congr 1
  funext T
  rw [Finset.sum_const, card_univ, Fintype.card_prod, ActLemma.card_bvec, nsmul_eq_mul]
  push_cast
  rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
  field_simp

theorem ETO_ind_out (ρ : ℝ) (P : Finset (Fin k) → BVec k → BVec k → Prop) :
    ETO ρ (fun T x y => ind (P T x y)) = ET ρ (fun T => prXY (P T)) := by
  unfold ETO prXY
  congr 1
  funext T
  rw [sum_ind (fun z : BVec k × BVec k => P T z.1 z.2)]

/-- Markov's inequality for `𝔼_{T,out}`. -/
theorem ETO_markov {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : Finset (Fin k) → BVec k → BVec k → ℝ)
    (hf : ∀ T x y, 0 ≤ f T x y) {s : ℝ} (hs : 0 < s) :
    ETO ρ (fun T x y => ind (s < f T x y)) ≤ ETO ρ f / s := by
  rw [le_div_iff₀ hs, mul_comm, ← ETO_const_mul]
  refine ETO_mono h0 h1 fun T x y => ?_
  by_cases h : s < f T x y
  · rw [ind_pos h, mul_one]; exact h.le
  · rw [ind_neg h, mul_zero]; exact hf T x y

theorem prXY_eq_zero_of {P : BVec k → BVec k → Prop} (h : ∀ x y, ¬ P x y) : prXY P = 0 := by
  unfold prXY
  rw [div_eq_zero_iff]
  left
  norm_cast
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _
  exact h z.1 z.2

theorem prXY_mono' {P Q : BVec k → BVec k → Prop} (h : ∀ x y, P x y → Q x y) :
    prXY P ≤ prXY Q := by
  unfold prXY
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact h z.1 z.2 hz

/-! ## The contribution of one gate -/

theorem card_Eset_le {N : ℕ} (t C : ℝ) (G : Fin N → HeadGate k) (T : Finset (Fin k))
    (x₀ y₀ : BVec k) :
    ((Eset t C G T x₀ y₀).card : ℝ) ≤
      ∑ l, ind (BadG t C (G l) T x₀ y₀) * ((G l).Hx ∩ T).card := by
  have h := card_biUnion_le (s := univ.filter fun l => BadG t C (G l) T x₀ y₀)
    (t := fun l => (G l).Hx ∩ T)
  have h' : ((Eset t C G T x₀ y₀).card : ℝ) ≤
      ∑ l ∈ univ.filter (fun l => BadG t C (G l) T x₀ y₀), (((G l).Hx ∩ T).card : ℝ) := by
    exact_mod_cast h
  refine h'.trans (le_of_eq ?_)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hb : BadG t C (G l) T x₀ y₀
  · rw [if_pos hb, ind_pos hb, one_mul]
  · rw [if_neg hb, ind_neg hb, zero_mul]

/-- The pointwise bound on the contribution of a gate to `|E|`. -/
theorem contrib_le {K : ℕ} {τ t C : ℝ} {G : HeadGate k} (hG : InGKt K τ G) (T : Finset (Fin k))
    (x₀ y₀ : BVec k) :
    ind (BadG t C G T x₀ y₀) * (G.Hx ∩ T).card ≤
      K * ind ((G.Hx ∩ T).Nonempty ∧ ¬ Typical t G T) +
        K * ind (2 ≤ ((G.Hx ∪ G.Hy) ∩ T).card) +
        ind (∃ h, G.Hx ∩ T = {h} ∧ Typical t G T ∧ GatedAt C G T h x₀ y₀) := by
  have hK : ((G.Hx ∩ T).card : ℝ) ≤ K := by
    have : (G.Hx ∩ T).card ≤ K := (card_le_card inter_subset_left).trans hG.1
    exact_mod_cast this
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hn1 := ind_nonneg ((G.Hx ∩ T).Nonempty ∧ ¬ Typical t G T)
  have hn2 := ind_nonneg (2 ≤ ((G.Hx ∪ G.Hy) ∩ T).card)
  have hn3 := ind_nonneg (∃ h, G.Hx ∩ T = {h} ∧ Typical t G T ∧ GatedAt C G T h x₀ y₀)
  by_cases hb : BadG t C G T x₀ y₀
  · rw [ind_pos hb, one_mul]
    obtain ⟨hne, hfr⟩ := hb
    by_cases htyp : Typical t G T
    · by_cases h2 : 2 ≤ ((G.Hx ∪ G.Hy) ∩ T).card
      · rw [ind_pos h2]
        nlinarith
      · -- `H_x ∩ T = {h}` and `H_y ∩ T ⊆ {h}`; then the gate is gated
        have hsub : G.Hx ∩ T ⊆ (G.Hx ∪ G.Hy) ∩ T := inter_subset_inter_right subset_union_left
        have hle1 : (G.Hx ∩ T).card ≤ 1 := by
          have := card_le_card hsub
          omega
        obtain ⟨h, hh⟩ := Finset.card_eq_one.mp (le_antisymm hle1 (card_pos.mpr hne))
        have hy : G.Hy ∩ T ⊆ {h} := by
          intro j hj
          by_contra hjh
          have hj' : j ≠ h := fun e => hjh (mem_singleton.mpr e)
          have hhm : h ∈ (G.Hx ∪ G.Hy) ∩ T := hsub (hh ▸ mem_singleton_self h)
          have hjm : j ∈ (G.Hx ∪ G.Hy) ∩ T :=
            mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hj).1, (mem_inter.mp hj).2⟩
          have : 2 ≤ ((G.Hx ∪ G.Hy) ∩ T).card := by
            have hpair : ({h, j} : Finset (Fin k)) ⊆ (G.Hx ∪ G.Hy) ∩ T := by
              intro i hi
              rcases mem_insert.mp hi with rfl | hi
              · exact hhm
              · rw [mem_singleton.mp hi]; exact hjm
            have := card_le_card hpair
            rwa [card_insert_of_notMem (by simpa using hj'.symm), card_singleton] at this
          exact h2 this
        have hgated : GatedAt C G T h x₀ y₀ := by
          refine ⟨hy, fun hfix => hfr ⟨h, hh, htyp, hy, hfix⟩⟩
        have h3 : ind (∃ h, G.Hx ∩ T = {h} ∧ Typical t G T ∧ GatedAt C G T h x₀ y₀) = 1 :=
          ind_pos ⟨h, hh, htyp, hgated⟩
        have hc : ((G.Hx ∩ T).card : ℝ) = 1 := by rw [hh, card_singleton]; norm_num
        rw [hc, h3]
        nlinarith
    · rw [ind_pos ⟨hne, htyp⟩]
      nlinarith
  · rw [ind_neg hb, zero_mul]
    positivity

/-- A gate with `(w°, v°) = 0` is never gated. -/
theorem not_gated_of_tail_zero {C : ℝ} {G : HeadGate k} (htail : G.tail = 0) (T : Finset (Fin k))
    (h : Fin k) (x₀ y₀ : BVec k) : ¬ GatedAt C G T h x₀ y₀ := by
  intro hg
  apply hg.2
  left
  have hz : G.sqT univ = 0 := by rw [sqT_univ_eq, htail]; simp
  have h1 := sqT_le_univ G T
  have h2 := sqT_nonneg G T
  have : G.sqT T = 0 := by linarith
  rw [sigT, this, Real.sqrt_zero]

/-- The gated term for one restriction: `Pr_out[H_x ∩ T = {h}, T typical, gated] ≤ [H_x ∩ T ≠ ∅] β`. -/
theorem prXY_gated_le {t : ℕ} {C β : ℝ} {G : HeadGate k} (T : Finset (Fin k))
    (hβ0 : 0 ≤ β)
    (hβ : G.tail ≠ 0 → ∀ h, G.Hx ∩ T = {h} → Typical t G T →
      prXY (fun x y => GatedAt C G T h x y) ≤ β) :
    prXY (fun x₀ y₀ => ∃ h, G.Hx ∩ T = {h} ∧ Typical t G T ∧ GatedAt C G T h x₀ y₀) ≤
      ind ((G.Hx ∩ T).Nonempty) * β := by
  by_cases hne : (G.Hx ∩ T).Nonempty
  · rw [ind_pos hne, one_mul]
    by_cases htail : G.tail = 0
    · rw [prXY_eq_zero_of fun x y ⟨h, _, _, hg⟩ => not_gated_of_tail_zero htail T h x y hg]
      exact hβ0
    · by_cases hex : ∃ h, G.Hx ∩ T = {h} ∧ Typical t G T
      · obtain ⟨h, hh, htyp⟩ := hex
        refine le_trans (prXY_mono' fun x y hz => ?_) (hβ htail h hh htyp)
        obtain ⟨h', hh', _, hg⟩ := hz
        have : h' = h := singleton_injective (hh'.symm.trans hh)
        rw [← this]
        exact hg
      · rw [prXY_eq_zero_of fun x y ⟨h, hh, htyp, _⟩ => hex ⟨h, hh, htyp⟩]
        exact hβ0
  · rw [ind_neg hne, zero_mul]
    rw [prXY_eq_zero_of fun x y ⟨h, hh, _, _⟩ => hne (hh ▸ singleton_nonempty h)]

/-- The expected contribution of one gate. -/
theorem ETO_contrib_le {K t : ℕ} {τ C β : ℝ} {G : HeadGate k} (hτ : 0 < τ) (hk : (0 : ℝ) < k) (ht0 : (0 : ℝ) ≤ t) (htk : (t : ℝ) ≤ k) (hG : InGKt K τ G)
    (hβ0 : 0 ≤ β)
    (hβ : ∀ T : Finset (Fin k), G.tail ≠ 0 → ∀ h, G.Hx ∩ T = {h} → Typical t G T →
      prXY (fun x y => GatedAt C G T h x y) ≤ β) :
    ETO (t / k) (fun T x₀ y₀ => ind (BadG t C G T x₀ y₀) * (G.Hx ∩ T).card) ≤
      2 * K * Real.exp (-(t / (19 * k * τ ^ 2))) + 2 * (K : ℝ) ^ 3 * (t / k) ^ 2 +
        K * (t / k) * β := by
  have h0 : (0 : ℝ) ≤ t / k := div_nonneg ht0 hk.le
  have h1 : (t : ℝ) / k ≤ 1 := (div_le_one hk).mpr htk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine (ETO_mono h0 h1 fun T x₀ y₀ => contrib_le (t := t) (C := C) hG T x₀ y₀).trans ?_
  rw [ETO_add, ETO_add, ETO_const_mul, ETO_const_mul,
    ETO_of_T (t / k) (fun T => ind ((G.Hx ∩ T).Nonempty ∧ ¬ Typical t G T)),
    ETO_of_T (t / k) (fun T => ind (2 ≤ ((G.Hx ∪ G.Hy) ∩ T).card)),
    ETO_ind_out (t / k) (fun T x₀ y₀ => ∃ h, G.Hx ∩ T = {h} ∧ Typical t G T ∧
      GatedAt C G T h x₀ y₀)]
  -- atypical
  have hA : ET (t / k) (fun T => ind ((G.Hx ∩ T).Nonempty ∧ ¬ Typical t G T)) ≤
      2 * Real.exp (-(t / (19 * k * τ ^ 2))) := by
    by_cases hne : G.Hx.Nonempty
    · refine le_trans ?_ (prT_not_typical G hG hne hτ hk ht0 htk)
      rw [prT_eq]
      exact ET_mono h0 h1 fun T => ind_mono fun h => h.2
    · have : ET (t / k) (fun T => ind ((G.Hx ∩ T).Nonempty ∧ ¬ Typical t G T)) = 0 := by
        unfold ET
        refine Finset.sum_eq_zero fun T _ => ?_
        dsimp only
        rw [ind_neg, mul_zero]
        rintro ⟨⟨i, hi⟩, -⟩
        exact hne ⟨i, (mem_inter.mp hi).1⟩
      rw [this]
      positivity
  -- two heads
  have hB : ET (t / k) (fun T => ind (2 ≤ ((G.Hx ∪ G.Hy) ∩ T).card)) ≤ 2 * (K : ℝ) ^ 2 * (t / k) ^ 2 := by
    rw [← prT_eq]
    refine (prT_two h0 h1 (G.Hx ∪ G.Hy)).trans ?_
    have hU : ((G.Hx ∪ G.Hy).card : ℝ) ≤ 2 * K := by
      have := (card_union_le G.Hx G.Hy).trans (add_le_add hG.1 hG.2.1)
      have : ((G.Hx ∪ G.Hy).card : ℝ) ≤ (K + K : ℕ) := by exact_mod_cast this
      push_cast at this
      linarith
    have hU0 : (0 : ℝ) ≤ (G.Hx ∪ G.Hy).card := Nat.cast_nonneg _
    have : ((G.Hx ∪ G.Hy).card : ℝ) ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ hU0 hU 2
    nlinarith [sq_nonneg (t / k : ℝ)]
  -- gated
  have hC' : ET (t / k) (fun T => prXY (fun x₀ y₀ => ∃ h, G.Hx ∩ T = {h} ∧ Typical t G T ∧
      GatedAt C G T h x₀ y₀)) ≤ K * (t / k) * β := by
    calc ET (t / k) (fun T => prXY (fun x₀ y₀ => ∃ h, G.Hx ∩ T = {h} ∧ Typical t G T ∧
          GatedAt C G T h x₀ y₀))
        ≤ ET (t / k) (fun T => β * ind ((G.Hx ∩ T).Nonempty)) :=
          ET_mono h0 h1 fun T => by
            rw [mul_comm]
            exact prXY_gated_le T hβ0 (hβ T)
      _ = β * prT (t / k) (fun T => (G.Hx ∩ T).Nonempty) := by rw [ET_const_mul, prT_eq]
      _ ≤ β * (G.Hx.card * (t / k)) :=
          mul_le_mul_of_nonneg_left (prT_inter_nonempty h0 h1 G.Hx) hβ0
      _ ≤ β * (K * (t / k)) := by
          have : (G.Hx.card : ℝ) ≤ K := by exact_mod_cast hG.1
          gcongr
      _ = K * (t / k) * β := by ring
  nlinarith

end Heads

end EpRigidity
