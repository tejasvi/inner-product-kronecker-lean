import EpRigidity.Proofs.V4.RDGProb2
import EpRigidity.Proofs.V4.RDGGate

/-!
# Good directions with high probability

Frequency nets of mesh `h`: `net₁ = {mh : 0 ≤ m ≤ ⌈T/h⌉, mh ≥ δ/2}` and
`net₂ = {(m₁h, m₂h) : |m_i| ≤ ⌈T/h⌉ + 1, (m₁h)² + (m₂h)² ≥ δ²/4}`. Since
`|sin² a − sin² b| ≤ |a − b|`, the spread conditions on the nets with level `2Γ` imply the spread
conditions on `[δ, T]` and on `[−T, T]² ∖ {ξ² + η² < δ²}` with level `Γ`, provided `|v_i| ≤ M`,
`h ≤ δ/5` and `khM ≤ Γ`. Outside the exceptional events of the previous file every direction is good and
every pair is good; the probability of the union of the exceptional events is bounded by the sum of the
six bounds.
-/

open Real Finset MeasureTheory ProbabilityTheory

namespace EpRigidity

namespace RDG

open RDGauss TP

variable {N k : ℕ}

/-- The one-dimensional net. -/
noncomputable def net1 (T h δ : ℝ) : Finset ℝ :=
  ((range (⌈T / h⌉₊ + 1)).image fun m : ℕ => (m : ℝ) * h).filter fun j => δ / 2 ≤ j

/-- The two-dimensional net. -/
noncomputable def net2 (T h δ : ℝ) : Finset (ℝ × ℝ) :=
  (((Finset.Icc (-(⌈T / h⌉₊ : ℤ) - 1) (⌈T / h⌉₊ : ℤ)) ×ˢ (Finset.Icc (-(⌈T / h⌉₊ : ℤ) - 1) (⌈T / h⌉₊ : ℤ))).image
    fun m : ℤ × ℤ => ((m.1 : ℝ) * h, (m.2 : ℝ) * h)).filter fun jj => δ ^ 2 / 4 ≤ jj.1 ^ 2 + jj.2 ^ 2

theorem card_net1 (T h δ : ℝ) : ((net1 T h δ).card : ℝ) ≤ ⌈T / h⌉₊ + 1 := by
  unfold net1
  have h1 := card_filter_le ((range (⌈T / h⌉₊ + 1)).image fun m : ℕ => (m : ℝ) * h) (fun j => δ / 2 ≤ j)
  have h2 := card_image_le (s := range (⌈T / h⌉₊ + 1)) (f := fun m : ℕ => (m : ℝ) * h)
  rw [card_range] at h2
  exact_mod_cast h1.trans h2

theorem card_net2 (T h δ : ℝ) : ((net2 T h δ).card : ℝ) ≤ (2 * ⌈T / h⌉₊ + 2) ^ 2 := by
  unfold net2
  refine (Nat.cast_le.mpr ((card_filter_le _ _).trans card_image_le)).trans ?_
  rw [card_product, Int.card_Icc]
  have : (⌈T / h⌉₊ : ℤ) + 1 - (-(⌈T / h⌉₊ : ℤ) - 1) = 2 * ⌈T / h⌉₊ + 2 := by ring
  rw [this]
  simp only [Nat.cast_mul]
  have e : ((2 * (⌈T / h⌉₊ : ℤ) + 2).toNat : ℝ) = 2 * ⌈T / h⌉₊ + 2 := by
    rw [show (2 * (⌈T / h⌉₊ : ℤ) + 2) = ((2 * ⌈T / h⌉₊ + 2 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast
    ring
  rw [e]
  ring_nf
  exact le_rfl

theorem cover1 {T h δ ξ : ℝ} (hh : 0 < h) (hhδ : h ≤ δ / 2) (hξ1 : δ ≤ ξ) (hξ2 : ξ ≤ T) :
    ∃ j ∈ net1 T h δ, |ξ - j| ≤ h := by
  have hξ0 : 0 ≤ ξ / h := div_nonneg (by linarith) hh.le
  set m := ⌊ξ / h⌋₊ with hm
  have hm1 : (m : ℝ) ≤ ξ / h := Nat.floor_le hξ0
  have hm2 : ξ / h < m + 1 := Nat.lt_floor_add_one _
  have hlo : ξ - h < m * h := by
    have := (div_lt_iff₀ hh).mp hm2
    linarith
  have hhi : (m : ℝ) * h ≤ ξ := (le_div_iff₀ hh).mp hm1
  refine ⟨m * h, ?_, ?_⟩
  · unfold net1
    rw [mem_filter, mem_image]
    refine ⟨⟨m, mem_range.mpr ?_, rfl⟩, by linarith⟩
    have h1 : (m : ℝ) ≤ T / h := hm1.trans (div_le_div_of_nonneg_right hξ2 hh.le)
    have h2 : (m : ℝ) ≤ ⌈T / h⌉₊ := h1.trans (Nat.le_ceil _)
    have h3 : m ≤ ⌈T / h⌉₊ := by exact_mod_cast h2
    omega
  · rw [abs_le]
    constructor <;> linarith

theorem cover2 {T h δ ξ η : ℝ} (hh : 0 < h) (hhδ : h ≤ δ / 5) (hδ : 0 < δ) (hξ : |ξ| ≤ T)
    (hη : |η| ≤ T) (hd : δ ^ 2 ≤ ξ ^ 2 + η ^ 2) :
    ∃ jj ∈ net2 T h δ, |ξ - jj.1| ≤ h ∧ |η - jj.2| ≤ h := by
  have key : ∀ z : ℝ, |z| ≤ T → (-(⌈T / h⌉₊ : ℤ) - 1 ≤ ⌊z / h⌋ ∧ ⌊z / h⌋ ≤ (⌈T / h⌉₊ : ℤ)) ∧
      |z - (⌊z / h⌋ : ℝ) * h| ≤ h := by
    intro z hz
    have hz1 : ((⌊z / h⌋ : ℤ) : ℝ) ≤ z / h := Int.floor_le _
    have hz2 : z / h < (⌊z / h⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hT : T / h ≤ (⌈T / h⌉₊ : ℝ) := Nat.le_ceil _
    have hzT : z / h ≤ T / h := div_le_div_of_nonneg_right (le_of_abs_le hz) hh.le
    have hzT' : -(T / h) ≤ z / h := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [neg_abs_le z]) hh.le
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : ((-(⌈T / h⌉₊ : ℤ) - 1 : ℤ) : ℝ) < ((⌊z / h⌋ : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this.le
    · have : ((⌊z / h⌋ : ℤ) : ℝ) ≤ ((⌈T / h⌉₊ : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have h1 : (⌊z / h⌋ : ℝ) * h ≤ z := (le_div_iff₀ hh).mp hz1
      have h2 : z - h < (⌊z / h⌋ : ℝ) * h := by
        have := (div_lt_iff₀ hh).mp hz2
        linarith
      rw [abs_le]
      constructor <;> linarith
  obtain ⟨⟨a1, a2⟩, a3⟩ := key ξ hξ
  obtain ⟨⟨b1, b2⟩, b3⟩ := key η hη
  refine ⟨((⌊ξ / h⌋ : ℝ) * h, (⌊η / h⌋ : ℝ) * h), ?_, a3, b3⟩
  unfold net2
  rw [mem_filter, mem_image]
  refine ⟨⟨(⌊ξ / h⌋, ⌊η / h⌋), mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a1, a2⟩, Finset.mem_Icc.mpr ⟨b1, b2⟩⟩, rfl⟩, ?_⟩
  simp only
  have far : ∀ z w : ℝ, δ ^ 2 / 2 ≤ z ^ 2 → |z - w| ≤ h → δ ^ 2 / 4 ≤ w ^ 2 := by
    intro z w hz hzw
    have h1 : (δ / 2 + h) ^ 2 ≤ z ^ 2 := by nlinarith
    have h2 : δ / 2 + h ≤ |z| := by
      rw [← sq_abs z] at h1
      exact (pow_le_pow_iff_left₀ (by linarith) (abs_nonneg _) (by norm_num)).mp h1
    have h3 : δ / 2 ≤ |w| := by
      have := abs_sub_abs_le_abs_sub z w
      linarith
    have h4 : (δ / 2) ^ 2 ≤ |w| ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    rw [sq_abs] at h4
    nlinarith
  rcases le_total (δ ^ 2 / 2) (ξ ^ 2) with hc | hc
  · have := far ξ _ hc a3
    nlinarith [sq_nonneg ((⌊η / h⌋ : ℝ) * h)]
  · have hc' : δ ^ 2 / 2 ≤ η ^ 2 := by linarith
    have := far η _ hc' b3
    nlinarith [sq_nonneg ((⌊ξ / h⌋ : ℝ) * h)]

theorem sin_sq_sub_le (a b : ℝ) : |Real.sin a ^ 2 - Real.sin b ^ 2| ≤ |a - b| := by
  rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub]
  have h := Real.abs_cos_sub_cos_le (2 * b) (2 * a)
  have e : 1 / 2 - Real.cos (2 * a) / 2 - (1 / 2 - Real.cos (2 * b) / 2) = (Real.cos (2 * b) - Real.cos (2 * a)) / 2 := by
    ring
  rw [e, abs_div, abs_two]
  have e2 : |2 * b - 2 * a| = 2 * |a - b| := by
    rw [show 2 * b - 2 * a = -(2 * (a - b)) by ring, abs_neg, abs_mul, abs_two]
  rw [e2] at h
  linarith

theorem spread1_of_net {v : Fin k → ℝ} {T h δ M Γ : ℝ} (hh : 0 < h) (hhδ : h ≤ δ / 2) (hM0 : 0 ≤ M)
    (hM : ∀ i, |v i| ≤ M) (hvar : k * h * M ≤ Γ)
    (hnet : ∀ j ∈ net1 T h δ, 2 * Γ ≤ ∑ i, Real.sin (j * v i / 2) ^ 2) :
    ∀ ξ, δ ≤ ξ → ξ ≤ T → Γ ≤ ∑ i, Real.sin (ξ * v i / 2) ^ 2 := by
  intro ξ hξ1 hξ2
  obtain ⟨j, hj, hjξ⟩ := cover1 hh hhδ hξ1 hξ2
  have h1 := hnet j hj
  have h2 : ∀ i, Real.sin (j * v i / 2) ^ 2 - h * M ≤ Real.sin (ξ * v i / 2) ^ 2 := by
    intro i
    have := sin_sq_sub_le (ξ * v i / 2) (j * v i / 2)
    have e : ξ * v i / 2 - j * v i / 2 = (ξ - j) * v i / 2 := by ring
    rw [e, abs_div, abs_mul, abs_two] at this
    have h3 : |ξ - j| * |v i| ≤ h * M := mul_le_mul hjξ (hM i) (abs_nonneg _) hh.le
    have := neg_abs_le (Real.sin (ξ * v i / 2) ^ 2 - Real.sin (j * v i / 2) ^ 2)
    have : 0 ≤ h * M := mul_nonneg hh.le hM0
    linarith
  have h3 := sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have : (k : ℝ) * (h * M) = k * h * M := by ring
  linarith

theorem spread2_of_net {v v' : Fin k → ℝ} {T h δ M Γ : ℝ} (hh : 0 < h) (hhδ : h ≤ δ / 5) (hδ : 0 < δ)
    (hM0 : 0 ≤ M) (hM : ∀ i, |v i| ≤ M) (hM' : ∀ i, |v' i| ≤ M) (hvar : k * h * M ≤ Γ)
    (hnet : ∀ jj ∈ net2 T h δ, 2 * Γ ≤ ∑ i, Real.sin ((jj.1 * v i + jj.2 * v' i) / 2) ^ 2) :
    ∀ ξ η, |ξ| ≤ T → |η| ≤ T → δ ^ 2 ≤ ξ ^ 2 + η ^ 2 →
      Γ ≤ ∑ i, Real.sin ((ξ * v i + η * v' i) / 2) ^ 2 := by
  intro ξ η hξ hη hd
  obtain ⟨jj, hjj, h1, h2⟩ := cover2 hh hhδ hδ hξ hη hd
  have hn := hnet jj hjj
  have h3 : ∀ i, Real.sin ((jj.1 * v i + jj.2 * v' i) / 2) ^ 2 - h * M ≤
      Real.sin ((ξ * v i + η * v' i) / 2) ^ 2 := by
    intro i
    have := sin_sq_sub_le ((ξ * v i + η * v' i) / 2) ((jj.1 * v i + jj.2 * v' i) / 2)
    have e : (ξ * v i + η * v' i) / 2 - (jj.1 * v i + jj.2 * v' i) / 2 =
        ((ξ - jj.1) * v i + (η - jj.2) * v' i) / 2 := by ring
    rw [e, abs_div, abs_two] at this
    have h4 : |(ξ - jj.1) * v i + (η - jj.2) * v' i| ≤ h * M + h * M := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul h1 (hM i) (abs_nonneg _) hh.le) (mul_le_mul h2 (hM' i) (abs_nonneg _) hh.le)
    have := neg_abs_le (Real.sin ((ξ * v i + η * v' i) / 2) ^ 2 - Real.sin ((jj.1 * v i + jj.2 * v' i) / 2) ^ 2)
    linarith
  have h5 := sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have : (k : ℝ) * (h * M) = k * h * M := by ring
  linarith

/-- The exceptional set. -/
def BadSet (M Vlo Vhi B0 Γ' : ℝ) (n1 : Finset ℝ) (n2 : Finset (ℝ × ℝ)) : Set (Fin N × Fin k → ℝ) :=
  {V | ∃ p, M ≤ |V p|} ∪ {V | ∃ l, ∑ p ∈ rowFS l, V p ^ 2 ≤ Vlo ∨ Vhi ≤ ∑ p ∈ rowFS l, V p ^ 2} ∪
  {V | ∃ l, (∀ p ∈ rowFS l, V p ∈ Set.Iio (1 : ℝ)) ∨ (∀ p ∈ rowFS l, V p ∈ Set.Ioi (-1 : ℝ))} ∪
  {V | ∃ l l', l ≠ l' ∧ B0 < |∑ i, V (l, i) * V (l', i)| ∧ ∑ i, V (l', i) ^ 2 ≤ Vhi} ∪
  {V | ∃ l, ∃ j ∈ n1, ∑ i, Real.sin (j * V (l, i) / 2) ^ 2 < Γ'} ∪
  {V | ∃ l l', l ≠ l' ∧ ∃ jj ∈ n2, ∑ i, Real.sin ((jj.1 * V (l, i) + jj.2 * V (l', i)) / 2) ^ 2 < Γ'}

/-- Every direction is good, has range at least `2`, and every pair is good. -/
def DirGood (P : Prm) (V : Fin N × Fin k → ℝ) : Prop :=
  (∀ l, GateC P (gdir V l) ∧ 2 ≤ rho univ (gdir V l)) ∧ ∀ l l', l ≠ l' → PairC P (gdir V l) (gdir V l')

theorem good_of_not_bad (P : Prm) {h : ℝ} (hh : 0 < h) (hhδ : h ≤ P.δ / 5) (hδ : 0 < P.δ) (hM0 : 0 ≤ P.M)
    (hvar : k * h * P.M ≤ P.Γ) (V : Fin N × Fin k → ℝ)
    (hV : V ∉ BadSet P.M P.Vlo P.V P.B0 (2 * P.Γ) (net1 P.T h P.δ) (net2 P.T h P.δ)) : DirGood P V := by
  have hmax : ∀ p, |V p| ≤ P.M := fun p => by
    by_contra hc
    exact hV (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, (not_le.mp hc).le⟩)))))
  have hnorm : ∀ l, P.Vlo < ∑ i, V (l, i) ^ 2 ∧ ∑ i, V (l, i) ^ 2 < P.V := fun l => by
    have h1 : ¬ (∑ p ∈ rowFS l, V p ^ 2 ≤ P.Vlo ∨ P.V ≤ ∑ p ∈ rowFS l, V p ^ 2) := fun hc =>
      hV (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, hc⟩)))))
    rw [sum_rowFS l (fun p => V p ^ 2)] at h1
    push_neg at h1
    exact h1
  have hrange : ∀ l, 2 ≤ rho univ (gdir V l) := fun l => by
    have h1 : ¬ ((∀ p ∈ rowFS l, V p ∈ Set.Iio (1 : ℝ)) ∨ (∀ p ∈ rowFS l, V p ∈ Set.Ioi (-1 : ℝ))) :=
      fun hc => hV (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, hc⟩))))
    push_neg at h1
    obtain ⟨⟨p, hp, hp1⟩, ⟨q, hq, hq1⟩⟩ := h1
    simp only [Set.mem_Iio, not_lt, Set.mem_Ioi, not_lt] at hp1 hq1
    have hp' : p = (l, p.2) := Prod.ext (mem_rowFS.mp hp) rfl
    have hq' : q = (l, q.2) := Prod.ext (mem_rowFS.mp hq) rfl
    have hne : (univ : Finset (Fin k)).Nonempty := ⟨p.2, mem_univ _⟩
    unfold rho
    rw [dif_pos hne]
    have h2 : gdir V l p.2 ≤ univ.sup' hne (gdir V l) := le_sup' (gdir V l) (mem_univ _)
    have h3 : univ.inf' hne (gdir V l) ≤ gdir V l q.2 := inf'_le (gdir V l) (mem_univ _)
    have h4 : gdir V l p.2 = V p := by rw [hp']; rfl
    have h5 : gdir V l q.2 = V q := by rw [hq']; rfl
    linarith
  have hsp1 : ∀ l, ∀ j ∈ net1 P.T h P.δ, 2 * P.Γ ≤ ∑ i, Real.sin (j * V (l, i) / 2) ^ 2 := by
    intro l j hj
    by_contra hc
    exact hV (Or.inl (Or.inr ⟨l, j, hj, not_le.mp hc⟩))
  have hsp2 : ∀ l l', l ≠ l' → ∀ jj ∈ net2 P.T h P.δ,
      2 * P.Γ ≤ ∑ i, Real.sin ((jj.1 * V (l, i) + jj.2 * V (l', i)) / 2) ^ 2 := by
    intro l l' hll jj hjj
    by_contra hc
    exact hV (Or.inr ⟨l, l', hll, jj, hjj, not_le.mp hc⟩)
  have hip : ∀ l l', l ≠ l' → |∑ i, V (l, i) * V (l', i)| ≤ P.B0 := by
    intro l l' hll
    by_contra hc
    exact hV (Or.inl (Or.inl (Or.inr ⟨l, l', hll, not_le.mp hc, (hnorm l').2.le⟩)))
  refine ⟨fun l => ⟨⟨fun i => hmax (l, i), (hnorm l).1.le, (hnorm l).2.le, ?_⟩, hrange l⟩,
    fun l l' hll => ⟨hip l l' hll, ?_⟩⟩
  · exact spread1_of_net hh (by linarith) hM0 (fun i => hmax (l, i)) hvar (hsp1 l)
  · exact spread2_of_net hh hhδ hδ hM0 (fun i => hmax (l, i)) (fun i => hmax (l', i)) hvar (hsp2 l l' hll)

theorem prob_badset (M Vlo Vhi B0 Γ' μ0 : ℝ) (n1 : Finset ℝ) (n2 : Finset (ℝ × ℝ)) (hM0 : 0 ≤ M)
    (hB0 : 0 ≤ B0) (hV : 0 < Vhi) (hμ0 : 0 ≤ μ0) (hμ1 : μ0 ≤ 1 / 2)
    (h1 : ∀ j ∈ n1, μ0 ≤ (1 - Real.exp (-(j ^ 2 / 2))) / 2)
    (h2 : ∀ jj ∈ n2, μ0 ≤ (1 - Real.exp (-(jj.1 ^ 2 / 2))) / 2 ∨ μ0 ≤ (1 - Real.exp (-(jj.2 ^ 2 / 2))) / 2) :
    (gaussLaw (Fin N × Fin k)).real (BadSet M Vlo Vhi B0 Γ' n1 n2) ≤
      N * k * (2 * Real.exp (-(M ^ 2 / 2))) +
      N * (Real.exp (1 / 4 * Vlo) * (1 / √(1 + 2 * (1 / 4))) ^ k +
        Real.exp (-(1 / 4 * Vhi)) * (1 / √(1 - 2 * (1 / 4))) ^ k) +
      N * (2 * (1 - Real.exp (-2) / √(2 * π)) ^ k) + N * N * (2 * Real.exp (-(B0 ^ 2 / (2 * Vhi)))) +
      N * (n1.card * (Real.exp Γ' * (1 - μ0 / 4) ^ k)) +
      N * N * (n2.card * (Real.exp Γ' * (1 - μ0 / 4) ^ k)) := by
  unfold BadSet
  refine (measureReal_union_le _ _).trans (add_le_add ?_ (prob_sp2 n2 Γ' μ0 hμ0 hμ1 h2))
  refine (measureReal_union_le _ _).trans (add_le_add ?_ (prob_sp1 n1 Γ' μ0 hμ1 h1))
  refine (measureReal_union_le _ _).trans (add_le_add ?_ (prob_ip hB0 hV))
  refine (measureReal_union_le _ _).trans (add_le_add ?_ prob_range)
  refine (measureReal_union_le _ _).trans (add_le_add (prob_max M hM0) ?_)
  exact prob_norm Vlo Vhi (1 / 4) (by norm_num) (by norm_num)

end RDG

end EpRigidity
