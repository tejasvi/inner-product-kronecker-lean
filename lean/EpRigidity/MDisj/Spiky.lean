import EpRigidity.Defs.Threshold

/-!
# Spiky matrices and spiky rank (Section 6.6 of arXiv:2612.00720v7)

A matrix `M` over a commutative ring `K` is *spiky* if `M x y = u(x) v(y) [a(x) = b(y)]` for
functions `u, v` into `K` and label maps `a, b`. The spiky rank of `M` is the least number of spiky
matrices with sum `M`. Here labels are natural numbers, and `SprLE M r` says that `M` is a sum of at
most `r` spiky matrices.

* Entrywise products of spiky matrices are spiky (`IsSpiky.mul`); hence `SprLE` is subadditive and
  submultiplicative (`SprLE.add`, `SprLE.mul`, `SprLE.sum`, `SprLE.prod`).
* Binary comparison (`sprLE_lt`): for label maps with values below `2^B`, the matrix `[b(y) < a(x)]`
  is a sum of `B` spiky matrices. Split off the top bit:
  `[b < a] = [a_top = 1 ∧ b_top = 0] + [a_top = b_top] · [b_low < a_low]`.
* Threshold and exact threshold comparisons of real functions (`sprLE_ge`, `isSpiky_eq`): on finite
  sets `α, β` with `|α| + |β| ≤ 2^m`, the matrix `[g(y) ≤ f(x)]` has spiky rank at most `m + 1`, and
  `[g(y) = f(x)]` is spiky. Replace the values by their ranks, `f` by odd and `g` by even numbers.
-/

open Finset

namespace EpRigidity

namespace MDisj

variable {K : Type*} [CommRing K] {α β : Type*}

/-- `M` is spiky: `M x y = u(x) v(y) [a(x) = b(y)]`. -/
def IsSpiky (M : α → β → K) : Prop :=
  ∃ (u : α → K) (v : β → K) (a : α → ℕ) (b : β → ℕ),
    ∀ x y, M x y = u x * v y * (if a x = b y then 1 else 0)

/-- `M` is a sum of at most `r` spiky matrices: its spiky rank is at most `r`. -/
def SprLE (M : α → β → K) (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Ms : ι → α → β → K), Fintype.card ι ≤ r ∧
    (∀ i, IsSpiky (Ms i)) ∧ ∀ x y, M x y = ∑ i, Ms i x y

theorem IsSpiky.mul {M M' : α → β → K} (h : IsSpiky M) (h' : IsSpiky M') :
    IsSpiky (fun x y => M x y * M' x y) := by
  obtain ⟨u, v, a, b, hM⟩ := h
  obtain ⟨u', v', a', b', hM'⟩ := h'
  refine ⟨fun x => u x * u' x, fun y => v y * v' y, fun x => Nat.pair (a x) (a' x),
    fun y => Nat.pair (b y) (b' y), fun x y => ?_⟩
  beta_reduce
  rw [hM, hM']
  by_cases h1 : a x = b y <;> by_cases h2 : a' x = b' y
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (Nat.pair_eq_pair.mpr ⟨h1, h2⟩)]
    ring
  · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (Nat.pair_eq_pair.mp h).2)]
    ring
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (Nat.pair_eq_pair.mp h).1)]
    ring
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (Nat.pair_eq_pair.mp h).1)]
    ring

theorem IsSpiky.const_mul {M : α → β → K} (c : K) (h : IsSpiky M) :
    IsSpiky (fun x y => c * M x y) := by
  obtain ⟨u, v, a, b, hM⟩ := h
  exact ⟨fun x => c * u x, v, a, b, fun x y => by beta_reduce; rw [hM]; ring⟩

theorem SprLE.congr {M M' : α → β → K} {r : ℕ} (h : SprLE M' r) (e : ∀ x y, M x y = M' x y) :
    SprLE M r := by
  obtain ⟨ι, _, Ms, hc, hs, hM⟩ := h
  exact ⟨ι, inferInstance, Ms, hc, hs, fun x y => (e x y).trans (hM x y)⟩

theorem SprLE.mono {M : α → β → K} {r r' : ℕ} (h : SprLE M r) (hr : r ≤ r') : SprLE M r' := by
  obtain ⟨ι, _, Ms, hc, hs, hM⟩ := h
  exact ⟨ι, inferInstance, Ms, hc.trans hr, hs, hM⟩

theorem IsSpiky.sprLE {M : α → β → K} (h : IsSpiky M) : SprLE M 1 :=
  ⟨Unit, inferInstance, fun _ => M, by simp, fun _ => h, fun x y => by simp⟩

theorem sprLE_zero : SprLE (fun (_ : α) (_ : β) => (0 : K)) 0 :=
  ⟨Empty, inferInstance, fun e => e.elim, by simp, fun e => e.elim, fun x y => by simp⟩

theorem SprLE.add {M M' : α → β → K} {r r' : ℕ} (h : SprLE M r) (h' : SprLE M' r') :
    SprLE (fun x y => M x y + M' x y) (r + r') := by
  obtain ⟨ι, _, Ms, hc, hs, hM⟩ := h
  obtain ⟨ι', _, Ms', hc', hs', hM'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim Ms Ms', ?_, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sum]
    omega
  · rintro (i | i)
    · exact hs i
    · exact hs' i
  · beta_reduce
    rw [hM, hM', Fintype.sum_sum_type]
    rfl

theorem SprLE.mul {M M' : α → β → K} {r r' : ℕ} (h : SprLE M r) (h' : SprLE M' r') :
    SprLE (fun x y => M x y * M' x y) (r * r') := by
  obtain ⟨ι, _, Ms, hc, hs, hM⟩ := h
  obtain ⟨ι', _, Ms', hc', hs', hM'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun p x y => Ms p.1 x y * Ms' p.2 x y, ?_,
    fun p => (hs p.1).mul (hs' p.2), fun x y => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hc hc'
  · beta_reduce
    rw [hM, hM', Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]

theorem SprLE.const_mul {M : α → β → K} {r : ℕ} (c : K) (h : SprLE M r) :
    SprLE (fun x y => c * M x y) r := by
  obtain ⟨ι, _, Ms, hc, hs, hM⟩ := h
  exact ⟨ι, inferInstance, fun i x y => c * Ms i x y, hc, fun i => (hs i).const_mul c,
    fun x y => by beta_reduce; rw [hM, Finset.mul_sum]⟩

theorem SprLE.sum {γ : Type*} [DecidableEq γ] (s : Finset γ) (M : γ → α → β → K) {r : ℕ}
    (h : ∀ j ∈ s, SprLE (M j) r) : SprLE (fun x y => ∑ j ∈ s, M j x y) (s.card * r) := by
  induction s using Finset.induction_on with
  | empty => exact (sprLE_zero.congr fun x y => by simp).mono (by simp)
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (h1.congr fun x y => by rw [Finset.sum_insert ha]).mono ?_
    rw [Finset.card_insert_of_notMem ha]
    nlinarith

theorem isSpiky_one : IsSpiky (fun (_ : α) (_ : β) => (1 : K)) :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ _ => by simp⟩

theorem SprLE.prod {γ : Type*} [DecidableEq γ] (s : Finset γ) (M : γ → α → β → K) {r : ℕ}
    (h : ∀ j ∈ s, SprLE (M j) r) : SprLE (fun x y => ∏ j ∈ s, M j x y) (r ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => exact isSpiky_one.sprLE.congr fun x y => by simp
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (h1.congr fun x y => by rw [Finset.prod_insert ha]).mono ?_
    rw [Finset.card_insert_of_notMem ha, pow_succ']

/-! ## Binary comparison -/

/-- For label maps with values below `2^B`, the matrix `[b(y) < a(x)]` is a sum of `B` spiky
matrices. -/
theorem sprLE_lt (B : ℕ) : ∀ (a : α → ℕ) (b : β → ℕ), (∀ x, a x < 2 ^ B) → (∀ y, b y < 2 ^ B) →
    SprLE (fun x y => if b y < a x then (1 : K) else 0) B := by
  induction B with
  | zero =>
    intro a b ha hb
    refine (sprLE_zero.congr fun x y => ?_).mono le_rfl
    have h1 := ha x
    have h2 := hb y
    rw [pow_zero] at h1 h2
    rw [ite_eq_right (by omega)]
  | succ B ih =>
    intro a b ha hb
    have hP : (0 : ℕ) < 2 ^ B := pow_pos two_pos B
    -- the identity for one entry
    have e : ∀ x y, (if b y < a x then (1 : K) else 0) =
        (if a x / 2 ^ B = 1 ∧ b y / 2 ^ B = 0 then 1 else 0) +
        (if a x / 2 ^ B = b y / 2 ^ B then 1 else 0) *
          (if b y % 2 ^ B < a x % 2 ^ B then 1 else 0) := by
      intro x y
      have hx := ha x
      have hy := hb y
      rw [pow_succ] at hx hy
      have dx := Nat.div_add_mod (a x) (2 ^ B)
      have dy := Nat.div_add_mod (b y) (2 ^ B)
      have mx := Nat.mod_lt (a x) hP
      have my := Nat.mod_lt (b y) hP
      have qx : a x / 2 ^ B < 2 := (Nat.div_lt_iff_lt_mul hP).mpr (by linarith)
      have qy : b y / 2 ^ B < 2 := (Nat.div_lt_iff_lt_mul hP).mpr (by linarith)
      generalize a x / 2 ^ B = hA at *
      generalize b y / 2 ^ B = hB at *
      generalize a x % 2 ^ B = lA at *
      generalize b y % 2 ^ B = lB at *
      generalize a x = A at *
      generalize b y = Bv at *
      generalize 2 ^ B = P at *
      have key : Bv < A ↔ ((hA = 1 ∧ hB = 0) ∨ (hA = hB ∧ lB < lA)) := by
        interval_cases hA <;> interval_cases hB <;> constructor <;> intro h <;> omega
      by_cases c1 : hA = 1 ∧ hB = 0
      · have c2 : ¬ hA = hB := by omega
        rw [ite_eq_left (key.mpr (Or.inl c1)), ite_eq_left c1, ite_eq_right c2]
        ring
      · by_cases c2 : hA = hB
        · by_cases c3 : lB < lA
          · rw [ite_eq_left (key.mpr (Or.inr ⟨c2, c3⟩)), ite_eq_right c1, ite_eq_left c2,
              ite_eq_left c3]
            ring
          · have c0 : ¬ Bv < A := fun h => by
              rcases key.mp h with h | h
              · exact c1 h
              · exact c3 h.2
            rw [ite_eq_right c0, ite_eq_right c1, ite_eq_left c2, ite_eq_right c3]
            ring
        · have c0 : ¬ Bv < A := fun h => by
            rcases key.mp h with h | h
            · exact c1 h
            · exact c2 h.1
          rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2]
          ring
    -- the two terms
    have t1 : IsSpiky (fun x y => if a x / 2 ^ B = 1 ∧ b y / 2 ^ B = 0 then (1 : K) else 0) := by
      refine ⟨fun x => if a x / 2 ^ B = 1 then 1 else 0, fun y => if b y / 2 ^ B = 0 then 1 else 0,
        fun _ => 0, fun _ => 0, fun x y => ?_⟩
      by_cases h1 : a x / 2 ^ B = 1 <;> by_cases h2 : b y / 2 ^ B = 0 <;> simp [h1, h2]
    have t2 : IsSpiky (fun x y => if a x / 2 ^ B = b y / 2 ^ B then (1 : K) else 0) :=
      ⟨fun _ => 1, fun _ => 1, fun x => a x / 2 ^ B, fun y => b y / 2 ^ B, fun x y => by simp⟩
    have t3 := ih (fun x => a x % 2 ^ B) (fun y => b y % 2 ^ B) (fun x => Nat.mod_lt _ hP)
      (fun y => Nat.mod_lt _ hP)
    have h := t1.sprLE.add (t2.sprLE.mul t3)
    refine (h.congr e).mono ?_
    omega

/-! ## Threshold comparisons of real functions -/

section Rank

variable [Fintype α] [Fintype β]

/-- The values of `f` and `g`. -/
noncomputable def vals (f : α → ℝ) (g : β → ℝ) : Finset ℝ :=
  (univ.image f) ∪ (univ.image g)

/-- The rank of `t` among the values: the number of values below `t`. -/
noncomputable def rk (f : α → ℝ) (g : β → ℝ) (t : ℝ) : ℕ := ((vals f g).filter (· < t)).card

theorem rk_le_iff (f : α → ℝ) (g : β → ℝ) {s t : ℝ} (ht : t ∈ vals f g) :
    s ≤ t ↔ rk f g s ≤ rk f g t := by
  constructor
  · intro hst
    refine Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, lt_of_lt_of_le hv.2 hst⟩
  · intro hr
    by_contra hst
    push Not at hst
    have hsub0 : (vals f g).filter (· < t) ⊆ (vals f g).filter (· < s) := fun v hv => by
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, lt_trans hv.2 hst⟩
    have hsub : (vals f g).filter (· < t) ⊂ (vals f g).filter (· < s) := by
      rw [Finset.ssubset_iff_of_subset hsub0]
      exact ⟨t, by simp only [Finset.mem_filter]; exact ⟨ht, hst⟩, by simp⟩
    exact absurd (Finset.card_lt_card hsub) (by unfold rk at hr; omega)

theorem rk_lt_card (f : α → ℝ) (g : β → ℝ) {t : ℝ} (ht : t ∈ vals f g) :
    rk f g t < (vals f g).card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨t, ht, lt_irrefl t⟩)

theorem card_vals_le (f : α → ℝ) (g : β → ℝ) :
    (vals f g).card ≤ Fintype.card α + Fintype.card β :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem f_mem_vals (f : α → ℝ) (g : β → ℝ) (x : α) : f x ∈ vals f g :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ x))

theorem g_mem_vals (f : α → ℝ) (g : β → ℝ) (y : β) : g y ∈ vals f g :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ y))

/-- **Threshold comparisons.** If `|α| + |β| ≤ 2^m`, the matrix `[g(y) ≤ f(x)]` is a sum of `m + 1`
spiky matrices. -/
theorem sprLE_ge (f : α → ℝ) (g : β → ℝ) (m : ℕ)
    (hcard : Fintype.card α + Fintype.card β ≤ 2 ^ m) :
    SprLE (fun x y => if g y ≤ f x then (1 : K) else 0) (m + 1) := by
  have hV := (card_vals_le f g).trans hcard
  have ha : ∀ x, 2 * rk f g (f x) + 1 < 2 ^ (m + 1) := fun x => by
    have := rk_lt_card f g (f_mem_vals f g x)
    rw [pow_succ]
    omega
  have hb : ∀ y, 2 * rk f g (g y) < 2 ^ (m + 1) := fun y => by
    have := rk_lt_card f g (g_mem_vals f g y)
    rw [pow_succ]
    omega
  refine (sprLE_lt (m + 1) (fun x => 2 * rk f g (f x) + 1) (fun y => 2 * rk f g (g y)) ha hb).congr
    fun x y => ?_
  have hiff : g y ≤ f x ↔ 2 * rk f g (g y) < 2 * rk f g (f x) + 1 := by
    rw [rk_le_iff f g (f_mem_vals f g x)]
    omega
  by_cases h : g y ≤ f x
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

/-- **Exact threshold comparisons.** The matrix `[g(y) = f(x)]` is spiky. -/
theorem isSpiky_eq (f : α → ℝ) (g : β → ℝ) :
    IsSpiky (fun x y => if g y = f x then (1 : K) else 0) := by
  refine ⟨fun _ => 1, fun _ => 1, fun x => rk f g (f x), fun y => rk f g (g y), fun x y => ?_⟩
  beta_reduce
  have hiff : g y = f x ↔ rk f g (f x) = rk f g (g y) := by
    constructor
    · intro h
      rw [h]
    · intro h
      have h1 := (rk_le_iff f g (g_mem_vals f g y)).mpr h.le
      have h2 := (rk_le_iff f g (f_mem_vals f g x)).mpr h.ge
      linarith
  by_cases h : g y = f x
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    ring

end Rank

end MDisj

end EpRigidity
