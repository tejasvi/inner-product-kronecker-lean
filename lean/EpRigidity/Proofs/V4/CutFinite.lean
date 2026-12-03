import EpRigidity.Proofs.V4.CutRank

/-!
# Random subsets with independent inclusions

For a finite ground set `G` of vectors and probabilities `t`, the random set `K ⊆ G` contains each
`g ∈ G` independently with probability `t_g`; `𝔼_t F(K) = ∑_{K⊆G} Pr[K] F(K)` with
`Pr[K] = ∏_{g∈K} t_g ∏_{g∈G∖K}(1 − t_g)`.

* Conditioning on one element: `𝔼_{G ∪ {a}} F = 𝔼_G[(1 − t_a)F(K) + t_a F(K ∪ {a})]`.
* Harris's inequality: an increasing and a decreasing function are negatively correlated.
* The union of two independent random sets with inclusion probabilities `t, t'` is a random set with
  inclusion probabilities `1 − (1 − t)(1 − t')`; the union of `m` independent copies has inclusion
  probabilities `1 − (1 − t)^m`.
* The expectation of a function of one of `m` independent copies is its expectation.
-/

open Finset

namespace EpRigidity

namespace Cut

open TP Classical

variable {k : ℕ}

/-- `𝔼_t F(K)` for the random set `K ⊆ G` with independent inclusion probabilities `t`. -/
noncomputable def EK (t : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k)))
    (F : Finset (Finset (Fin k)) → ℝ) : ℝ :=
  ∑ K ∈ G.powerset, lawK t G K * F K

/-- Probabilities in `[0, 1]`. -/
def IsProb (t : Finset (Fin k) → ℝ) : Prop := ∀ g, 0 ≤ t g ∧ t g ≤ 1

theorem lawK_insert_out (t : Finset (Fin k) → ℝ) {G K : Finset (Finset (Fin k))}
    {a : Finset (Fin k)} (ha : a ∉ G) (hK : K ⊆ G) :
    lawK t (insert a G) K = (1 - t a) * lawK t G K := by
  unfold lawK
  have haK : a ∉ K := fun h => ha (hK h)
  rw [Finset.insert_sdiff_of_notMem _ haK, Finset.prod_insert (fun h => ha (Finset.sdiff_subset h))]
  ring

theorem lawK_insert_in (t : Finset (Fin k) → ℝ) {G K : Finset (Finset (Fin k))}
    {a : Finset (Fin k)} (ha : a ∉ G) (hK : K ⊆ G) :
    lawK t (insert a G) (insert a K) = t a * lawK t G K := by
  unfold lawK
  have haK : a ∉ K := fun h => ha (hK h)
  have hsd : insert a G \ insert a K = G \ K := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (Or.inl h1) h2
      · exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inr h1, ?_⟩
      rintro (h | h)
      · exact ha (h ▸ h1)
      · exact h2 h
  rw [hsd, Finset.prod_insert haK]
  ring

theorem lawK_nonneg {t : Finset (Fin k) → ℝ} (ht : IsProb t) (G K : Finset (Finset (Fin k))) :
    0 ≤ lawK t G K := by
  unfold lawK
  exact mul_nonneg (Finset.prod_nonneg fun g _ => (ht g).1)
    (Finset.prod_nonneg fun g _ => by linarith [(ht g).2])

@[simp] theorem EK_empty (t : Finset (Fin k) → ℝ) (F : Finset (Finset (Fin k)) → ℝ) :
    EK t ∅ F = F ∅ := by
  simp [EK, lawK]

theorem EK_insert (t : Finset (Fin k) → ℝ) {G : Finset (Finset (Fin k))} {a : Finset (Fin k)}
    (ha : a ∉ G) (F : Finset (Finset (Fin k)) → ℝ) :
    EK t (insert a G) F = EK t G (fun K => (1 - t a) * F K + t a * F (insert a K)) := by
  unfold EK
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [Finset.mem_powerset] at hK
  rw [lawK_insert_out t ha hK, lawK_insert_in t ha hK]
  ring

theorem EK_add (t : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k)))
    (F F' : Finset (Finset (Fin k)) → ℝ) :
    EK t G (fun K => F K + F' K) = EK t G F + EK t G F' := by
  unfold EK
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun K _ => by ring

theorem EK_mul (t : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k))) (c : ℝ)
    (F : Finset (Finset (Fin k)) → ℝ) : EK t G (fun K => c * F K) = c * EK t G F := by
  unfold EK
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ => by ring

theorem EK_const (t : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k))) (c : ℝ) :
    EK t G (fun _ => c) = c := by
  induction G using Finset.induction_on with
  | empty => simp
  | insert a G ha ih =>
    rw [EK_insert t ha]
    have : (fun _ : Finset (Finset (Fin k)) => (1 - t a) * c + t a * c) = fun _ => c := by
      funext K; ring
    rw [this, ih]

theorem EK_mono {t : Finset (Fin k) → ℝ} (ht : IsProb t) (G : Finset (Finset (Fin k)))
    {F F' : Finset (Finset (Fin k)) → ℝ} (h : ∀ K ⊆ G, F K ≤ F' K) : EK t G F ≤ EK t G F' := by
  unfold EK
  exact Finset.sum_le_sum fun K hK =>
    mul_le_mul_of_nonneg_left (h K (Finset.mem_powerset.1 hK)) (lawK_nonneg ht G K)

theorem EK_congr (t : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k)))
    {F F' : Finset (Finset (Fin k)) → ℝ} (h : ∀ K ⊆ G, F K = F' K) : EK t G F = EK t G F' := by
  unfold EK
  exact Finset.sum_congr rfl fun K hK => by rw [h K (Finset.mem_powerset.1 hK)]

/-- **Harris's inequality** for independent inclusions: an increasing `f` and a decreasing `g` satisfy
`𝔼[fg] ≤ 𝔼f 𝔼g`. -/
theorem harris {t : Finset (Fin k) → ℝ} (ht : IsProb t) (G : Finset (Finset (Fin k)))
    (f g : Finset (Finset (Fin k)) → ℝ)
    (hf : ∀ K K', K ⊆ K' → K' ⊆ G → f K ≤ f K') (hg : ∀ K K', K ⊆ K' → K' ⊆ G → g K' ≤ g K) :
    EK t G (fun K => f K * g K) ≤ EK t G f * EK t G g := by
  induction G using Finset.induction_on generalizing f g with
  | empty => simp
  | insert a G ha ih =>
    rw [EK_insert t ha, EK_insert t ha, EK_insert t ha]
    have hsub : ∀ K, K ⊆ G → K ⊆ insert a G := fun K h => h.trans (Finset.subset_insert _ _)
    have hsubi : ∀ K, K ⊆ G → insert a K ⊆ insert a G := fun K h => Finset.insert_subset_insert _ h
    -- the four restricted functions
    have hf0 : ∀ K K', K ⊆ K' → K' ⊆ G → f K ≤ f K' := fun K K' h h' => hf K K' h (hsub K' h')
    have hf1 : ∀ K K', K ⊆ K' → K' ⊆ G → f (insert a K) ≤ f (insert a K') :=
      fun K K' h h' => hf _ _ (Finset.insert_subset_insert _ h) (hsubi K' h')
    have hg0 : ∀ K K', K ⊆ K' → K' ⊆ G → g K' ≤ g K := fun K K' h h' => hg K K' h (hsub K' h')
    have hg1 : ∀ K K', K ⊆ K' → K' ⊆ G → g (insert a K') ≤ g (insert a K) :=
      fun K K' h h' => hg _ _ (Finset.insert_subset_insert _ h) (hsubi K' h')
    have i0 := ih f g hf0 hg0
    have i1 := ih (fun K => f (insert a K)) (fun K => g (insert a K)) hf1 hg1
    simp only [EK_add, EK_mul]
    set A0 := EK t G f
    set A1 := EK t G fun K => f (insert a K)
    set B0 := EK t G g
    set B1 := EK t G fun K => g (insert a K)
    have hA : A0 ≤ A1 := EK_mono ht G fun K hK =>
      hf K (insert a K) (Finset.subset_insert _ _) (hsubi K hK)
    have hB : B1 ≤ B0 := EK_mono ht G fun K hK =>
      hg K (insert a K) (Finset.subset_insert _ _) (hsubi K hK)
    have ht0 := (ht a).1
    have ht1 : 0 ≤ 1 - t a := by linarith [(ht a).2]
    have key : 0 ≤ t a * (1 - t a) * (A1 - A0) * (B0 - B1) :=
      mul_nonneg (mul_nonneg (mul_nonneg ht0 ht1) (by linarith)) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left i0 ht1, mul_le_mul_of_nonneg_left i1 ht0]

/-- The union of two independent random sets. -/
theorem EK_union (t t' : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k)))
    (F : Finset (Finset (Fin k)) → ℝ) :
    EK t G (fun K => EK t' G (fun K' => F (K ∪ K'))) =
      EK (fun g => 1 - (1 - t g) * (1 - t' g)) G F := by
  induction G using Finset.induction_on generalizing F with
  | empty => simp
  | insert a G ha ih =>
    rw [EK_insert t ha, EK_insert _ ha]
    simp only [EK_insert t' ha, EK_add, EK_mul, Finset.union_insert, Finset.insert_union,
      Finset.insert_idem]
    rw [ih F]
    have h2 := ih (fun S => F (insert a S))
    rw [h2]
    ring

/-- The cons decomposition of a sum over `Fin (m + 1)`-tuples. -/
theorem sum_piFinset_succ {β : Type*} {m : ℕ} (A : Finset β) (φ : (Fin (m + 1) → β) → ℝ) :
    ∑ Ks ∈ Fintype.piFinset (fun _ : Fin (m + 1) => A), φ Ks =
      ∑ a ∈ A, ∑ Ks ∈ Fintype.piFinset (fun _ : Fin m => A), φ (Fin.cons a Ks) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun Ks => (Ks 0, Fin.tail Ks)) (fun p => Fin.cons p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro Ks hKs
    simp only [Fintype.mem_piFinset] at hKs
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hKs 0, fun i => hKs i.succ⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
    simp only [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro Ks _; exact Fin.cons_self_tail Ks
  · intro p _; simp
  · intro Ks _; simp

theorem sup_cons {m : ℕ} (a : Finset (Finset (Fin k))) (Ks : Fin m → Finset (Finset (Fin k))) :
    (univ.sup (Fin.cons a Ks : Fin (m + 1) → Finset (Finset (Fin k)))) = a ∪ univ.sup Ks := by
  ext x
  simp only [Finset.mem_sup, Finset.mem_univ, true_and, Finset.mem_union, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]

/-- The probabilities `0` give the empty set. -/
theorem EK_zero (G : Finset (Finset (Fin k))) (F : Finset (Finset (Fin k)) → ℝ) :
    EK (fun _ => 0) G F = F ∅ := by
  induction G using Finset.induction_on with
  | empty => simp
  | insert a G ha ih =>
    rw [EK_insert _ ha]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact ih

/-- The union of `m` independent copies has inclusion probabilities `1 − (1 − t)^m`. -/
theorem EK_union_pow (t : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k))) (m : ℕ)
    (F : Finset (Finset (Fin k)) → ℝ) :
    ∑ Ks ∈ Fintype.piFinset (fun _ : Fin m => G.powerset),
        (∏ j, lawK t G (Ks j)) * F (univ.sup Ks) =
      EK (fun g => 1 - (1 - t g) ^ m) G F := by
  induction m generalizing F with
  | zero =>
    simp only [pow_zero, sub_self]
    rw [EK_zero]
    simp
  | succ m ih =>
    rw [sum_piFinset_succ]
    have h1 : ∀ a ∈ G.powerset, ∑ Ks ∈ Fintype.piFinset (fun _ : Fin m => G.powerset),
        (∏ j, lawK t G ((Fin.cons a Ks : Fin (m + 1) → Finset (Finset (Fin k))) j)) *
          F (univ.sup (Fin.cons a Ks : Fin (m + 1) → Finset (Finset (Fin k)))) =
        lawK t G a * EK (fun g => 1 - (1 - t g) ^ m) G (fun S => F (a ∪ S)) := by
      intro a _
      rw [← ih (fun S => F (a ∪ S)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun Ks _ => ?_
      rw [Fin.prod_univ_succ, sup_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [Finset.sum_congr rfl h1]
    change EK t G (fun a => EK (fun g => 1 - (1 - t g) ^ m) G (fun S => F (a ∪ S))) = _
    rw [EK_union]
    congr 1
    funext g
    ring

/-- The expectation of a function of the copy `j₀` among `m` independent copies. -/
theorem sum_piFinset_marginal (t : Finset (Fin k) → ℝ) (G : Finset (Finset (Fin k))) {m : ℕ}
    (j₀ : Fin m) (h : Finset (Finset (Fin k)) → ℝ) :
    ∑ Ks ∈ Fintype.piFinset (fun _ : Fin m => G.powerset), (∏ j, lawK t G (Ks j)) * h (Ks j₀) =
      EK t G h := by
  have e1 : ∀ Ks : Fin m → Finset (Finset (Fin k)), (∏ j, lawK t G (Ks j)) * h (Ks j₀) =
      ∏ j, (lawK t G (Ks j) * if j = j₀ then h (Ks j) else 1) := by
    intro Ks
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j₀]
    simp
  simp_rw [e1]
  rw [Finset.sum_prod_piFinset G.powerset (fun j K => lawK t G K * if j = j₀ then h K else 1)]
  have e2 : ∀ j, ∑ K ∈ G.powerset, (lawK t G K * if j = j₀ then h K else 1) =
      if j = j₀ then EK t G h else 1 := by
    intro j
    split_ifs
    · rfl
    · have := EK_const t G 1
      unfold EK at this
      simpa using this
  simp_rw [e2]
  rw [Finset.prod_ite_eq' Finset.univ j₀]
  simp

end Cut

end EpRigidity
