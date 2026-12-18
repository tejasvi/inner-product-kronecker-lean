import EpRigidity.Defs.C11Notions

/-!
# Lemma 5.27 from the logarithmic obstruction and an expander family

Lemma 5.27 (`unb_lem_noports 𝒳`, a premise of the record): if `𝒳` admits no ports, the conclusions
`PlaceConcl 𝒳` of Lemma 5.25 hold. The paper proves it by rerunning the proof of [INT, Lemma 8.2],
whose only use of its hypothesis is the logarithmic obstruction [HC, Theorem 4.2]. Here that proof is
formalized for the two bounds that `PlaceConcl` records ((8.2) and (8.3)), from named hypotheses:

* `HC_T42 𝒳`: [HC, Theorem 4.2], the logarithmic obstruction for a class without ports;
* `ExpanderFamily`: regular multigraphs of every order `2^k` with a common degree and a uniform
  scalar Poincaré inequality (the expanders of [INT, proof of Lemma 8.2]);
* `MetricClass 𝒳`: the members of `𝒳` are (pseudo)metric spaces (they are Hadamard spaces);
* `ScaleClosed 𝒳`: `𝒳` is closed under rescaling ("some placement in a rescaled space").

`noports_placeConcl`: under these hypotheses, `¬ AdmitsPorts 𝒳 → PlaceConcl 𝒳`, which is
`unb_lem_noports 𝒳` by definition.

The proof follows [INT, proof of Lemma 8.2]: superimpose an expander and holding arcs on the
multigraph to get a regular multigraph on `P = pow2Ceil |V|` vertices; the logarithmic obstruction
gives a placement with `𝔼 d(x_U, x_V)² = 1` and `𝔼 d(x_I, x_J)² = O(1/log P)` after rescaling;
Cauchy–Schwarz gives (8.2); the scalar Poincaré inequality of the expander bounds the variance of
every `1`-Lipschitz function by `O(1/log P)`, and the density `N/P` of a list of `N` distinct
vertices gives (8.3).
-/

noncomputable section

namespace EpRigidity

open Finset

/-! ## Named hypotheses -/

/-- The members of `𝒳` are pseudometric spaces. -/
def MetricClass (𝒳 : Set PricedSpace) : Prop :=
  ∀ X ∈ 𝒳, (∀ a, X.dist a a = 0) ∧ (∀ a b, X.dist a b = X.dist b a) ∧
    ∀ a b c, X.dist a c ≤ X.dist a b + X.dist b c

/-- `𝒳` is closed under rescaling: for `X ∈ 𝒳` and `s > 0` some member of `𝒳` contains a copy of
`X` with distances multiplied by `s`. -/
def ScaleClosed (𝒳 : Set PricedSpace) : Prop :=
  ∀ X ∈ 𝒳, ∀ s : ℝ, 0 < s → ∃ Y ∈ 𝒳, ∃ φ : X.pt → Y.pt, ∀ a b, Y.dist (φ a) (φ b) = s * X.dist a b

/-- **[HC, Theorem 4.2]** (the logarithmic obstruction), quoted: "Let `P` be the walk on a
`d`-regular multigraph with `n ≥ 2` vertices, `d ≥ 1`, and uniform stationary law `π`. Suppose that
`V_π(x) ≤ β E_P(x)` for every placement `x` in every member of a class of Hadamard spaces without
ports. Then `β ≥ c log n / log(d+1)` for an absolute constant `c > 0`." HC defines
`V_π(x) = Σ_{u,v} π(u) π(v) d(x_u, x_v)²` and `E_P(x) = Σ_{u,v} π(u) P(u,v) d(x_u, x_v)²`. For the
uniform law and the walk of a symmetric `d`-regular multigraph (a holding arc counted once) these are
exactly the two forms of `AdmitsPorts`. In this statement the constant `c` may depend on `𝒳`, which is
weaker than HC's absolute constant. The hypothesis `¬ AdmitsPorts 𝒳` stands for "without ports". That
the members of `𝒳` are Hadamard spaces is a property of the intended class, not of an arbitrary `𝒳`;
it is what makes the hypothesis true for that class. -/
def HC_T42 (𝒳 : Set PricedSpace) : Prop :=
  ¬ AdmitsPorts 𝒳 → ∃ c : ℝ, 0 < c ∧ ∀ (m d : ℕ) (A : Fin m → Fin m → ℕ) (β : ℝ), 2 ≤ m → 1 ≤ d →
    (∀ u v, A u v = A v u) → (∀ u, ∑ v, A u v = d) →
    (∀ X ∈ 𝒳, ∀ x : Fin m → X.pt,
      1 / (m : ℝ) ^ 2 * ∑ u, ∑ v, X.dist (x u) (x v) ^ 2 ≤
        β * (1 / ((m : ℝ) * d) * ∑ u, ∑ v, (A u v : ℝ) * X.dist (x u) (x v) ^ 2)) →
    c * Real.log m / Real.log (d + 1) ≤ β

/-- **Expanders** ([INT, proof of Lemma 8.2], "a scalar expander on all `P` vertices, of fixed
degree and with a fixed spectral gap", citing its references [23, 31]): symmetric `d`-regular
multigraphs on `2^k` vertices for every `k ≥ 1`, with a uniform scalar Poincaré inequality. This is a
standard fact about expander families. The Poincaré form is the usual one,
`Var f ≤ C · 𝔼_{arcs} (f_I − f_J)² / 2` with the factors of two absorbed. -/
def ExpanderFamily : Prop :=
  ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ ∀ k : ℕ, 1 ≤ k → ∃ A : Fin (2 ^ k) → Fin (2 ^ k) → ℕ,
    (∀ u v, A u v = A v u) ∧ (∀ u, ∑ v, A u v = d) ∧
    ∀ f : Fin (2 ^ k) → ℝ, 1 / ((2 ^ k : ℕ) : ℝ) ^ 2 * ∑ u, ∑ v, (f u - f v) ^ 2 ≤
      C * (1 / (((2 ^ k : ℕ) : ℝ) * d) * ∑ u, ∑ v, (A u v : ℝ) * (f u - f v) ^ 2)

namespace NoPortsAux

/-! ## Finite sums -/

section sums

variable {n : ℕ}

theorem sum_sq_sub (x : Fin n → ℝ) (a : ℝ) :
    ∑ i, (x i - a) ^ 2 = ∑ i, x i ^ 2 - 2 * a * ∑ i, x i + n * a ^ 2 := by
  have h : ∀ i, (x i - a) ^ 2 = x i ^ 2 - 2 * a * x i + a ^ 2 := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `∑_u ∑_v (h_u − h_v)² = 2 n ∑_u (h_u − μ)²` for the mean `μ`. -/
theorem sum_sum_sq_sub_eq (h : Fin n → ℝ) (hn : 0 < n) :
    ∑ u, ∑ v, (h u - h v) ^ 2 = 2 * n * ∑ u, (h u - (∑ v, h v) / n) ^ 2 := by
  have e1 : ∀ u, ∑ v, (h u - h v) ^ 2 = ∑ v, h v ^ 2 - 2 * h u * ∑ v, h v + n * h u ^ 2 := by
    intro u
    rw [← sum_sq_sub h (h u)]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [Finset.sum_congr rfl fun u _ => e1 u, sum_sq_sub h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

/-- The variance identity for a function of two variables: with `g v = (∑_u D u v)/n` and
`μ = (∑_v g v)/n`, `∑∑ (D − μ)² = ∑_v ∑_u (D u v − g v)² + n ∑_v (g v − μ)²`. -/
theorem sum_sum_sq_decomp (D : Fin n → Fin n → ℝ) (hn : 0 < n) :
    ∑ v, ∑ u, (D u v - (∑ v, (∑ u, D u v) / n) / n) ^ 2 =
      ∑ v, ∑ u, (D u v - (∑ u, D u v) / n) ^ 2 +
        n * ∑ v, ((∑ u, D u v) / n - (∑ v, (∑ u, D u v) / n) / n) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sum_sq_sub (fun u => D u v), sum_sq_sub (fun u => D u v)]
  field_simp
  ring

/-- The average of a nonnegative function over an injective list is at most `n/N` times its average
over all of `Fin n`: `∑_i f (A i) ≤ ∑_u f u`. -/
theorem sum_comp_inj_le {N : ℕ} (f : Fin n → ℝ) (hf : ∀ u, 0 ≤ f u) (A : Fin N → Fin n)
    (hA : Function.Injective A) : ∑ i, f (A i) ≤ ∑ u, f u := by
  rw [← Finset.sum_image fun i _ j _ h => hA h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hf u

end sums

/-! ## The multigraph as arc multiplicities -/

section graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {P : ℕ}

/-- The arc multiplicities of `G` on `Fin P` through the injection `ι`: each edge gives the two arcs
`(ι src, ι tgt)` and `(ι tgt, ι src)` (a loop gives two diagonal arcs). -/
def arcG (G : MGraph V E) (ι : V → Fin P) (u v : Fin P) : ℕ :=
  ∑ e, ((if ι (G.src e) = u ∧ ι (G.tgt e) = v then 1 else 0) +
    (if ι (G.tgt e) = u ∧ ι (G.src e) = v then 1 else 0))

theorem arcG_symm (G : MGraph V E) (ι : V → Fin P) (u v : Fin P) :
    arcG G ι u v = arcG G ι v u := by
  unfold arcG
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Nat.add_comm]
  congr 1 <;> exact if_congr and_comm rfl rfl

theorem sum_ite_and_eq {α : Type} [Fintype α] [DecidableEq α] (p : Prop) [Decidable p] (a : α) :
    ∑ v : α, (if p ∧ a = v then (1 : ℕ) else 0) = if p then 1 else 0 := by
  by_cases hp : p
  · simp [hp]
  · simp [hp]

theorem arcG_row (G : MGraph V E) (ι : V → Fin P) (u : Fin P) :
    ∑ v, arcG G ι u v = ∑ e, ((if ι (G.src e) = u then 1 else 0) +
      (if ι (G.tgt e) = u then 1 else 0)) := by
  unfold arcG
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_add_distrib, sum_ite_and_eq, sum_ite_and_eq]

theorem arcG_row_le (G : MGraph V E) (ι : V → Fin P) (hι : Function.Injective ι) (D : ℕ)
    (hG : G.MaxDegLE D) (u : Fin P) : ∑ v, arcG G ι u v ≤ D := by
  rw [arcG_row, Finset.sum_add_distrib]
  by_cases hu : ∃ w, ι w = u
  · obtain ⟨w, rfl⟩ := hu
    have h1 : ∑ e, (if ι (G.src e) = ι w then 1 else 0) = (univ.filter fun e => G.src e = w).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun e _ => by simp [hι.eq_iff]
    have h2 : ∑ e, (if ι (G.tgt e) = ι w then 1 else 0) = (univ.filter fun e => G.tgt e = w).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun e _ => by simp [hι.eq_iff]
    rw [h1, h2]
    exact hG w
  · push Not at hu
    have h1 : ∑ e, (if ι (G.src e) = u then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun e _ => by simp [hu (G.src e)]
    have h2 : ∑ e, (if ι (G.tgt e) = u then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun e _ => by simp [hu (G.tgt e)]
    rw [h1, h2]
    exact Nat.zero_le _

theorem sum_sum_sum_comm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (Y : α → β → γ → ℝ) : ∑ a, ∑ b, ∑ c, Y a b c = ∑ c, ∑ a, ∑ b, Y a b c := by
  calc ∑ a, ∑ b, ∑ c, Y a b c = ∑ a, ∑ c, ∑ b, Y a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, Y a b c := Finset.sum_comm

theorem sum_sum_ite_and_mul {α : Type} [Fintype α] [DecidableEq α] (a b : α) (F : α → α → ℝ) :
    ∑ u, ∑ v, (if a = u ∧ b = v then (1 : ℝ) else 0) * F u v = F a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · intro h
      exact absurd (Finset.mem_univ b) h
  · intro u _ hu
    exact Finset.sum_eq_zero fun v _ => by simp [Ne.symm hu]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Weighted sums over the arcs of `G`. -/
theorem sum_arcG_mul (G : MGraph V E) (ι : V → Fin P) (F : Fin P → Fin P → ℝ) :
    ∑ u, ∑ v, (arcG G ι u v : ℝ) * F u v =
      ∑ e, (F (ι (G.src e)) (ι (G.tgt e)) + F (ι (G.tgt e)) (ι (G.src e))) := by
  have h : ∀ u v, (arcG G ι u v : ℝ) * F u v =
      ∑ e, ((if ι (G.src e) = u ∧ ι (G.tgt e) = v then (1 : ℝ) else 0) * F u v +
        (if ι (G.tgt e) = u ∧ ι (G.src e) = v then (1 : ℝ) else 0) * F u v) := by
    intro u v
    unfold arcG
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    push_cast
    ring
  simp only [h]
  rw [sum_sum_sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.sum_add_distrib, sum_sum_ite_and_mul]

/-- The number of edges is at most `D |V| / 2 ≤ D |V|`: `2 |E| = ∑_v deg v`. -/
theorem card_edges_le (G : MGraph V E) (D : ℕ) (hG : G.MaxDegLE D) :
    Fintype.card E ≤ Fintype.card V * D := by
  have h1 : ∑ v, G.degree v = 2 * Fintype.card E := by
    unfold MGraph.degree
    rw [Finset.sum_add_distrib]
    have hs : ∀ f : E → V, ∑ v, (univ.filter fun e => f e = v).card = Fintype.card E := by
      intro f
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise fun e _ => Finset.mem_univ (f e)).symm
    rw [hs G.src, hs G.tgt]
    ring
  have h2 : ∑ v, G.degree v ≤ ∑ _v : V, D := Finset.sum_le_sum fun v _ => hG v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

end graph

/-! ## The analytic core: Lipschitz variance and distant terminals -/

section core

variable {Z : Type} {P : ℕ}

/-- `F` is `1`-Lipschitz for `d`. -/
def Lip1 (d : Z → Z → ℝ) (F : Z → ℝ) : Prop := ∀ a b, |F a - F b| ≤ d a b

theorem lip1_dist (d : Z → Z → ℝ) (hds : ∀ a b, d a b = d b a)
    (hdt : ∀ a b c, d a c ≤ d a b + d b c) (t : Z) : Lip1 d fun z => d z t := by
  intro a b
  rw [abs_sub_le_iff]
  constructor
  · have := hdt a b t; linarith
  · have := hdt b a t; rw [hds b a] at this; linarith

theorem lip1_avg (d : Z → Z → ℝ) (hds : ∀ a b, d a b = d b a)
    (hdt : ∀ a b c, d a c ≤ d a b + d b c) (y : Fin P → Z) (hP : 0 < P) :
    Lip1 d fun z => (∑ u, d z (y u)) / P := by
  intro a b
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  rw [← sub_div, abs_div, abs_of_pos hP', div_le_iff₀ hP', ← Finset.sum_sub_distrib]
  calc |∑ u, (d a (y u) - d b (y u))| ≤ ∑ u, |d a (y u) - d b (y u)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u : Fin P, d a b := Finset.sum_le_sum fun u _ => by
        rw [abs_sub_le_iff]
        constructor
        · have := hdt a b (y u); linarith
        · have := hdt b a (y u); rw [hds b a] at this; linarith
    _ = d a b * P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- From `(1/P²) ∑∑ (h_u − h_v)² ≤ κ` to `∑_u (h_u − mean)² ≤ P κ / 2`. -/
theorem sum_dev_le (h : Fin P → ℝ) (hP : 0 < P) (κ : ℝ)
    (hk : 1 / (P : ℝ) ^ 2 * ∑ u, ∑ v, (h u - h v) ^ 2 ≤ κ) :
    ∑ u, (h u - (∑ v, h v) / P) ^ 2 ≤ P * κ / 2 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  rw [sum_sum_sq_sub_eq h hP] at hk
  have e : 1 / (P : ℝ) ^ 2 * (2 * P * ∑ u, (h u - (∑ v, h v) / P) ^ 2) =
      2 * (∑ u, (h u - (∑ v, h v) / P) ^ 2) / P := by
    field_simp
  rw [e, div_le_iff₀ hP'] at hk
  linarith

theorem three_sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem mu_sq_bound {μ κ : ℝ} (h0 : 0 ≤ μ) (h1 : 0 ≤ 1 - μ ^ 2) (h2 : 1 - μ ^ 2 ≤ κ) :
    (μ - 1) ^ 2 ≤ κ := by
  have hle : μ ≤ 1 := by nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Distant terminals** ((8.3)): for a placement with `𝔼 d(y_U, y_V)² = 1` in which every
`1`-Lipschitz function has `(1/P²) ∑∑ (F y_u − F y_v)² ≤ κ`, any two injective lists of `N`
vertices have `(1/N²) ∑∑ (d(y_a, y_t) − 1)² ≤ 6 κ P / N`. -/
theorem list_bound (d : Z → Z → ℝ) (hd0 : ∀ a, d a a = 0) (hds : ∀ a b, d a b = d b a)
    (hdt : ∀ a b c, d a c ≤ d a b + d b c) (y : Fin P → Z) (hP : 0 < P)
    (hV : 1 / (P : ℝ) ^ 2 * ∑ u, ∑ v, d (y u) (y v) ^ 2 = 1) (κ : ℝ)
    (hvar : ∀ F : Z → ℝ, Lip1 d F → 1 / (P : ℝ) ^ 2 * ∑ u, ∑ v, (F (y u) - F (y v)) ^ 2 ≤ κ)
    {N : ℕ} (A B : Fin N → Fin P) (hN : 1 ≤ N) (hA : Function.Injective A)
    (hB : Function.Injective B) :
    1 / (N : ℝ) ^ 2 * ∑ i, ∑ j, (d (y (A i)) (y (B j)) - 1) ^ 2 ≤ 6 * κ * P / N := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hPne : (P : ℝ) ≠ 0 := hP'.ne'
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNP : (N : ℝ) ≤ P := by
    have := Fintype.card_le_of_injective A hA
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hdn : ∀ a b, 0 ≤ d a b := fun a b => by
    have := hdt a b a; rw [hd0, hds b a] at this; linarith
  have hκ : 0 ≤ κ := by
    have := hvar (fun _ => 0) fun a b => by simp [hdn a b]
    simpa using this
  -- the averages `g t = 𝔼_u d(y_u, y_t)` and `μ = 𝔼 g`
  obtain ⟨g, hg⟩ : ∃ g : Fin P → ℝ, ∀ t, g t = (∑ u, d (y u) (y t)) / P := ⟨_, fun t => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ t, g t) / P := ⟨_, rfl⟩
  have hdevt : ∀ t, ∑ u, (d (y u) (y t) - g t) ^ 2 ≤ P * κ / 2 := by
    intro t
    have hv : 1 / (P : ℝ) ^ 2 * ∑ u, ∑ v, (d (y u) (y t) - d (y v) (y t)) ^ 2 ≤ κ :=
      hvar (fun z => d z (y t)) (lip1_dist d hds hdt (y t))
    have h := sum_dev_le (fun u => d (y u) (y t)) hP κ hv
    rw [hg t]
    exact h
  have hgF : ∀ t, (∑ w, d (y t) (y w)) / (P : ℝ) = g t := fun t => by
    rw [hg t]
    congr 1
    exact Finset.sum_congr rfl fun w _ => hds _ _
  have hdevg : ∑ t, (g t - μ) ^ 2 ≤ P * κ / 2 := by
    have h1 : 1 / (P : ℝ) ^ 2 * ∑ u, ∑ v,
        ((∑ w, d (y u) (y w)) / (P : ℝ) - (∑ w, d (y v) (y w)) / (P : ℝ)) ^ 2 ≤ κ :=
      hvar (fun z => (∑ w, d z (y w)) / (P : ℝ)) (lip1_avg d hds hdt y hP)
    simp only [hgF] at h1
    rw [hμ]
    exact sum_dev_le g hP κ h1
  -- `1 − μ² ≤ κ`
  have hdec := sum_sum_sq_decomp (fun u t => d (y u) (y t)) hP
  simp only [← hg] at hdec
  rw [← hμ] at hdec
  have hsd2 : ∑ t, ∑ u, d (y u) (y t) ^ 2 = (P : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    field_simp at hV
    linarith
  have hsd1 : ∑ t, ∑ u, d (y u) (y t) = (P : ℝ) ^ 2 * μ := by
    have e : ∀ t, ∑ u, d (y u) (y t) = P * g t := fun t => by rw [hg t]; field_simp
    rw [Finset.sum_congr rfl fun t _ => e t, ← Finset.mul_sum, hμ]
    field_simp
  have hexp1 : ∑ t, ∑ u, (d (y u) (y t) - μ) ^ 2 = (P : ℝ) ^ 2 * (1 - μ ^ 2) := by
    rw [Finset.sum_congr rfl fun t _ => sum_sq_sub (fun u => d (y u) (y t)) μ]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsd2, hsd1]
    ring
  have hsum1 : ∑ t, ∑ u, (d (y u) (y t) - g t) ^ 2 ≤ P * (P * κ / 2) := by
    calc _ ≤ ∑ _t : Fin P, P * κ / 2 := Finset.sum_le_sum fun t _ => hdevt t
      _ = P * (P * κ / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hPg : (P : ℝ) * ∑ t, (g t - μ) ^ 2 ≤ P * (P * κ / 2) :=
    mul_le_mul_of_nonneg_left hdevg hP'.le
  have h1μ : 1 - μ ^ 2 ≤ κ := by
    have h2 : (P : ℝ) ^ 2 * (1 - μ ^ 2) ≤ (P : ℝ) ^ 2 * κ := by
      rw [← hexp1, hdec]
      have e2 : (P : ℝ) * (P * κ / 2) + P * (P * κ / 2) = (P : ℝ) ^ 2 * κ := by ring
      linarith [hsum1, hPg]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hμ0 : 0 ≤ μ := by
    rw [hμ]
    apply div_nonneg _ hP'.le
    exact Finset.sum_nonneg fun t _ => by
      rw [hg t]; exact div_nonneg (Finset.sum_nonneg fun u _ => hdn _ _) hP'.le
  have h4 : 0 ≤ 1 - μ ^ 2 := by
    have h3 : 0 ≤ (P : ℝ) ^ 2 * (1 - μ ^ 2) := by
      rw [← hexp1]; exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun u _ => sq_nonneg _
    by_contra hneg
    push Not at hneg
    have h5 : (P : ℝ) ^ 2 * (1 - μ ^ 2) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  have hμ1 : (μ - 1) ^ 2 ≤ κ := mu_sq_bound hμ0 h4 h1μ
  -- the lists
  have hrow : ∀ t, ∑ i, (d (y (A i)) (y t) - g t) ^ 2 ≤ P * κ / 2 := fun t =>
    le_trans (sum_comp_inj_le (fun u => (d (y u) (y t) - g t) ^ 2) (fun u => sq_nonneg _) A hA)
      (hdevt t)
  have hcol : ∑ j, (g (B j) - μ) ^ 2 ≤ P * κ / 2 :=
    le_trans (sum_comp_inj_le (fun t => (g t - μ) ^ 2) (fun t => sq_nonneg _) B hB) hdevg
  have hpt : ∀ i j, (d (y (A i)) (y (B j)) - 1) ^ 2 ≤
      3 * ((d (y (A i)) (y (B j)) - g (B j)) ^ 2 + (g (B j) - μ) ^ 2 + (μ - 1) ^ 2) := by
    intro i j
    have e3 : d (y (A i)) (y (B j)) - 1 =
        (d (y (A i)) (y (B j)) - g (B j)) + (g (B j) - μ) + (μ - 1) := by ring
    rw [e3]
    exact three_sq _ _ _
  have e : ∑ i, ∑ j, 3 * ((d (y (A i)) (y (B j)) - g (B j)) ^ 2 + (g (B j) - μ) ^ 2 +
      (μ - 1) ^ 2) = 3 * (∑ i, ∑ j, (d (y (A i)) (y (B j)) - g (B j)) ^ 2) +
        3 * (∑ _i : Fin N, ∑ j, (g (B j) - μ) ^ 2) + 3 * (∑ _i : Fin N, ∑ _j : Fin N, (μ - 1) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS1 : ∑ i, ∑ j, (d (y (A i)) (y (B j)) - g (B j)) ^ 2 ≤ N * (P * κ / 2) := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, (d (y (A i)) (y (B j)) - g (B j)) ^ 2 ≤ ∑ _j : Fin N, P * κ / 2 :=
          Finset.sum_le_sum fun j _ => hrow (B j)
      _ = N * (P * κ / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS2 : ∑ _i : Fin N, ∑ j, (g (B j) - μ) ^ 2 ≤ N * (P * κ / 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hcol hN'.le
  have hS3 : ∑ _i : Fin N, ∑ _j : Fin N, (μ - 1) ^ 2 ≤ N ^ 2 * κ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (N : ℝ) * (N * (μ - 1) ^ 2) = N ^ 2 * (μ - 1) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hμ1 (by positivity)
  have htot : ∑ i, ∑ j, (d (y (A i)) (y (B j)) - 1) ^ 2 ≤
      3 * (N * (P * κ / 2) + N * (P * κ / 2) + N ^ 2 * κ) := by
    calc _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = _ := e
      _ ≤ _ := by linarith [hS1, hS2, hS3]
  calc 1 / (N : ℝ) ^ 2 * ∑ i, ∑ j, (d (y (A i)) (y (B j)) - 1) ^ 2
      ≤ 1 / (N : ℝ) ^ 2 * (3 * (N * (P * κ / 2) + N * (P * κ / 2) + N ^ 2 * κ)) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = 3 * κ * (P + N) / N := by field_simp; ring
    _ ≤ 6 * κ * P / N := by
        rw [div_le_div_iff_of_pos_right hN']
        have := mul_le_mul_of_nonneg_left hNP hκ
        linarith

end core

/-! ## The augmented multigraph, short edges, and the proof of Lemma 5.27 -/

section assembly

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {P : ℕ}

/-- `G` (through `ι`), the expander `Ae` and holding arcs, as one regular multigraph of degree
`D + de` on `Fin P`. -/
def augArcs (G : MGraph V E) (ι : V → Fin P) (Ae : Fin P → Fin P → ℕ) (D : ℕ) (u v : Fin P) : ℕ :=
  arcG G ι u v + Ae u v + (if u = v then D - ∑ w, arcG G ι u w else 0)

theorem augArcs_symm (G : MGraph V E) (ι : V → Fin P) (Ae : Fin P → Fin P → ℕ) (D : ℕ)
    (hAe : ∀ u v, Ae u v = Ae v u) (u v : Fin P) : augArcs G ι Ae D u v = augArcs G ι Ae D v u := by
  unfold augArcs
  rw [arcG_symm G ι u v, hAe u v]
  by_cases h : u = v
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem augArcs_row (G : MGraph V E) (ι : V → Fin P) (hι : Function.Injective ι)
    (Ae : Fin P → Fin P → ℕ) (D de : ℕ) (hG : G.MaxDegLE D) (hAe : ∀ u, ∑ v, Ae u v = de)
    (u : Fin P) : ∑ v, augArcs G ι Ae D u v = D + de := by
  unfold augArcs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hAe u, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  have := arcG_row_le G ι hι D hG u
  omega

theorem lip_var_of_expander {Z : Type} (d : Z → Z → ℝ) (y : Fin P → Z) (hP : 0 < P)
    (A Ae : Fin P → Fin P → ℕ) (d₀ de : ℕ) (hde : 1 ≤ de) (hd₀ : 1 ≤ d₀)
    (hle : ∀ u v, Ae u v ≤ A u v) (Ce : ℝ) (hCe : 0 ≤ Ce)
    (hpoinc : ∀ f : Fin P → ℝ, 1 / (P : ℝ) ^ 2 * ∑ u, ∑ v, (f u - f v) ^ 2 ≤
      Ce * (1 / ((P : ℝ) * de) * ∑ u, ∑ v, (Ae u v : ℝ) * (f u - f v) ^ 2))
    (η : ℝ) (hE : 1 / ((P : ℝ) * d₀) * ∑ u, ∑ v, (A u v : ℝ) * d (y u) (y v) ^ 2 ≤ η)
    (F : Z → ℝ) (hF : Lip1 d F) :
    1 / (P : ℝ) ^ 2 * ∑ u, ∑ v, (F (y u) - F (y v)) ^ 2 ≤ Ce * (d₀ / de * η) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hde' : (0 : ℝ) < de := by exact_mod_cast hde
  have hd₀' : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
  have h1 := hpoinc (fun u => F (y u))
  have h2 : ∑ u, ∑ v, (Ae u v : ℝ) * (F (y u) - F (y v)) ^ 2 ≤
      ∑ u, ∑ v, (A u v : ℝ) * d (y u) (y v) ^ 2 := by
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    have hab := abs_le.mp (hF (y u) (y v))
    have hsq : (F (y u) - F (y v)) ^ 2 ≤ d (y u) (y v) ^ 2 := sq_le_sq' hab.1 hab.2
    have hc : (Ae u v : ℝ) ≤ A u v := by exact_mod_cast hle u v
    exact mul_le_mul hc hsq (sq_nonneg _) (by positivity)
  have h3 : 1 / ((P : ℝ) * de) * ∑ u, ∑ v, (A u v : ℝ) * d (y u) (y v) ^ 2 =
      d₀ / de * (1 / ((P : ℝ) * d₀) * ∑ u, ∑ v, (A u v : ℝ) * d (y u) (y v) ^ 2) := by
    field_simp
  calc 1 / (P : ℝ) ^ 2 * ∑ u, ∑ v, (F (y u) - F (y v)) ^ 2
      ≤ Ce * (1 / ((P : ℝ) * de) * ∑ u, ∑ v, (Ae u v : ℝ) * (F (y u) - F (y v)) ^ 2) := h1
    _ ≤ Ce * (1 / ((P : ℝ) * de) * ∑ u, ∑ v, (A u v : ℝ) * d (y u) (y v) ^ 2) := by gcongr
    _ = Ce * (d₀ / de * (1 / ((P : ℝ) * d₀) * ∑ u, ∑ v, (A u v : ℝ) * d (y u) (y v) ^ 2)) := by
        rw [h3]
    _ ≤ Ce * (d₀ / de * η) := by gcongr

/-- **Short edges** ((8.2), squared): `S² ≤ D² b² · (P D) · (P d₀ η / 2)` when the arcs of `G`
are among those of `A` and `(1/(P d₀)) ∑ A d² ≤ η`. -/
theorem short_edges (G : MGraph V E) (w : E → ℕ) (D b : ℕ) (hw : ∀ e, w e ≤ D * b)
    (hG : G.MaxDegLE D) (ι : V → Fin P) (hVP : Fintype.card V ≤ P) (dd : Fin P → Fin P → ℝ)
    (hdn : ∀ u v, 0 ≤ dd u v) (hds : ∀ u v, dd u v = dd v u) (A : Fin P → Fin P → ℕ)
    (hle : ∀ u v, arcG G ι u v ≤ A u v) (d₀ : ℕ) (η : ℝ)
    (hE : 1 / ((P : ℝ) * d₀) * ∑ u, ∑ v, (A u v : ℝ) * dd u v ^ 2 ≤ η) (hP : 0 < P)
    (hd₀ : 0 < d₀) :
    (∑ e, (w e : ℝ) * dd (ι (G.src e)) (ι (G.tgt e))) ^ 2 ≤
      (D : ℝ) ^ 2 * b ^ 2 * ((P * D) * (P * d₀ * η / 2)) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hd₀' : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
  obtain ⟨dE, hdE⟩ : ∃ dE : E → ℝ, ∀ e, dE e = dd (ι (G.src e)) (ι (G.tgt e)) := ⟨_, fun e => rfl⟩
  simp only [← hdE]
  have hdE0 : ∀ e, 0 ≤ dE e := fun e => by rw [hdE]; exact hdn _ _
  have hS : ∑ e, (w e : ℝ) * dE e ≤ ((D : ℝ) * b) * ∑ e, dE e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw e) (hdE0 e)
  have hS0 : 0 ≤ ∑ e, (w e : ℝ) * dE e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hdE0 e)
  have hCS : (∑ e, dE e) ^ 2 ≤ Fintype.card E * ∑ e, dE e ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := dE)
    simpa using this
  have hsum2 : 2 * ∑ e, dE e ^ 2 ≤ P * d₀ * η := by
    have h1 : ∑ u, ∑ v, (arcG G ι u v : ℝ) * dd u v ^ 2 = 2 * ∑ e, dE e ^ 2 := by
      rw [sum_arcG_mul G ι (fun u v => dd u v ^ 2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hdE e, hds (ι (G.tgt e))]
      ring
    have h2 : ∑ u, ∑ v, (arcG G ι u v : ℝ) * dd u v ^ 2 ≤ ∑ u, ∑ v, (A u v : ℝ) * dd u v ^ 2 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle u v) (sq_nonneg _)
    have h3 : ∑ u, ∑ v, (A u v : ℝ) * dd u v ^ 2 ≤ P * d₀ * η := by
      have h4 := hE
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h4
      linarith
    linarith
  have hEc : (Fintype.card E : ℝ) ≤ P * D := by
    have h1 : (Fintype.card E : ℝ) ≤ Fintype.card V * D := by exact_mod_cast card_edges_le G D hG
    have h2 : (Fintype.card V : ℝ) * D ≤ P * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hVP) (by positivity)
    linarith
  have hsum0 : 0 ≤ ∑ e, dE e ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  calc (∑ e, (w e : ℝ) * dE e) ^ 2 ≤ (((D : ℝ) * b) * ∑ e, dE e) ^ 2 := pow_le_pow_left₀ hS0 hS 2
    _ = (D : ℝ) ^ 2 * b ^ 2 * (∑ e, dE e) ^ 2 := by ring
    _ ≤ (D : ℝ) ^ 2 * b ^ 2 * (Fintype.card E * ∑ e, dE e ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ (D : ℝ) ^ 2 * b ^ 2 * ((P * D) * (P * d₀ * η / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hEc (by linarith) hsum0 (by positivity))
          (by positivity)

end assembly

end NoPortsAux

open NoPortsAux

set_option maxHeartbeats 2000000 in
/-- **Lemma 5.27** (`unb_lem_noports 𝒳`, by definition): if `𝒳` admits no ports, the conclusions
of Lemma 5.25 hold, under the named hypotheses `MetricClass 𝒳`, `ScaleClosed 𝒳`, `HC_T42 𝒳` and
`ExpanderFamily`. -/
theorem noports_placeConcl (𝒳 : Set PricedSpace) (hm : MetricClass 𝒳) (hsc : ScaleClosed 𝒳)
    (hhc : HC_T42 𝒳) (hexp : ExpanderFamily) : ¬ AdmitsPorts 𝒳 → PlaceConcl 𝒳 := by
  intro hnp
  obtain ⟨c, hc, hHC⟩ := hhc hnp
  obtain ⟨de, Ce₀, hde, hfam⟩ := hexp
  intro D
  have hd₀ : 1 ≤ D + de := by omega
  have hd₀' : (0 : ℝ) < ((D + de : ℕ) : ℝ) := by exact_mod_cast hd₀
  have hde' : (0 : ℝ) < (de : ℝ) := by exact_mod_cast hde
  have hLg : 0 < Real.log (((D + de : ℕ) : ℝ) + 1) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = max Ce₀ 0 := ⟨_, rfl⟩
  have hCe0 : 0 ≤ Ce := by rw [hCe]; exact le_max_right _ _
  have hCe₀ : Ce₀ ≤ Ce := by rw [hCe]; exact le_max_left _ _
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (D : ℝ) ^ 3 * ((D + de : ℕ) : ℝ) *
      Real.log (((D + de : ℕ) : ℝ) + 1) / (c * Real.log 2) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 12 * Ce * ((D + de : ℕ) : ℝ) *
      Real.log (((D + de : ℕ) : ℝ) + 1) / (de * c * Real.log 2) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  refine ⟨max (Real.sqrt K₁) K₂, fun b hb => ⟨2, ?_⟩⟩
  intro V E _ _ _ G w hG hw hV2
  -- `P = 2^k`
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.clog 2 (Fintype.card V) := ⟨_, rfl⟩
  have hPdef : pow2Ceil (Fintype.card V) = 2 ^ k := by rw [hk]; rfl
  have hk1 : 1 ≤ k := by rw [hk]; exact Nat.clog_pos (by norm_num) hV2
  have hVP : Fintype.card V ≤ 2 ^ k := by rw [hk]; exact Nat.le_pow_clog (by norm_num) _
  rw [hPdef]
  have h2P : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hPpos : 0 < 2 ^ k := by omega
  have hP' : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hPpos
  have hlogP : 0 < Real.log ((2 ^ k : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 ^ k by omega))
  have hlb : 0 < Real.logb 2 ((2 ^ k : ℕ) : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < 2 ^ k by omega))
  -- the injection of `V` and the augmented multigraph
  let ι : V → Fin (2 ^ k) := fun v => Fin.castLE hVP (Fintype.equivFin V v)
  have hι : Function.Injective ι := fun a b h =>
    (Fintype.equivFin V).injective (Fin.castLE_injective hVP h)
  obtain ⟨Ae, hAes, hAer, hAep⟩ := hfam k hk1
  have hpoinc : ∀ f : Fin (2 ^ k) → ℝ, 1 / ((2 ^ k : ℕ) : ℝ) ^ 2 * ∑ u, ∑ v, (f u - f v) ^ 2 ≤
      Ce * (1 / (((2 ^ k : ℕ) : ℝ) * de) * ∑ u, ∑ v, (Ae u v : ℝ) * (f u - f v) ^ 2) := by
    intro f
    refine le_trans (hAep f) (mul_le_mul_of_nonneg_right hCe₀ (by positivity))
  -- the logarithmic obstruction gives a placement with small energy
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = c * Real.log ((2 ^ k : ℕ) : ℝ) /
      Real.log (((D + de : ℕ) : ℝ) + 1) / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  obtain ⟨X, hX, x, hx⟩ : ∃ X ∈ 𝒳, ∃ x : Fin (2 ^ k) → X.pt,
      β * (1 / (((2 ^ k : ℕ) : ℝ) * ((D + de : ℕ) : ℝ)) *
        ∑ u, ∑ v, (augArcs G ι Ae D u v : ℝ) * X.dist (x u) (x v) ^ 2) <
        1 / (((2 ^ k : ℕ) : ℝ)) ^ 2 * ∑ u, ∑ v, X.dist (x u) (x v) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h := hHC (2 ^ k) (D + de) (augArcs G ι Ae D) β h2P hd₀
      (augArcs_symm G ι Ae D hAes) (augArcs_row G ι hι Ae D de hG hAer) hcon
    have hpos : 0 < c * Real.log ((2 ^ k : ℕ) : ℝ) / Real.log (((D + de : ℕ) : ℝ) + 1) := by
      positivity
    rw [hβ] at h
    linarith
  obtain ⟨Vx, hVx⟩ : ∃ Vx : ℝ, Vx = 1 / (((2 ^ k : ℕ) : ℝ)) ^ 2 *
      ∑ u, ∑ v, X.dist (x u) (x v) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Ex, hEx⟩ : ∃ Ex : ℝ, Ex = 1 / (((2 ^ k : ℕ) : ℝ) * ((D + de : ℕ) : ℝ)) *
      ∑ u, ∑ v, (augArcs G ι Ae D u v : ℝ) * X.dist (x u) (x v) ^ 2 := ⟨_, rfl⟩
  rw [← hVx, ← hEx] at hx
  have hEx0 : 0 ≤ Ex := by rw [hEx]; positivity
  have hVx0 : 0 < Vx := by nlinarith
  -- rescale to `𝔼 d² = 1`
  obtain ⟨Y, hY, φ, hφ⟩ := hsc X hX (1 / Real.sqrt Vx) (by positivity)
  obtain ⟨hY0, hYs, hYt⟩ := hm Y hY
  have hYn : ∀ a b, 0 ≤ Y.dist a b := fun a b => by
    have := hYt a b a; rw [hY0, hYs b a] at this; linarith
  have hsq : ∀ u v, Y.dist (φ (x u)) (φ (x v)) ^ 2 = X.dist (x u) (x v) ^ 2 / Vx := by
    intro u v
    rw [hφ, mul_pow, div_pow, one_pow, Real.sq_sqrt hVx0.le]
    ring
  have hsum2 : ∑ u, ∑ v, Y.dist (φ (x u)) (φ (x v)) ^ 2 =
      (∑ u, ∑ v, X.dist (x u) (x v) ^ 2) / Vx := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => hsq u v
  have hVy : 1 / (((2 ^ k : ℕ) : ℝ)) ^ 2 * ∑ u, ∑ v, Y.dist (φ (x u)) (φ (x v)) ^ 2 = 1 := by
    rw [hsum2, mul_div_assoc', ← hVx, div_self hVx0.ne']
  have hsumA : ∑ u, ∑ v, (augArcs G ι Ae D u v : ℝ) * Y.dist (φ (x u)) (φ (x v)) ^ 2 =
      (∑ u, ∑ v, (augArcs G ι Ae D u v : ℝ) * X.dist (x u) (x v) ^ 2) / Vx := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsq u v]
    ring
  have hEy : 1 / (((2 ^ k : ℕ) : ℝ) * ((D + de : ℕ) : ℝ)) *
      ∑ u, ∑ v, (augArcs G ι Ae D u v : ℝ) * Y.dist (φ (x u)) (φ (x v)) ^ 2 ≤ 1 / β := by
    rw [hsumA, mul_div_assoc', ← hEx, div_le_div_iff₀ hVx0 hβ0]
    linarith
  -- the placement of `V`
  refine ⟨Y, hY, fun v => φ (x (ι v)), ?_, ?_⟩
  · -- (8.2)
    have hS := short_edges G w D b hw hG ι hVP (fun u v => Y.dist (φ (x u)) (φ (x v)))
      (fun u v => hYn _ _) (fun u v => hYs _ _) (augArcs G ι Ae D)
      (fun u v => by unfold augArcs; omega) (D + de) (1 / β) hEy hPpos (by omega)
    have hS0 : 0 ≤ ∑ e, (w e : ℝ) * Y.dist (φ (x (ι (G.src e)))) (φ (x (ι (G.tgt e)))) :=
      Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hYn _ _)
    have hT0 : 0 ≤ max (Real.sqrt K₁) K₂ * (b : ℝ) * ((2 ^ k : ℕ) : ℝ) /
        Real.sqrt (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) := by
      have : 0 ≤ max (Real.sqrt K₁) K₂ := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
      positivity
    refine (sq_le_sq₀ hS0 hT0).mp (le_trans hS ?_)
    have hC : K₁ ≤ (max (Real.sqrt K₁) K₂) ^ 2 := by
      have h1 : Real.sqrt K₁ ≤ max (Real.sqrt K₁) K₂ := le_max_left _ _
      have h2 : Real.sqrt K₁ ^ 2 = K₁ := Real.sq_sqrt hK₁0
      nlinarith [Real.sqrt_nonneg K₁]
    have hlogP' := hlogP.ne'
    have hc' := hc.ne'
    have hLg' := hLg.ne'
    have hlog2' := hlog2.ne'
    have hd₀'' := hd₀'.ne'
    have e1 : (D : ℝ) ^ 2 * (b : ℝ) ^ 2 * ((((2 ^ k : ℕ) : ℝ) * D) *
        (((2 ^ k : ℕ) : ℝ) * ((D + de : ℕ) : ℝ) * (1 / β) / 2)) =
        K₁ * ((b : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) ^ 2 * Real.log 2 / Real.log ((2 ^ k : ℕ) : ℝ)) := by
      rw [hβ, hK₁]
      field_simp
    have e2 : (max (Real.sqrt K₁) K₂ * (b : ℝ) * ((2 ^ k : ℕ) : ℝ) /
        Real.sqrt (Real.logb 2 ((2 ^ k : ℕ) : ℝ))) ^ 2 =
        (max (Real.sqrt K₁) K₂) ^ 2 *
          ((b : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) ^ 2 * Real.log 2 / Real.log ((2 ^ k : ℕ) : ℝ)) := by
      rw [div_pow, Real.sq_sqrt hlb.le, Real.logb]
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  · -- (8.3)
    intro N Al Bl hN hAl hBl
    have hvar := lip_var_of_expander Y.dist (fun u => φ (x u)) hPpos (augArcs G ι Ae D) Ae
      (D + de) de hde hd₀ (fun u v => by unfold augArcs; omega) Ce hCe0 hpoinc (1 / β) hEy
    have hb := list_bound Y.dist hY0 hYs hYt (fun u => φ (x u)) hPpos hVy
      (Ce * (((D + de : ℕ) : ℝ) / de * (1 / β))) hvar (fun i => ι (Al i)) (fun j => ι (Bl j)) hN
      (hι.comp hAl) (hι.comp hBl)
    refine le_trans hb ?_
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hlogP' := hlogP.ne'
    have hc' := hc.ne'
    have hLg' := hLg.ne'
    have hlog2' := hlog2.ne'
    have hde'' := hde'.ne'
    have e3 : 6 * (Ce * (((D + de : ℕ) : ℝ) / de * (1 / β))) * ((2 ^ k : ℕ) : ℝ) / N =
        K₂ * (((2 ^ k : ℕ) : ℝ) / (N * Real.logb 2 ((2 ^ k : ℕ) : ℝ))) := by
      rw [hβ, hK₂, Real.logb]
      field_simp
      ring
    rw [e3]
    calc K₂ * (((2 ^ k : ℕ) : ℝ) / (N * Real.logb 2 ((2 ^ k : ℕ) : ℝ)))
        ≤ max (Real.sqrt K₁) K₂ * (((2 ^ k : ℕ) : ℝ) / (N * Real.logb 2 ((2 ^ k : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = max (Real.sqrt K₁) K₂ * ((2 ^ k : ℕ) : ℝ) / (N * Real.logb 2 ((2 ^ k : ℕ) : ℝ)) := by
          ring


end EpRigidity

end
