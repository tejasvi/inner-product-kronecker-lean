import EpRigidity.Proofs.V6.C11CircNetDAG

/-!
# The multigraph of a circuit topology

A circuit with `g` gates of fan-in at most `K`, inputs `Fin n ⊕ κ` (data inputs and parameters)
and `n` outputs has *nodes* (its inputs, the two constants and its gates) and *slots* (the `K` input
slots of each gate and its `n` outputs). Every slot reads a node, its *key*: the source of the slot
(a constant if the gate has fewer than `K` inputs).

The multigraph `circGraph key` has a vertex for every node and a *copy vertex* for every slot.
Slots are ordered by their position `code` (`i + K j` for the slot `i` of gate `j`, `gK + k` for
the output `k`). For every slot `p` there is an edge into the copy vertex of `p`: from the copy
vertex of the previous slot with the same key (`prev`), or from the node of the key if `p` is the
first such slot. For every gate slot there is an edge from its copy vertex to its gate. Thus the
copy vertices of the slots reading a node form a path that starts at the node (this replaces fan-out
by copying).

* `circGraph_maxDeg`: the maximum degree is at most `K + 3`.
* `card_Vx`: the number of vertices is `n + |κ| + (2 + g) + (gK + n)`.
* `circGraph_rk`: if the key of every slot reading a gate `j` has position at least `K (j + 1)`
  (gates read only earlier gates), then the rank `rk` (`0` on inputs and constants, `2K(j+1)` on
  gate `j`, `2 code p + 1` on the copy vertex of `p`) strictly increases along every edge.
-/

open Finset

namespace EpRigidity

namespace C11Circ

/-- Nodes: the inputs (data `inl`, parameters `inr`), the two constants and the gates. -/
abbrev Nd (n : ℕ) (κ : Type) (g : ℕ) : Type := (Fin n ⊕ κ) ⊕ (Bool ⊕ Fin g)

/-- Slots: the `K` input slots of each gate and the `n` outputs. -/
abbrev Sl (n K g : ℕ) : Type := (Fin g × Fin K) ⊕ Fin n

/-- Vertices: a vertex for every node and a copy vertex for every slot. -/
abbrev Vx (n : ℕ) (κ : Type) (K g : ℕ) : Type := Nd n κ g ⊕ Sl n K g

/-- Edges: an edge into the copy vertex of every slot, and an edge from the copy vertex of every
gate slot to its gate. -/
abbrev Ed (n K g : ℕ) : Type := Sl n K g ⊕ (Fin g × Fin K)

variable {n : ℕ} {κ : Type} {K g : ℕ}

/-- The position of a slot: `i + K j` for the slot `i` of gate `j`, `gK + k` for the output `k`. -/
def code : Sl n K g → ℕ
  | .inl q => (finProdFinEquiv q : ℕ)
  | .inr k => g * K + k

theorem code_inl (q : Fin g × Fin K) : code (n := n) (.inl q) = q.2 + K * q.1 := rfl

theorem code_inr (k : Fin n) : code (K := K) (g := g) (.inr k) = g * K + k := rfl

theorem code_inj : Function.Injective (code : Sl n K g → ℕ) := by
  rintro (q | k) (q' | k') h
  · simp only [code] at h
    rw [finProdFinEquiv.injective (Fin.ext h)]
  · exfalso
    have := (finProdFinEquiv q).2
    simp only [code] at h
    omega
  · exfalso
    have := (finProdFinEquiv q').2
    simp only [code] at h
    omega
  · simp only [code] at h
    rw [Fin.ext (by omega : (k : ℕ) = k')]

open Classical in
/-- The previous slot with the same key: the slot of largest position below `p` with the key of
`p`, if there is one. -/
noncomputable def prev (key : Sl n K g → Nd n κ g) (p : Sl n K g) : Option (Sl n K g) :=
  if h : (univ.filter fun q => code q < code p ∧ key q = key p).Nonempty then
    some (Classical.choose (Finset.exists_max_image _ code h))
  else none

theorem prev_some {key : Sl n K g → Nd n κ g} {p q : Sl n K g} (h : prev key p = some q) :
    code q < code p ∧ key q = key p ∧
      ∀ q', code q' < code p → key q' = key p → code q' ≤ code q := by
  classical
  unfold prev at h
  split_ifs at h with hne
  rw [Option.some_inj] at h
  have hspec := Classical.choose_spec (Finset.exists_max_image _ code hne)
  rw [h] at hspec
  obtain ⟨hmem, hmax⟩ := hspec
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact ⟨hmem.1, hmem.2, fun q' h1 h2 => hmax q' (by simp [h1, h2])⟩

theorem prev_none {key : Sl n K g → Nd n κ g} {p : Sl n K g} (h : prev key p = none) :
    ∀ q, code q < code p → key q ≠ key p := by
  classical
  unfold prev at h
  split_ifs at h with hne
  intro q hq hk
  exact hne ⟨q, by simp [hq, hk]⟩

theorem prev_inj_some {key : Sl n K g → Nd n κ g} {p₁ p₂ q : Sl n K g}
    (h₁ : prev key p₁ = some q) (h₂ : prev key p₂ = some q) : p₁ = p₂ := by
  obtain ⟨a₁, b₁, c₁⟩ := prev_some h₁
  obtain ⟨a₂, b₂, c₂⟩ := prev_some h₂
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (code_inj h)) with hlt | hlt
  · have := c₂ p₁ hlt (b₁.symm.trans b₂)
    omega
  · have := c₁ p₂ hlt (b₂.symm.trans b₁)
    omega

theorem prev_inj_none {key : Sl n K g → Nd n κ g} {p₁ p₂ : Sl n K g}
    (h₁ : prev key p₁ = none) (h₂ : prev key p₂ = none) (hk : key p₁ = key p₂) : p₁ = p₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (code_inj h)) with hlt | hlt
  · exact prev_none h₂ p₁ hlt hk
  · exact prev_none h₁ p₂ hlt hk.symm

/-- The multigraph of the copy structure. -/
noncomputable def circGraph (key : Sl n K g → Nd n κ g) : MGraph (Vx n κ K g) (Ed n K g) where
  src e := match e with
    | .inl p => (prev key p).elim (.inl (key p)) .inr
    | .inr q => .inr (.inl q)
  tgt e := match e with
    | .inl p => .inr p
    | .inr q => .inl (.inr (.inr q.1))

section graph

variable (key : Sl n K g → Nd n κ g)

@[simp] theorem circGraph_src_inl (p : Sl n K g) :
    (circGraph key).src (.inl p) = (prev key p).elim (.inl (key p)) .inr := rfl

@[simp] theorem circGraph_src_inr (q : Fin g × Fin K) :
    (circGraph key).src (.inr q) = .inr (.inl q) := rfl

@[simp] theorem circGraph_tgt_inl (p : Sl n K g) : (circGraph key).tgt (.inl p) = .inr p := rfl

@[simp] theorem circGraph_tgt_inr (q : Fin g × Fin K) :
    (circGraph key).tgt (.inr q) = .inl (.inr (.inr q.1)) := rfl

theorem sum_ite_le_one {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (h : ∀ a b, P a → P b → a = b) : ∑ a, (if P a then 1 else 0 : ℕ) ≤ 1 := by
  rw [← Finset.card_filter]
  exact Finset.card_le_one.2 fun a ha b hb => h a b (by simpa using ha) (by simpa using hb)

/-- The maximum degree of the copy structure is at most `K + 3`. -/
theorem circGraph_maxDeg [DecidableEq κ] : (circGraph key).MaxDegLE (K + 3) := by
  intro v
  unfold MGraph.degree
  have hsplit : ∀ f : Ed n K g → ℕ, ∑ e, f e = ∑ p : Sl n K g, f (.inl p) +
      ∑ q : Fin g × Fin K, f (.inr q) := fun f => Fintype.sum_sum_type f
  rw [Finset.card_filter, Finset.card_filter, hsplit, hsplit]
  rcases v with u | q₀
  · -- a node: at most one edge leaves it, and at most `K` edges enter a gate
    have h1 : ∑ p : Sl n K g, (if (circGraph key).src (.inl p) = .inl u then 1 else 0 : ℕ) ≤ 1 := by
      apply sum_ite_le_one
      intro p₁ p₂ hp₁ hp₂
      simp only [circGraph_src_inl] at hp₁ hp₂
      cases h₁ : prev key p₁ with
      | some a => rw [h₁] at hp₁; simp at hp₁
      | none =>
        cases h₂ : prev key p₂ with
        | some b => rw [h₂] at hp₂; simp at hp₂
        | none =>
          rw [h₁] at hp₁
          rw [h₂] at hp₂
          simp only [Option.elim, Sum.inl.injEq] at hp₁ hp₂
          exact prev_inj_none h₁ h₂ (hp₁.trans hp₂.symm)
    have h2 : ∑ q : Fin g × Fin K,
        (if (circGraph key).src (.inr q) = .inl u then 1 else 0 : ℕ) = 0 := by simp
    have h3 : ∑ p : Sl n K g, (if (circGraph key).tgt (.inl p) = .inl u then 1 else 0 : ℕ) = 0 := by
      simp
    have h4 : ∑ q : Fin g × Fin K,
        (if (circGraph key).tgt (.inr q) = .inl u then 1 else 0 : ℕ) ≤ K := by
      rcases u with i | b | j
      · simp
      · simp
      · simp only [circGraph_tgt_inr, Sum.inl.injEq, Sum.inr.injEq]
        refine le_of_eq ?_
        calc ∑ q : Fin g × Fin K, (if q.1 = j then 1 else 0 : ℕ)
            = ∑ a : Fin g, ∑ _b : Fin K, (if a = j then 1 else 0 : ℕ) := Fintype.sum_prod_type _
          _ = ∑ a : Fin g, (if a = j then K else 0 : ℕ) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              split_ifs <;> simp
          _ = K := by simp
    omega
  · -- a copy vertex: one edge enters it, at most two edges leave it
    have h1 : ∑ p : Sl n K g, (if (circGraph key).src (.inl p) = .inr q₀ then 1 else 0 : ℕ) ≤ 1 := by
      apply sum_ite_le_one
      intro p₁ p₂ hp₁ hp₂
      simp only [circGraph_src_inl] at hp₁ hp₂
      cases h₁ : prev key p₁ with
      | none => rw [h₁] at hp₁; simp at hp₁
      | some a =>
        cases h₂ : prev key p₂ with
        | none => rw [h₂] at hp₂; simp at hp₂
        | some b =>
          rw [h₁] at hp₁
          rw [h₂] at hp₂
          simp only [Option.elim, Sum.inr.injEq] at hp₁ hp₂
          subst hp₁
          subst hp₂
          exact prev_inj_some h₁ h₂
    have h2 : ∑ q : Fin g × Fin K,
        (if (circGraph key).src (.inr q) = .inr q₀ then 1 else 0 : ℕ) ≤ 1 := by
      apply sum_ite_le_one
      intro a b ha hb
      simp only [circGraph_src_inr, Sum.inr.injEq] at ha hb
      exact Sum.inl_injective (ha.trans hb.symm)
    have h3 : ∑ p : Sl n K g, (if (circGraph key).tgt (.inl p) = .inr q₀ then 1 else 0 : ℕ) ≤ 1 := by
      apply sum_ite_le_one
      intro a b ha hb
      simp only [circGraph_tgt_inl, Sum.inr.injEq] at ha hb
      exact ha.trans hb.symm
    have h4 : ∑ q : Fin g × Fin K,
        (if (circGraph key).tgt (.inr q) = .inr q₀ then 1 else 0 : ℕ) = 0 := by simp
    omega

/-- The number of vertices. -/
theorem card_Vx [Fintype κ] :
    Fintype.card (Vx n κ K g) = n + Fintype.card κ + (2 + g) + (g * K + n) := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]

/-- The rank: `0` on inputs and constants, `2K(j+1)` on gate `j`, `2 code p + 1` on the copy
vertex of the slot `p`. -/
def rk : Vx n κ K g → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr (.inl _)) => 0
  | .inl (.inr (.inr j)) => 2 * (K * ((j : ℕ) + 1))
  | .inr p => 2 * code p + 1

/-- The rank increases along every edge if a slot reading gate `j` has position at least
`K (j + 1)`. -/
theorem circGraph_rk
    (hkey : ∀ p (j : Fin g), key p = .inr (.inr j) → K * ((j : ℕ) + 1) ≤ code p)
    (e : Ed n K g) : rk ((circGraph key).src e) < rk ((circGraph key).tgt e) := by
  rcases e with p | q
  · simp only [circGraph_src_inl, circGraph_tgt_inl]
    cases hp : prev key p with
    | some q =>
      have := (prev_some hp).1
      simp only [Option.elim, rk]
      omega
    | none =>
      simp only [Option.elim]
      generalize hk : key p = u
      rcases u with i | b | j
      · simp [rk]
      · simp [rk]
      · have := hkey p j hk
        simp only [rk]
        omega
  · simp only [circGraph_src_inr, circGraph_tgt_inr, rk, code_inl]
    have h1 : K * ((q.1 : ℕ) + 1) = K * q.1 + K := by ring
    have h2 := q.2.isLt
    omega

end graph

end C11Circ

end EpRigidity
