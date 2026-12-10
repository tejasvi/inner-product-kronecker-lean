import EpRigidity.Defs.Networks

/-!
# Functional networks on acyclic multigraphs

Let `G` be a multigraph whose edges `e` are oriented from `src e` to `tgt e`, with input terminals
`a_j` (external bits `inl j`) and output terminals `t_k` (external bits `inr k`). A *value
function* `F v σ x` of a vertex `v` computes a bit from the bits `σ e` on the edges entering `v` and
the input bits `x_j` at `v`. The *functional network* `funNet G a t F` has one-bit edges and at
each vertex `v` the `0/1` table of the condition: every edge leaving `v`, and every output bit at
`v`, carries the value `F v σ x`.

* `funNet_contract`: suppose that a rank `rk` strictly increases along every edge, and that
  `W : V → Bool` solves `W v = F v (W ∘ src) x` for every vertex, where `x` are the input bits.
  Then the contraction at the external assignment `β` is `1` if `β (inr k) = W (t k)` for every
  `k`, and `0` otherwise. Indeed, by induction on the rank of `src e`, every edge labelling
  satisfying all vertex conditions carries `W (src e)` on each edge `e`; this labelling satisfies
  the conditions exactly when the output bits are the values `W (t k)`.
-/

open Finset

namespace EpRigidity

namespace C11Circ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

open Classical in
/-- The functional network with value functions `F`: the table of `v` is `1` if every edge leaving
`v` and every output bit at `v` carries `F v σ x`, where `σ` are the bits on the edges at `v` and
`x` the input bits at `v`, and `0` otherwise. -/
noncomputable def funNet (G : MGraph V E) {n : ℕ} (a t : Fin n → V)
    (F : V → (E → Bool) → (Fin n → Bool) → Bool) :
    Network G (fun _ => 1) (Fin n ⊕ Fin n) (Sum.elim a t) where
  table v σl βl :=
    if (∀ e : {e : E // G.Incident v e}, G.src e.1 = v →
          σl e 0 = F v (fun e => if h : G.Incident v e then σl ⟨e, h⟩ 0 else false)
            (fun j => if h : a j = v then βl ⟨Sum.inl j, h⟩ else false)) ∧
        (∀ (k : Fin n) (h : t k = v), βl ⟨Sum.inr k, h⟩ =
          F v (fun e => if h : G.Incident v e then σl ⟨e, h⟩ 0 else false)
            (fun j => if h : a j = v then βl ⟨Sum.inl j, h⟩ else false))
    then 1 else 0

/-- **Contraction of a functional network.** If a rank increases along every edge, every value
function depends only on the edges entering its vertex and the input bits there, and `W` is a
solution of the value equations for the input bits of `β`, then the contraction at `β` is the
indicator that every output bit `β (inr k)` equals `W (t k)`. -/
theorem funNet_contract (G : MGraph V E) {n : ℕ} (a t : Fin n → V)
    (F : V → (E → Bool) → (Fin n → Bool) → Bool) (rk : V → ℕ)
    (hrk : ∀ e, rk (G.src e) < rk (G.tgt e))
    (hloc : ∀ v (σ₁ σ₂ : E → Bool) (x₁ x₂ : Fin n → Bool), (∀ e, G.tgt e = v → σ₁ e = σ₂ e) →
      (∀ j, a j = v → x₁ j = x₂ j) → F v σ₁ x₁ = F v σ₂ x₂)
    (β : Fin n ⊕ Fin n → Bool) (W : V → Bool)
    (hW : ∀ v, F v (fun e => W (G.src e)) (fun j => β (Sum.inl j)) = W v) :
    (funNet G a t F).contract β = if ∀ k, β (Sum.inr k) = W (t k) then 1 else 0 := by
  classical
  set x : Fin n → Bool := fun j => β (Sum.inl j) with hx
  -- the condition at `v` for the edge labelling `σ`
  let P : ((e : E) → Fin 1 → Bool) → V → Prop := fun σ v =>
    (∀ e, G.src e = v → σ e 0 = F v (fun e => σ e 0) x) ∧
      (∀ k, t k = v → β (Sum.inr k) = F v (fun e => σ e 0) x)
  have htable : ∀ (σ : (e : E) → Fin 1 → Bool) v,
      (funNet G a t F).table v (fun e => σ e.1) (fun l => β l.1) = if P σ v then 1 else 0 := by
    intro σ v
    have hF : F v (fun e => if h : G.Incident v e then σ e 0 else false)
        (fun j => if h : a j = v then β (Sum.inl j) else false) = F v (fun e => σ e 0) x := by
      apply hloc
      · intro e he
        simp [MGraph.Incident, he]
      · intro j hj
        simp [hj, hx]
    simp only [funNet]
    rw [hF]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e he => h1 ⟨e, Or.inl he⟩ he, fun k hk => h2 k hk⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun e he => h1 e.1 he, fun k hk => h2 k hk⟩
  have hP : ∀ σ : (e : E) → Fin 1 → Bool, (∀ v, P σ v) ↔
      (σ = fun e _ => W (G.src e)) ∧ ∀ k, β (Sum.inr k) = W (t k) := by
    intro σ
    constructor
    · intro h
      have hσ : ∀ e, σ e 0 = W (G.src e) := by
        intro e
        induction hm : rk (G.src e) using Nat.strong_induction_on generalizing e with
        | _ m ih =>
          rw [(h (G.src e)).1 e rfl, ← hW]
          apply hloc
          · intro e' he'
            exact ih (rk (G.src e')) (by rw [← hm, ← he']; exact hrk e') e' rfl
          · intro j _
            rfl
      have hσW : (fun e => σ e 0) = fun e => W (G.src e) := funext hσ
      refine ⟨funext fun e => funext fun i => ?_, fun k => ?_⟩
      · rw [Subsingleton.elim i 0]
        exact hσ e
      · rw [(h (t k)).2 k rfl, hσW, hW]
    · rintro ⟨rfl, hk⟩ v
      refine ⟨fun e he => ?_, fun k hk' => ?_⟩
      · simp only
        rw [hW, he]
      · simp only
        rw [hW, ← hk', hk]
  unfold Network.contract
  simp_rw [htable]
  rw [Finset.sum_congr rfl fun σ _ => Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies, hP, ite_and]
  rw [Fintype.sum_ite_eq']

end C11Circ

end EpRigidity
