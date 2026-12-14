import EpRigidity.Defs.WPWitness

/-!
# Hypotheses for the wire lower bounds against gates of large fan-in

Every result taken from a preprint, and every statement about the Turing-machine and word models,
which are not formalized, is a named `Prop`; final theorems take these `Prop`s as explicit
arguments. `[Ant26]` is the cited counting algorithm for networks. Logarithms are to base two.

* `wp_hyp_ant26_B`, `wp_hyp_ant26_Ab`, `wp_hyp_ant26_lemma8`: [Ant26, Theorem B, Theorem A(b),
  Lemma 8]. The bounds of [Ant26, Theorem A(a)] on `e_ℓ` follow from the recursions and are
  proved (`wp_ant26_Aa_bounds`).
* `wp_hyp_network_tau`, `wp_hyp_anet`: the operation counts of the network of a circuit-CSP and of
  the network algorithm.
* `wp_hyp_construction`: the properties of the decoders `Dec_n` and of the language `H` of the
  witness-language construction.
* `wp_hyp_framework`: the nondeterministic machine of the witness-circuit framework and
  `H ∉ NTIME(2^{n/2})`.
* `wp_hyp_csp_len`: the length of the description of a circuit-CSP.
* `wp_hyp_test_iii`: the construction time of the test circuits.
* `wp_hyp_runA`: the simulation of the word model by multitape Turing machines, with the
  exponent `κ`.
-/

open Real Filter

namespace EpRigidity

namespace WP

/-- **[Ant26, Theorem B], with the choice of `x₀`.** There are pieces with parameters
`(1/√2, c_B)` for an absolute constant `c_B` ([Ant26, Definition 7]; pieces are not formalized and
`Pieces ρ c` is an opaque predicate), and `x₀` is an integer with `x₀ ≥ 18` and
`2^{x₀} ≥ c_B + 5`. The paper takes the least such `x₀`.

This hypothesis is nearly vacuous. The predicate `Pieces` occurs in no other definition, and the
statements quantify over it, so the hypothesis holds for the predicate that is always true (with
`c_B = 0`) and every `x₀ ≥ 18`. In the formal statements it therefore amounts to the numerical
premise `x₀ ≥ 18`. The content of [Ant26, Theorem B] enters only through `wp_hyp_ant26_Ab`, which
states [Ant26, Theorem A(b)] for the pieces of Theorem B (`ρ = 1/√2`, with the constant `C₀`). -/
def wp_hyp_ant26_B (Pieces : ℝ → ℝ → Prop) (x₀ : ℕ) : Prop :=
  ∃ cB : ℝ, Pieces rho cB ∧ 18 ≤ x₀ ∧ cB + 5 ≤ 2 ^ x₀

/-- **[Ant26, Theorem A(b)], for the pieces of Theorem B and `x₀`.** One deterministic algorithm,
given `ℓ ≥ 0`, `λ, B ≥ 1` and query access to tables with `|W_w| < 2^B`, outputs the value of the
`(K_ℓ, λ)`-clique within `2^{e_ℓ K_ℓ² λ} (K_ℓ (λ + B))^{C₀ K_ℓ²}` operations; `C₀` depends only on
`c_B`. -/
def wp_hyp_ant26_Ab (x₀ : ℕ) (M : CostModel) (C₀ : ℝ) : Prop :=
  ∀ ℓ lam B : ℕ, 1 ≤ lam → 1 ≤ B →
    M.clique ℓ lam B ≤ cliqueBound C₀ (levelE x₀ ℓ) (levelK x₀ ℓ) lam B

/-- **[Ant26, Lemma 8], case (i).** Let `K = K_ℓ`, `g = 3K⁸` and `ζ = 1/(2K)`, and take a network
on `[g]` with parameters `P, B, τ` and total `U`. Put `Λ = ⌈(U + gP/K)/K²⌉` and
`B' = ⌈2gP/K⌉ + g²B`. If the clique algorithm uses at most `T` operations on the `(K, Λ)`-cliques
with `|W_w| < 2^{B'}`, then the procedure, which calls that algorithm, computes the value of the
network within `(K^g + T 2^{2gP/K} τ)(g(P + B))^{C₁}` operations; `C₁` is an absolute constant.
Here the clique algorithm is that of Theorem A(b) for level `ℓ`. The premise is only this operation
bound: that the algorithm outputs the values of the cliques is part of [Ant26, Theorem A(b)], so
this hypothesis follows from [Ant26, Lemma 8] and [Ant26, Theorem A(b)] together. -/
def wp_hyp_ant26_lemma8 (x₀ : ℕ) (M : CostModel) (C₁ : ℝ) : Prop :=
  ∀ (ℓ : ℕ) (N : Network (netG (levelK x₀ ℓ))) (P B τ : ℕ) (T : ℝ), M.IsNet N P B τ →
    M.clique ℓ (cliqueLen (levelK x₀ ℓ) (netG (levelK x₀ ℓ)) P N.total)
        (cliqueBits (levelK x₀ ℓ) (netG (levelK x₀ ℓ)) P B) ≤ T →
      M.netOps ℓ N ≤ lemma8Bound C₁ (levelK x₀ ℓ) (netG (levelK x₀ ℓ)) P B τ T ∧
        M.netOut ℓ N = N.value

/-- **The network of a circuit-CSP, the algorithmic condition.** For `g ≥ 2` and `σ(Φ) ≥ 1`, after
a preparation in time polynomial in `|Φ| + g`, a value of `W_a` is computed by one lookup in the
truth table of each constraint of cluster `a` and one comparison for each test inside it, and a
value of `Ψ_{a,b}` or `f_{a,b}` by `c_{a,b}` comparisons; so condition (iii) of
[Ant26, Definition 2] holds with `τ = A_τ |Φ|` for an absolute constant `A_τ`. -/
def wp_hyp_network_tau (M : CostModel) (Aτ : ℕ) : Prop :=
  ∀ (g : ℕ) (Φ : CircuitCSP), 2 ≤ g → 1 ≤ Φ.sigma → M.evalOK (Φ.netOf g) (Aτ * M.len Φ)

/-- **The network algorithm.** For `σ(Φ) ≥ 1`, the algorithm of level `ℓ` puts `K = K_ℓ` and
`g = 3K⁸`, builds `𝒩_g(Φ)`, computes its value `Z` by the procedure of [Ant26, Lemma 8] in case (i)
with the clique algorithm of level `ℓ`, and outputs `2^{n'} Z`; the steps other than the procedure
take at most `(|Φ| + g)^k` operations. -/
def wp_hyp_anet (x₀ : ℕ) (M : CostModel) (k : ℕ) : Prop :=
  ∀ (ℓ : ℕ) (Φ : CircuitCSP), 1 ≤ Φ.sigma →
    M.anet ℓ Φ ≤ ((M.len Φ : ℝ) + netG (levelK x₀ ℓ)) ^ k +
        M.netOps ℓ (Φ.netOf (netG (levelK x₀ ℓ))) ∧
      M.anetOut ℓ Φ = 2 ^ Φ.numFree * M.netOut ℓ (Φ.netOf (netG (levelK x₀ ℓ)))

/-- **The witness-language construction** (Lemma 8.6: Žák's hierarchy theorem, the
local reduction of Jahanjou, Miles and Viola, and the decoder). There are a unary language
`H ∈ NTIME(2^n) \ NTIME(2^{n/2})` and an integer `d ≥ 1` such that for every large `n` there are
`q(n) = n + O(log n)` and a circuit `Dec_n` with `q(n)` inputs and `O(n)` gates of fan-in two,
computable from `1^n` in polynomial time, whose outputs on `i ∈ {0,1}^{q(n)}` are three labels
`v_j(i) ∈ {0,1}^{dn}` and three bits `b_j(i)`; and the `3`-CNF `ψ_n` with the clauses
`λ_1(i) ∨ λ_2(i) ∨ λ_3(i)` is satisfiable if and only if `1^n ∈ H`. Here `H` and `Dec_n` are the
data `W.H` and `W.dec n`, and "large" means `n ≥ n₀`. What is used: `d ≥ 1`, and for `n ≥ n₀`,
`q(n) ≤ n + c log n`, `Dec_n` has at most `c n` gates, each of fan-in at most two (constant nodes
are allowed but not needed), and `ψ_n` is satisfiable exactly when `1^n ∈ H`. The class of `H`
enters through `wp_hyp_framework`, the construction time through `wp_hyp_test_iii`. -/
def wp_hyp_construction (W : WPData) : Prop :=
  1 ≤ W.d ∧ ∃ c : ℕ, ∀ n, W.n₀ ≤ n →
    W.q n ≤ n + c * Nat.log 2 n ∧ (W.dec n).circ.m ≤ c * n ∧ (W.dec n).circ.FaninLE 2 ∧
      (W.H n ↔ ∃ a, (W.dec n).PsiSat a)

/-- **The length of `Φ_F`** (Lemma 8.5 (iv), first half):
`|Φ_F| ≤ (q + w)^{O(1)} ∑_v 2^{d_v + 1}`. The factor `1 + ∑_v` and the shift `q + w + 2` cover
circuits without gates, for which the sum is empty. -/
def wp_hyp_csp_len (M : CostModel) : Prop :=
  ∃ c : ℕ, ∀ (q : ℕ) (F : Circuit q),
    M.len F.csp ≤ (q + F.wires + 2) ^ c * (1 + ∑ i, 2 ^ ((F.gate i).arity + 1))

/-- **The construction time of the test circuits** (Lemma 8.8 (iii)). There is an integer
`k₀ ≥ 1` such that for large `n`, checking the description of a circuit `E` on `dn` inputs, of
length `m_E = desc E`, and computing `D_n^E` from `1^n` and the description take at most
`(n + m_E)^{k₀}` steps of a multitape Turing machine; when the output of `D_n^E` is a constant, this
includes the direct answer. -/
def wp_hyp_test_iii (W : WPData) : Prop :=
  ∃ k₀ : ℕ, ∀ᶠ n in atTop, ∀ E : Circuit (W.d * n),
    W.stepsTest n E ≤ ((n : ℝ) + desc E) ^ k₀

/-- **The machine `𝒜`, simulated with the exponent `κ`.** Every algorithm in the word model that
performs `T` operations on an input of length at most `T` is simulated by a deterministic
multitape Turing machine within `T^κ` steps, for all large `T`. The machine `𝒜` on `(ℓ, D)`, for
a circuit `D` whose output is not a constant, builds `Φ_D`, in time polynomial in `|Φ_D|`
(Lemma 8.5 (iv), second half), simulates the network algorithm of level `ℓ` on `Φ_D`, and
reports that `D` is unsatisfiable exactly when its output is `0`. So its number of steps is at
most `max(T₀, |Φ_D|^c + T)^κ`, where `T` is the number of operations of the network algorithm and
`T₀ ≥ 1` is the threshold from which the simulation bound holds. -/
def wp_hyp_runA (M : CostModel) (W : WPData) (κ : ℝ) : Prop :=
  ∃ (c : ℕ) (T₀ : ℝ), 1 ≤ T₀ ∧ ∀ (ℓ k : ℕ) (D : Circuit k),
    W.stepsRun ℓ D ≤ (max T₀ ((M.len D.csp : ℝ) ^ c + M.anet ℓ D.csp)) ^ κ

/-- **The witness-circuit framework, the nondeterministic step** (proof of Lemma 8.9).
The nondeterministic multitape Turing machine `𝓜` rejects the inputs that are not of the form `1^n`.
On `1^n` it guesses `ℓ ≤ n` and a string of at most `2^{n/4}` bits; then, for at most `2^{0.49n}`
steps, it checks that the string describes a circuit `E` on `dn` inputs, computes `D_n^E` and runs
`𝒜` on `(ℓ, D_n^E)`; it accepts if this finishes within the `2^{0.49n}` steps and `𝒜` reports that
`D_n^E` is unsatisfiable. Here `𝒜` is the machine of the proof of Theorem 8.1: on `(ℓ, D)` it
answers directly if the output of `D` is a constant (these steps are counted in `stepsTest`), and
otherwise reports that `D` is unsatisfiable exactly when the network algorithm of level `ℓ` outputs
`0` on `Φ_D` (`CostModel.ReportsUnsat`). The machine `𝓜` runs in time `O(2^{n/2})`, so, as
`H ∉ NTIME(2^{n/2})` (Lemma 8.6), it does not decide `H` on all large inputs, even with
a finite table for the short ones: it is not true that for every large `n`, `1^n ∈ H` exactly when
`𝓜` accepts `1^n`. -/
def wp_hyp_framework (M : CostModel) (W : WPData) : Prop :=
  ¬ ∀ᶠ n in atTop, (W.H n ↔ ∃ ℓ ≤ n, ∃ E : Circuit (W.d * n),
      (desc E : ℝ) ≤ 2 ^ ((n : ℝ) / 4) ∧
        W.stepsTest n E + W.stepsA ℓ (W.test n E) ≤ 2 ^ (0.49 * (n : ℝ)) ∧
        M.ReportsUnsat ℓ (W.test n E))

end WP

end EpRigidity
