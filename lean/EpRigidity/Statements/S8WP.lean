import EpRigidity.HypothesesV6WP

/-!
# Statements: wire lower bounds against gates of large fan-in

One `Prop` for each numbered claim, in terms of the definitions of `EpRigidity.Defs.WPModel` and
`EpRigidity.Defs.WPWitness` and the hypotheses of `EpRigidity.HypothesesV6WP`. Logarithms are to
base two.

* `wp_circuit_gates_le_wires`: `|F| ≤ w(F)`.
* `wp_eq_desc`: a circuit with fan-in at most `φ` has a description of `2^{φ + O(log(N + w))}` bits.
* `wp_normalize`: normalizing preserves the function and does not increase the number of wires or
  the fan-in.
* `wp_lem_csp`: the circuit-CSP `Φ_F` of a circuit `F` with fan-in at most `φ` has
  `#Φ_F = |{x : F(x) = 1}|`, `σ(Φ_F) = w + |F| + 1 ≤ 2w + 1` and `r(Φ_F) ≤ φ + 1`.
* `wp_ant26_Aa_bounds`: `½ ρ^ℓ ≤ e_ℓ ≤ 0.85 ρ^ℓ` ([Ant26, Theorem A(a)]).
* `wp_eq_levels`: the bounds on the levels `K_ℓ` and `e_ℓ`.
* `wp_lem_network`: for `σ(Φ) ≥ 1` and `g ≥ 2`, every constraint is placed, every cluster holds
  fewer than `⌈σ/g⌉ + r` occurrences, `𝒩_g(Φ)` satisfies the conditions of a network with
  `P = 2(⌈σ/g⌉ + r)` and `B = 1`, its total is below `2σ`, `gP ≤ 2(σ + g + gr)`, and
  `#Φ = 2^{n'} Z`.
* `wp_anet_correct`: the network algorithm outputs `#Φ`.
* `wp_prop_cost`: the network algorithm of level `ℓ` performs at most `2^𝓔` operations,
  `𝓔 = 2eσ + 6σ/K + 18K⁷r + A(K⁸ log K + K² log(σ + K) + log |Φ|)`.
* `wp_lem_test_i`, `wp_lem_test_ii`: the test circuits `D_n^E` detect the clauses of `ψ_n` that the
  assignment `x_v = E(v)` falsifies, and have at most `3w(E) + βn` wires and fan-in at most
  `max{2, φ}`.
* `wp_lem_framework`: the witness-circuit framework.
* `wp_thm_main`: parts (a) and (b) of the main theorem.
-/

open Real Filter

namespace EpRigidity

namespace WP

/-- **After Definition 8.3.** Every gate has fan-in at least one, so `|F| ≤ w(F)`. -/
def wp_circuit_gates_le_wires : Prop :=
  ∀ (q : ℕ) (F : Circuit q), F.m ≤ F.wires

/-- **The display after Definition 8.3.** A circuit `E` with `N` inputs, `w` wires and fan-in at
most `φ` is described by the predecessor lists and the truth tables of its gates in
`desc E = ∑_v (2^{d_v} + d_v ⌈log(N + w + 1)⌉) + 5⌈log(N + w + 1)⌉ + 1` bits (`desc`), and
`desc E ≤ 2^{φ + 5 log(N + w + 2)}`, which is `2^{φ + O(log(N + w))}`; the shift `+2` covers
`w = 0`. -/
def wp_eq_desc : Prop :=
  ∀ (N : ℕ) (E : Circuit N) (φ : ℕ), E.FaninLE φ →
    (desc E : ℝ) ≤ 2 ^ ((φ : ℝ) + 5 * logb 2 ((N : ℝ) + E.wires + 2))

/-- **Normalizing** (after Definition 8.3). Normalizing a construction circuit `R` with
output node `out` (`RawCircuit.normalize`) gives a result that computes the same function, has no
more wires and no larger fan-in, and either its output is a constant or it has no constant nodes and
distinct predecessors at every gate. The last claim holds by the type of the result: the constant
`b`, or a `Circuit`. -/
def wp_normalize : Prop :=
  ∀ (q : ℕ) (R : RawCircuit q) (out : Fin (q + R.m)),
    (∀ b, R.normalize out = .inl b → ∀ x, R.valN x out = b) ∧
      ∀ F : Circuit q, R.normalize out = .inr F →
        (∀ x, F.eval x = R.valN x out) ∧ F.wires ≤ R.wires ∧ ∀ φ, R.FaninLE φ → F.FaninLE φ

/-- **Lemma 8.5 (i)–(iii).** Let `F` be a circuit (normalized, with an output that is not a
constant) with `q` inputs, `w` wires and fan-in at most `φ`. Then (i) `#Φ_F = |{x : F(x) = 1}|`;
(ii) `σ(Φ_F) = w + |F| + 1 ≤ 2w + 1`; (iii) `r(Φ_F) ≤ φ + 1` (the variables of each constraint
are distinct by the definition of a constraint). -/
def wp_lem_csp : Prop :=
  ∀ (q : ℕ) (F : Circuit q) (φ : ℕ), F.FaninLE φ →
    F.csp.numSat = Nat.card {x : Fin q → Bool // F.eval x = true} ∧
      F.csp.sigma = F.wires + F.m + 1 ∧ F.csp.sigma ≤ 2 * F.wires + 1 ∧
      F.csp.maxArity ≤ φ + 1

/-- **[Ant26, Theorem A(a)], the bounds on `e_ℓ`.** For `x₀ ≥ 18` and every `ℓ ≥ 0`,
`½ ρ^ℓ ≤ e_ℓ ≤ 0.85 ρ^ℓ`, with `ρ = 1/√2`. Proved from the recursions for `K_ℓ` and `e_ℓ`. -/
def wp_ant26_Aa_bounds : Prop :=
  ∀ x₀ : ℕ, 18 ≤ x₀ → ∀ ℓ : ℕ, rho ^ ℓ / 2 ≤ levelE x₀ ℓ ∧ levelE x₀ ℓ ≤ 0.85 * rho ^ ℓ

/-- **The display after the quoted Theorem B of [Ant26].** For `x₀ ≥ 18` (with
`wp_ant26_Aa_bounds`): for every `ℓ ≥ 0`,
`2^{18} ≤ K₀ ≤ K_ℓ < K_{ℓ+1} ≤ K_ℓ^{10}` and `½ 2^{-ℓ/2} ≤ e_ℓ ≤ min{0.85, C_e/√(log K_ℓ)}`; in
particular `K_ℓ → ∞` and `e_ℓ → 0`; and every `ℓ` with `K_ℓ ≤ N` satisfies `ℓ ≤ log log N`. -/
def wp_eq_levels : Prop :=
  ∀ x₀ : ℕ, 18 ≤ x₀ →
    (∀ ℓ : ℕ, 2 ^ 18 ≤ levelK x₀ 0 ∧ levelK x₀ 0 ≤ levelK x₀ ℓ ∧
      levelK x₀ ℓ < levelK x₀ (ℓ + 1) ∧ levelK x₀ (ℓ + 1) ≤ levelK x₀ ℓ ^ 10 ∧
      1 / 2 * (2 : ℝ) ^ (-(ℓ : ℝ) / 2) ≤ levelE x₀ ℓ ∧
      levelE x₀ ℓ ≤ min 0.85 (Ce x₀ / Real.sqrt (logb 2 (levelK x₀ ℓ)))) ∧
    Tendsto (levelK x₀) atTop atTop ∧ Tendsto (levelE x₀) atTop (nhds 0) ∧
    ∀ ℓ N : ℕ, levelK x₀ ℓ ≤ N → (ℓ : ℝ) ≤ logb 2 (logb 2 N)

/-- **Lemma 8.11**, its combinatorial claims. Let `σ(Φ) ≥ 1` and `g ≥ 2`. Every constraint
is placed and every cluster holds fewer than `⌈σ/g⌉ + r` occurrences; `𝒩_g(Φ)` satisfies the
conditions of [Ant26, Definition 2] other than the algorithmic one, with `P = 2(⌈σ/g⌉ + r)` and
`B = 1`; its total satisfies `U < 2σ`; `gP ≤ 2(σ + g + gr)`; and if `Z` is its value and `n'`
variables occur in no constraint, then `#Φ = 2^{n'} Z`. The algorithmic condition, with
`τ ≤ A_τ |Φ|` after a preparation in time polynomial in `|Φ| + g`, is `wp_hyp_network_tau`. -/
def wp_lem_network : Prop :=
  ∀ (Φ : CircuitCSP) (g : ℕ), 1 ≤ Φ.sigma → 2 ≤ g →
    (∀ j, Φ.clusterOf g j < g) ∧
      (∀ a : ℕ, Fintype.card (Φ.OccIn g a) < Φ.clusterSize g + Φ.maxArity) ∧
      (Φ.netOf g).HasParams (netP g Φ.sigma Φ.maxArity) 1 ∧
      (Φ.netOf g).total < 2 * Φ.sigma ∧
      g * netP g Φ.sigma Φ.maxArity ≤ 2 * (Φ.sigma + g + g * Φ.maxArity) ∧
      (Φ.numSat : ℤ) = 2 ^ Φ.numFree * (Φ.netOf g).value

/-- **Correctness of the network algorithm** (before Proposition 8.12). By Lemma 8.11
and [Ant26, Lemma 8], the network algorithm of every level outputs `#Φ` for every circuit-CSP `Φ`
with `σ(Φ) ≥ 1`. -/
def wp_anet_correct : Prop :=
  ∀ (x₀ : ℕ) (M : CostModel) (C₁ : ℝ) (Aτ k : ℕ), 18 ≤ x₀ → 1 ≤ Aτ →
    wp_hyp_ant26_lemma8 x₀ M C₁ → wp_hyp_network_tau M Aτ → wp_hyp_anet x₀ M k →
    ∀ (ℓ : ℕ) (Φ : CircuitCSP), 1 ≤ Φ.sigma → M.anetOut ℓ Φ = Φ.numSat

/-- **Proposition 8.12.** Under [Ant26, Lemma 8, Theorems A(b) and B] (Theorem B through
`x₀ ≥ 18`; Theorem A(a) is not needed), there is a constant `A ≥ 1` such that, for every `ℓ ≥ 0`
and every circuit-CSP `Φ` with total arity `σ ≥ 1` and maximum arity `r`, the network algorithm of
level `ℓ` performs at most `2^𝓔` operations, where, with `K = K_ℓ` and `e = e_ℓ`,
`𝓔 = 2eσ + 6σ/K + 18K⁷r + A(K⁸ log K + K² log(σ + K) + log |Φ|)`. The constant `A` depends only
on `C₀, C₁, A_τ` and `k`. -/
def wp_prop_cost : Prop :=
  ∀ (x₀ : ℕ) (M : CostModel) (C₀ C₁ : ℝ) (Aτ k : ℕ), 18 ≤ x₀ → 1 ≤ Aτ →
    wp_hyp_ant26_Ab x₀ M C₀ → wp_hyp_ant26_lemma8 x₀ M C₁ → wp_hyp_network_tau M Aτ →
    wp_hyp_anet x₀ M k →
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (ℓ : ℕ) (Φ : CircuitCSP), 1 ≤ Φ.sigma →
      M.anet ℓ Φ ≤ (2 : ℝ) ^ (2 * levelE x₀ ℓ * Φ.sigma + 6 * Φ.sigma / (levelK x₀ ℓ : ℝ) +
        18 * (levelK x₀ ℓ : ℝ) ^ 7 * Φ.maxArity + A *
          ((levelK x₀ ℓ : ℝ) ^ 8 * logb 2 (levelK x₀ ℓ) +
            (levelK x₀ ℓ : ℝ) ^ 2 * logb 2 ((Φ.sigma : ℝ) + levelK x₀ ℓ) +
              logb 2 (M.len Φ)))

/-- **Lemma 8.8 (i).** For every `n` and every circuit `E` on `dn` inputs: `D_n^E(i) = 1`
exactly when clause `i` of `ψ_n` is false under the assignment `x_v = E(v)`, that is, when each of
its literals `λ_j(i)` is false; so `D_n^E` is unsatisfiable exactly when this assignment satisfies
`ψ_n`. When the output of `D_n^E` is the constant `b`, `D_n^E(i)` is `b` for every `i`
(`outVal`). -/
def wp_lem_test_i : Prop :=
  ∀ (W : WPData) (n : ℕ) (E : Circuit (W.d * n)),
    (∀ i, outVal (W.test n E) i = true ↔ ∀ j, ((W.dec n).lit i j).val E.eval = false) ∧
      ((∀ i, outVal (W.test n E) i = false) ↔ (W.dec n).PsiSat E.eval)

/-- **Lemma 8.8 (ii).** Under the construction hypothesis (for the gate bound of `Dec_n`),
there is an integer `β` such that for large `n` and every circuit `E` on `dn` inputs with fan-in at
most `φ`, the test circuit `D_n^E`, when its output is not a constant, has at most `3w(E) + βn`
wires and fan-in at most `max{2, φ}`. It has `q(n)` inputs by its type. -/
def wp_lem_test_ii : Prop :=
  ∀ W : WPData, wp_hyp_construction W → ∃ β : ℕ, ∀ᶠ n in atTop,
    ∀ (E : Circuit (W.d * n)) (φ : ℕ) (D : Circuit (W.q n)), E.FaninLE φ → W.test n E = .inr D →
      D.wires ≤ 3 * E.wires + β * n ∧ D.FaninLE (max 2 φ)

/-- **Lemma 8.9**, for the machine `𝒜` of Theorem 8.1. Suppose that `𝒜` reports
correctly whether a normalized circuit `D` is satisfiable: the network algorithm of level `ℓ`
outputs `0` on `Φ_D` exactly when `D` is unsatisfiable, for every `ℓ` and every `D` (on a constant
output, `𝒜` answers directly). Let `w*, φ* : ℕ → ℕ`, and suppose that for every large `n` there is
`ℓ_n ≤ n` such that every circuit `E` on `dn` inputs with at most `w*(n)` wires and fan-in at most
`φ*(n)` (i) has a description of at most `2^{n/4}` bits and (ii) checking the description of `E`,
computing `D_n^E` and running `𝒜` on `(ℓ_n, D_n^E)` take at most `2^{0.49n}` steps in total. Then,
for infinitely many `n`, no circuit with at most `w*(n)` wires and fan-in at most `φ*(n)` computes
`L` on `{0,1}^{dn}`. Proved from the construction hypothesis, the nondeterministic step
(`wp_hyp_framework`), Lemma 8.8 (i) and the definition of `L`. -/
def wp_lem_framework : Prop :=
  ∀ (M : CostModel) (W : WPData), wp_hyp_construction W → wp_hyp_framework M W →
    (∀ (ℓ k : ℕ) (D : Circuit k), M.anetOut ℓ D.csp = 0 ↔ ∀ x, D.eval x = false) →
    ∀ w φ : ℕ → ℕ,
      (∀ᶠ n in atTop, ∃ ℓ ≤ n, ∀ E : Circuit (W.d * n), E.wires ≤ w n → E.FaninLE (φ n) →
        (desc E : ℝ) ≤ 2 ^ ((n : ℝ) / 4) ∧
          W.stepsTest n E + W.stepsA ℓ (W.test n E) ≤ 2 ^ (0.49 * (n : ℝ))) →
      ∃ᶠ n in atTop, ¬ ∃ E : Circuit (W.d * n), E.wires ≤ w n ∧ E.FaninLE (φ n) ∧
        ∀ x, E.eval x = W.L (W.d * n) x

/-- **Theorem 8.1**, with the results of [Ant26] used (Theorem B, Theorem A(b), Lemma 8), the
properties of the witness-language construction and every statement about the machine models as
explicit premises. The premise for Theorem B, `wp_hyp_ant26_B`, is nearly vacuous: since `Pieces`
occurs nowhere else, it amounts to `x₀ ≥ 18`, and Theorem B enters through `wp_hyp_ant26_Ab`. `L` is the witness language `WPData.L` of Definition 8.7.
(a) There is a constant `c > 0` such that for every `K : ℕ → ℕ` with positive values,
`K(N) → ∞` and `K(N) ≤ N^{1/10}` for `N ≥ 1`, for infinitely many `N` no circuit with at most
`c N √(log K(N))` wires and fan-in at most `N/K(N)⁸` computes `L` on `{0,1}^N`.
(b) For every `C ≥ 1` there is `ε_C > 0` such that, for infinitely many `N`, no circuit with at
most `C N` wires and fan-in at most `ε_C N` computes `L` on `{0,1}^N`. -/
def wp_thm_main : Prop :=
  ∀ (Pieces : ℝ → ℝ → Prop) (x₀ : ℕ) (M : CostModel) (W : WPData) (C₀ C₁ κ : ℝ) (Aτ k : ℕ),
    wp_hyp_ant26_B Pieces x₀ → wp_hyp_ant26_Ab x₀ M C₀ → wp_hyp_ant26_lemma8 x₀ M C₁ →
    1 ≤ Aτ → wp_hyp_network_tau M Aτ → wp_hyp_anet x₀ M k → wp_hyp_construction W →
    wp_hyp_csp_len M → wp_hyp_test_iii W → 1 ≤ κ → wp_hyp_runA M W κ → wp_hyp_framework M W →
    (∃ c : ℝ, 0 < c ∧ ∀ K : ℕ → ℕ, (∀ N, 1 ≤ K N) → Tendsto K atTop atTop →
        (∀ N : ℕ, 1 ≤ N → (K N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10)) →
        ∃ᶠ N in atTop, ¬ ∃ E : Circuit N,
          (E.wires : ℝ) ≤ c * N * Real.sqrt (logb 2 (K N)) ∧
            (∀ i, ((E.gate i).arity : ℝ) ≤ N / (K N : ℝ) ^ 8) ∧ ∀ x, E.eval x = W.L N x) ∧
      (∀ C : ℝ, 1 ≤ C → ∃ ε : ℝ, 0 < ε ∧
        ∃ᶠ N in atTop, ¬ ∃ E : Circuit N,
          (E.wires : ℝ) ≤ C * N ∧ (∀ i, ((E.gate i).arity : ℝ) ≤ ε * N) ∧
            ∀ x, E.eval x = W.L N x)

end WP

end EpRigidity
