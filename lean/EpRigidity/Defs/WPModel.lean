import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi

/-!
# Circuits with arbitrary gates, circuit-CSPs, networks and operation counts

Logarithms are to base two and `⌈·⌉` is the ceiling. `[Ant26]` is the cited counting algorithm
for networks.

* `Circuit q`: a circuit on `q` inputs whose gates compute arbitrary Boolean functions of distinct
  predecessors. The gates are listed in a topological order: node `q + i` is gate `i`, and its
  predecessors are earlier nodes. Its wires are `w(F) = ∑_v d_v`, and `FaninLE φ` bounds the fan-in.
* `CircuitCSP`: a list of constraints, each a nonempty tuple of distinct variables with a truth
  table; total arity `σ`, maximum arity `r`, number `#Φ` of satisfying assignments. `Circuit.csp`
  is the circuit-CSP `Φ_F` with one variable per node, one constraint per gate and the constraint
  that the output is `1`.
* `Network g`: a network on `[g]` as in [Ant26, Definition 2], with settings encoded as bit strings
  of length `P_a`, node weights `W_a`, and for `a < b` the number `c_{a,b}` of bits of the
  factorization, `Ψ_{a,b}` and the factors `f_{a,b}`, `f_{b,a}`; its value `Z`, its total
  `U = 2 ∑_{a<b} c_{a,b}`, and `HasParams P B` (setting lengths, condition (i) and (ii), and the
  factorization identity).
* `CircuitCSP.netOf Φ g`: the network `𝒩_g(Φ)`: constraints placed greedily into clusters
  `0, …, g − 1` in their order, a cluster being closed as soon as it holds at least `⌈σ/g⌉`
  occurrences; the tests of a variable are the pairs of consecutive occurrences in the
  lexicographic order of (constraint, position); a setting of node `a` is one bit per occurrence
  in cluster `a`.
* The levels `K₀ = 2^{x₀}`, `K_{ℓ+1} = (2^{3ℓ+x₀} K_ℓ)²`, `e₀ = 1/2`,
  `e_{ℓ+1} = (ρ + 3 · 2^{-ℓ-5}) e_ℓ + 3/K_ℓ` with `ρ = 1/√2`, and `C_e = 0.85 √(3x₀ + 6)`.
* `CostModel`: operation counts in the word model of the cited algorithms, as data; the statements
  about them are hypotheses. The construction circuits, the test circuits, the witness language and
  the machine data are in `EpRigidity.Defs.WPWitness`.
-/

open Real

namespace EpRigidity

namespace WP

/-! ### Circuits -/

/-- A gate reading earlier nodes `0, …, k − 1`: its fan-in `d ≥ 1`, an ordered tuple of `d`
distinct predecessors, and a function `{0,1}^d → {0,1}`. -/
structure Gate (k : ℕ) where
  /-- the fan-in `d` -/
  arity : ℕ
  arity_pos : 0 < arity
  /-- the predecessors `(u_1, …, u_d)`, distinct -/
  preds : Fin arity ↪ Fin k
  /-- the function `G_v` -/
  func : (Fin arity → Bool) → Bool

/-- A circuit on `q` inputs: nodes `0, …, q − 1` are the inputs and node `q + i` is gate `i`,
whose predecessors are among the nodes `0, …, q + i − 1`; one node is the output. -/
structure Circuit (q : ℕ) where
  /-- the number `|F|` of gates -/
  m : ℕ
  /-- the gates, in a topological order -/
  gate : (i : Fin m) → Gate (q + i)
  /-- the output node -/
  out : Fin (q + m)

namespace Circuit

variable {q : ℕ} (F : Circuit q)

/-- The values of the nodes `0, …, q + i − 1` on the input `x`. -/
def prefixVal (x : Fin q → Bool) : (i : ℕ) → i ≤ F.m → Fin (q + i) → Bool
  | 0, _ => x
  | i + 1, h =>
    Fin.snoc (α := fun _ => Bool) (prefixVal x i (Nat.le_of_succ_le h))
      ((F.gate ⟨i, h⟩).func fun t =>
        prefixVal x i (Nat.le_of_succ_le h) ((F.gate ⟨i, h⟩).preds t))

/-- The values of all nodes on the input `x`. -/
def nodeVal (x : Fin q → Bool) : Fin (q + F.m) → Bool :=
  F.prefixVal x F.m le_rfl

/-- `F(x)`, the value of the output node. -/
def eval (x : Fin q → Bool) : Bool :=
  F.nodeVal x F.out

/-- The number of wires `w(F) = ∑_v d_v`. -/
def wires : ℕ :=
  ∑ i, (F.gate i).arity

/-- `F` has fan-in at most `φ`. -/
def FaninLE (φ : ℕ) : Prop :=
  ∀ i, (F.gate i).arity ≤ φ

end Circuit

/-! ### Circuit-CSPs -/

/-- A constraint on the variables `Fin n`: a nonempty tuple of distinct variables, its scope, and
a relation on `{0,1}^{arity}` given by its truth table. -/
structure Constraint (n : ℕ) where
  /-- the arity `|S|` -/
  arity : ℕ
  arity_pos : 0 < arity
  /-- the scope `S`, a tuple of distinct variables -/
  scope : Fin arity ↪ Fin n
  /-- the truth table of the relation `R` -/
  table : (Fin arity → Bool) → Bool

/-- A circuit-CSP over the variables `y₁, …, yₙ`: a list of constraints. -/
structure CircuitCSP where
  /-- the number of variables -/
  n : ℕ
  /-- the constraints -/
  cons : List (Constraint n)

namespace CircuitCSP

variable (Φ : CircuitCSP)

/-- An assignment satisfies `Φ` if it satisfies every constraint. -/
def Sat (y : Fin Φ.n → Bool) : Prop :=
  ∀ c ∈ Φ.cons, c.table (y ∘ c.scope) = true

/-- `#Φ`, the number of satisfying assignments. -/
noncomputable def numSat : ℕ :=
  Nat.card {y : Fin Φ.n → Bool // Φ.Sat y}

/-- The total arity `σ(Φ) = ∑_j |S_j|`. -/
def sigma : ℕ :=
  (Φ.cons.map Constraint.arity).sum

/-- The maximum arity `r(Φ) = max_j |S_j|`, zero if there is no constraint. -/
def maxArity : ℕ :=
  (Φ.cons.map Constraint.arity).foldr max 0

/-- The number of constraints. -/
def numCons : ℕ :=
  Φ.cons.length

/-- The constraint with index `j`. -/
def con (j : Fin Φ.numCons) : Constraint Φ.n :=
  Φ.cons.get j

/-- The occurrences: pairs of a constraint and a position of its scope. -/
abbrev Occ : Type :=
  Σ j : Fin Φ.numCons, Fin (Φ.con j).arity

/-- The variable at an occurrence. -/
def occVar (o : Φ.Occ) : Fin Φ.n :=
  (Φ.con o.1).scope o.2

/-- `n'`, the number of variables that occur in no constraint. -/
noncomputable def numFree : ℕ :=
  Nat.card {v : Fin Φ.n // ∀ o : Φ.Occ, Φ.occVar o ≠ v}

/-- The lexicographic order of occurrences, by constraint and then by position. -/
abbrev OccLT (o o' : Φ.Occ) : Prop :=
  o.1 < o'.1 ∨ (o.1 = o'.1 ∧ (o.2 : ℕ) < o'.2)

/-- A test: two occurrences of the same variable that are consecutive among its occurrences. -/
abbrev IsTest (o o' : Φ.Occ) : Prop :=
  Φ.occVar o = Φ.occVar o' ∧ Φ.OccLT o o' ∧
    ∀ o'' : Φ.Occ, Φ.occVar o'' = Φ.occVar o → ¬ (Φ.OccLT o o'' ∧ Φ.OccLT o'' o')

/-- The greedy clustering of a list of arities: the cluster index of each entry, starting with
cluster `a` holding `c` occurrences, a cluster being closed as soon as it holds at least `T`. -/
def clusterList (T : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | d :: ds, a, c => a :: if T ≤ c + d then clusterList T ds (a + 1) 0 else clusterList T ds a (c + d)

/-- `⌈σ/g⌉`, the threshold of the clusters. -/
noncomputable def clusterSize (g : ℕ) : ℕ :=
  ⌈(Φ.sigma : ℝ) / g⌉₊

/-- The cluster of the constraint `j` (a number below `g` when every constraint is placed). -/
noncomputable def clusterOf (g : ℕ) (j : Fin Φ.numCons) : ℕ :=
  (clusterList (Φ.clusterSize g) (Φ.cons.map Constraint.arity) 0 0).getD j 0

/-- The occurrences in cluster `a`. -/
abbrev OccIn (g a : ℕ) : Type :=
  {o : Φ.Occ // Φ.clusterOf g o.1 = a}

/-- The positions of the bits of a setting of node `a`: an enumeration of the occurrences in
cluster `a`. -/
noncomputable def clusterEnum (g a : ℕ) : Φ.OccIn g a ≃ Fin (Fintype.card (Φ.OccIn g a)) :=
  Fintype.equivFin _

/-- The bit of a setting `z` of node `a` at an occurrence (`false` outside cluster `a`). -/
noncomputable def bitAt (g a : ℕ) (z : Fin (Fintype.card (Φ.OccIn g a)) → Bool) (o : Φ.Occ) :
    Bool :=
  if h : Φ.clusterOf g o.1 = a then z (Φ.clusterEnum g a ⟨o, h⟩) else false

/-- The tests with one occurrence in cluster `a` and the other in cluster `b`. -/
abbrev Cross (g a b : ℕ) : Type :=
  {t : Φ.Occ × Φ.Occ // Φ.IsTest t.1 t.2 ∧
    ((Φ.clusterOf g t.1.1 = a ∧ Φ.clusterOf g t.2.1 = b) ∨
      (Φ.clusterOf g t.1.1 = b ∧ Φ.clusterOf g t.2.1 = a))}

/-- A fixed order of the tests between clusters `a` and `b`. -/
noncomputable def crossEnum (g a b : ℕ) : Fin (Fintype.card (Φ.Cross g a b)) ≃ Φ.Cross g a b :=
  (Fintype.equivFin _).symm

/-- The occurrence of a test in cluster `a`. -/
noncomputable def endIn (g a : ℕ) (t : Φ.Occ × Φ.Occ) : Φ.Occ :=
  if Φ.clusterOf g t.1.1 = a then t.1 else t.2

/-- `z_a|_b`: the bits of a setting of node `a` at the occurrences in cluster `a` of the tests
between `a` and `b`, in the fixed order. -/
noncomputable def restr (g a b : ℕ) (z : Fin (Fintype.card (Φ.OccIn g a)) → Bool) :
    Fin (Fintype.card (Φ.Cross g a b)) → Bool :=
  fun s => Φ.bitAt g a z (Φ.endIn g a (Φ.crossEnum g a b s).1)

/-- `z_b|_a`: the bits of a setting of node `b` at the occurrences in cluster `b` of the tests
between `a` and `b`, in the same order. -/
noncomputable def restr' (g a b : ℕ) (z : Fin (Fintype.card (Φ.OccIn g b)) → Bool) :
    Fin (Fintype.card (Φ.Cross g a b)) → Bool :=
  fun s => Φ.bitAt g b z (Φ.endIn g b (Φ.crossEnum g a b s).1)

end CircuitCSP

/-! ### Networks -/

/-- A network on `[g]` in the sense of [Ant26, Definition 2]: the settings of node `a` are bit
strings of length `slen a`, forming the set `S a`, with weights `W a`; for `a < b` the pair
`{a, b}` carries `c a b ≥ 0`, the function `Ψ a b` and the factors `fL a b` (that is `f_{a,b}`)
and `fR a b` (that is `f_{b,a}`) through `c a b` bits. The data for `a ≥ b` are not used. -/
structure Network (g : ℕ) where
  /-- the length `P_a` of the settings of node `a` -/
  slen : Fin g → ℕ
  /-- the settings `S_a` -/
  S : (a : Fin g) → Finset (Fin (slen a) → Bool)
  /-- the weights `W_a` -/
  W : (a : Fin g) → (Fin (slen a) → Bool) → ℤ
  /-- `c_{a,b}`, for `a < b` -/
  c : Fin g → Fin g → ℕ
  /-- `Ψ_{a,b}`, for `a < b` -/
  Ψ : (a b : Fin g) → (Fin (slen a) → Bool) → (Fin (slen b) → Bool) → ℤ
  /-- `f_{a,b}`, for `a < b` -/
  fL : (a b : Fin g) → (Fin (slen a) → Bool) → (Fin (c a b) → Bool) → ℤ
  /-- `f_{b,a}`, for `a < b` -/
  fR : (a b : Fin g) → (Fin (slen b) → Bool) → (Fin (c a b) → Bool) → ℤ

/-- The pairs `a < b` of nodes. -/
def pairsLT (g : ℕ) : Finset (Fin g × Fin g) :=
  Finset.univ.filter fun p => p.1 < p.2

namespace Network

variable {g : ℕ} (N : Network g)

/-- The value `Z = ∑_z ∏_a W_a(z_a) ∏_{a<b} Ψ_{a,b}(z_a, z_b)`. -/
def value : ℤ :=
  ∑ z ∈ Fintype.piFinset N.S, (∏ a, N.W a (z a)) * ∏ p ∈ pairsLT g, N.Ψ p.1 p.2 (z p.1) (z p.2)

/-- The total `U = 2 ∑_{a<b} c_{a,b}`. -/
def total : ℕ :=
  2 * ∑ p ∈ pairsLT g, N.c p.1 p.2

/-- `∑_{b ≠ a} c_{a,b}`. -/
def cDeg (a : Fin g) : ℕ :=
  ∑ b, if a < b then N.c a b else if b < a then N.c b a else 0

/-- The conditions of [Ant26, Definition 2] other than the algorithmic one, with the parameters
`P, B ≥ 1`: settings of length at most `P`, condition (i), condition (ii), and the factorization
`Ψ_{a,b}(z_a, z_b) = ∑_θ f_{a,b}(z_a, θ) f_{b,a}(z_b, θ)` of [Ant26, Definition 1]. -/
def HasParams (P B : ℕ) : Prop :=
  1 ≤ P ∧ 1 ≤ B ∧ (∀ a, N.slen a ≤ P) ∧ (∀ a, N.cDeg a ≤ P) ∧
    (∀ a, ∀ z ∈ N.S a, |N.W a z| < 2 ^ B) ∧
    (∀ a b, a < b → ∀ za ∈ N.S a, ∀ zb ∈ N.S b, |N.Ψ a b za zb| < 2 ^ B) ∧
    (∀ a b, a < b → ∀ za ∈ N.S a, ∀ θ, |N.fL a b za θ| < 2 ^ B) ∧
    (∀ a b, a < b → ∀ zb ∈ N.S b, ∀ θ, |N.fR a b zb θ| < 2 ^ B) ∧
    (∀ a b, a < b → ∀ za ∈ N.S a, ∀ zb ∈ N.S b,
      N.Ψ a b za zb = ∑ θ, N.fL a b za θ * N.fR a b zb θ)

end Network

namespace CircuitCSP

variable (Φ : CircuitCSP)

/-- The network `𝒩_g(Φ)`. `W_a(z_a) = 1` if every constraint in cluster `a` is satisfied by the
bits at its occurrences and the two bits of every test inside cluster `a` agree, and `0`
otherwise; `Ψ_{a,b}(z_a, z_b) = [z_a|_b = z_b|_a]`, factorized by `f_{a,b}(z_a, θ) = [z_a|_b = θ]`
and `f_{b,a}(z_b, θ) = [z_b|_a = θ]`. -/
noncomputable def netOf (g : ℕ) : Network g where
  slen a := Fintype.card (Φ.OccIn g a)
  S _ := Finset.univ
  W a z :=
    if (∀ j : Fin Φ.numCons, Φ.clusterOf g j = a →
          (Φ.con j).table (fun k => Φ.bitAt g a z ⟨j, k⟩) = true) ∧
        (∀ o o' : Φ.Occ, Φ.IsTest o o' → Φ.clusterOf g o.1 = a → Φ.clusterOf g o'.1 = a →
          Φ.bitAt g a z o = Φ.bitAt g a z o')
    then 1 else 0
  c a b := Fintype.card (Φ.Cross g a b)
  Ψ a b za zb := if Φ.restr g a b za = Φ.restr' g a b zb then 1 else 0
  fL a b za θ := if Φ.restr g a b za = θ then 1 else 0
  fR a b zb θ := if Φ.restr' g a b zb = θ then 1 else 0

end CircuitCSP

/-! ### The circuit-CSP of a circuit -/

namespace Circuit

variable {q : ℕ} (F : Circuit q)

/-- The scope `(y_v, y_{u_1}, …, y_{u_d})` of the constraint of gate `i`. -/
def gateScope (i : Fin F.m) : Fin ((F.gate i).arity + 1) ↪ Fin (q + F.m) :=
  ⟨Fin.cons (α := fun _ => Fin (q + F.m)) ⟨q + i, Nat.add_lt_add_left i.isLt q⟩
      (fun t => Fin.castLE (Nat.add_le_add_left i.isLt.le q) ((F.gate i).preds t)),
    Fin.cons_injective_iff.2 ⟨by
      rintro ⟨t, ht⟩
      have h1 := ((F.gate i).preds t).isLt
      have h2 := congrArg Fin.val ht
      simp only [Fin.val_castLE] at h2
      omega,
      (Fin.castLE_injective _).comp (F.gate i).preds.injective⟩⟩

/-- The constraint `[y_v = G_v(y_{u_1}, …, y_{u_d})]` of gate `i`. -/
def gateCon (i : Fin F.m) : Constraint (q + F.m) where
  arity := (F.gate i).arity + 1
  arity_pos := Nat.succ_pos _
  scope := F.gateScope i
  table b := decide (b 0 = (F.gate i).func fun t => b t.succ)

/-- The constraint `[y_out = 1]`. -/
def outCon : Constraint (q + F.m) where
  arity := 1
  arity_pos := Nat.one_pos
  scope := ⟨fun _ => F.out, fun a b _ => Subsingleton.elim a b⟩
  table b := b 0

/-- The circuit-CSP `Φ_F`: one variable for every node, the constraint of every gate, and the
constraint that the output is `1`. -/
def csp : CircuitCSP where
  n := q + F.m
  cons := List.ofFn F.gateCon ++ [F.outCon]

end Circuit

/-! ### The levels -/

/-- `K_ℓ`: `K₀ = 2^{x₀}` and `K_{ℓ+1} = g_ℓ²` with `g_ℓ = 2^{3ℓ + x₀} K_ℓ`. -/
def levelK (x₀ : ℕ) : ℕ → ℕ
  | 0 => 2 ^ x₀
  | ℓ + 1 => (2 ^ (3 * ℓ + x₀) * levelK x₀ ℓ) ^ 2

/-- `ρ = 1/√2`. -/
noncomputable def rho : ℝ := (Real.sqrt 2)⁻¹

/-- `e_ℓ`: `e₀ = 1/2` and `e_{ℓ+1} = (ρ + 3ζ_ℓ) e_ℓ + 3/K_ℓ`, with `ζ_ℓ = 2^{-ℓ-5}`. -/
noncomputable def levelE (x₀ : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | ℓ + 1 => (rho + 3 * ((2 : ℝ) ^ (ℓ + 5))⁻¹) * levelE x₀ ℓ + 3 / (levelK x₀ ℓ : ℝ)

/-- `C_e = 0.85 √(3x₀ + 6)`. -/
noncomputable def Ce (x₀ : ℕ) : ℝ := 0.85 * Real.sqrt (3 * x₀ + 6)

/-! ### The parameters of the cited bounds -/

/-- `g = 3K⁸`, the number of nodes of the networks. -/
def netG (K : ℕ) : ℕ := 3 * K ^ 8

/-- `P = 2(⌈σ/g⌉ + r)`. -/
noncomputable def netP (g σ r : ℕ) : ℕ := 2 * (⌈(σ : ℝ) / g⌉₊ + r)

/-- `Λ = ⌈(U + gP/K)/K²⌉`. -/
noncomputable def cliqueLen (K g P U : ℕ) : ℕ := ⌈((U : ℝ) + g * P / K) / (K : ℝ) ^ 2⌉₊

/-- `B' = ⌈2gP/K⌉ + g²B`. -/
noncomputable def cliqueBits (K g P B : ℕ) : ℕ := ⌈2 * (g : ℝ) * P / K⌉₊ + g ^ 2 * B

/-- `2^{e K² λ} (K(λ + B))^{C₀ K²}`. -/
noncomputable def cliqueBound (C₀ e : ℝ) (K lam B : ℕ) : ℝ :=
  (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam) * ((K : ℝ) * (lam + B)) ^ (C₀ * (K : ℝ) ^ 2)

/-- `(K^g + T 2^{2gP/K} τ)(g(P + B))^{C₁}`. -/
noncomputable def lemma8Bound (C₁ : ℝ) (K g P B τ : ℕ) (T : ℝ) : ℝ :=
  ((K : ℝ) ^ g + T * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * τ) * ((g : ℝ) * (P + B)) ^ C₁

/-- The constant `A = 7 + 10k + log A_τ + 19 max(C₀, 0) + 10 max(C₁, 0)`. -/
noncomputable def costConst (C₀ C₁ : ℝ) (Aτ k : ℕ) : ℝ :=
  7 + 10 * k + logb 2 Aτ + 19 * max C₀ 0 + 10 * max C₁ 0

/-! ### Operation counts -/

/-- Operation counts in the word model of [Ant26, Section 3], for fixed levels, as data. -/
structure CostModel where
  /-- `|Φ|`, the length of the description of `Φ` -/
  len : CircuitCSP → ℕ
  len_pos : ∀ Φ, 1 ≤ len Φ
  /-- the algorithmic condition (iii) of [Ant26, Definition 2] for the parameter `τ`: an algorithm,
  after the preparation, decides membership in the settings and computes any value of the
  weights, of the `Ψ_{a,b}` and of the factors within `τ` operations -/
  evalOK : {g : ℕ} → Network g → ℕ → Prop
  /-- `clique ℓ λ B`: the largest number of operations of the clique algorithm of level `ℓ`,
  given `ℓ, λ, B`, on the `(K_ℓ, λ)`-clique, over all tables with `|W_w| < 2^B` -/
  clique : ℕ → ℕ → ℕ → ℝ
  /-- `netOps ℓ 𝒩`: the number of operations of the procedure of [Ant26, Lemma 8], case (i),
  with `K = K_ℓ`, `g = 3K⁸` and the clique algorithm of level `ℓ`, on the network `𝒩` -/
  netOps : ℕ → {g : ℕ} → Network g → ℝ
  /-- the output of that procedure on `𝒩` -/
  netOut : ℕ → {g : ℕ} → Network g → ℤ
  /-- `anet ℓ Φ`: the number of operations of the network algorithm of level `ℓ` on `Φ` -/
  anet : ℕ → CircuitCSP → ℝ
  /-- the output of the network algorithm of level `ℓ` on `Φ` -/
  anetOut : ℕ → CircuitCSP → ℤ

/-- `𝒩` is a network on `[g]` with parameters `P, B, τ` in the sense of [Ant26, Definition 2]. -/
def CostModel.IsNet (M : CostModel) {g : ℕ} (N : Network g) (P B τ : ℕ) : Prop :=
  N.HasParams P B ∧ 1 ≤ τ ∧ M.evalOK N τ

end WP

end EpRigidity
