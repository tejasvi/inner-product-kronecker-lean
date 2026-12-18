import EpRigidity.ENP.Basic

/-!
# Paper I §6.7 (Theorem 6.14): model, data, named premises and the statement

The proof of `enp_thm` is `enp_thm_holds` in `EpRigidity.ENP.Main`.

* `ExactSumThr m s f`, `SumEthr m s f`: single-party exact SUM∘THR / SUM∘ETHR circuits with `s`
  gates computing `f : {0,1}^m → {0,1}` (`c₀ + ∑ c_t g_t = f` on every input).
* `Formula`: the 3CNF `φ` of the succinct reduction with projection structure (Theorem B.1):
  clause `(ξ, η) ∈ {0,1}^{ℓ₁} × {0,1}^{ℓ₂}` has the variables `V_i = (ξ, η) ⊕ S_i(η)` and the sign
  bits `b_i(η)`; under `Y`, literal `i` is false iff `(1 − Y(V_i)) ⊕ b_i(η) = 1`.
* `IGate`, `Desc`: integer threshold gates and the descriptions `Y = ∑_t (j_t / j₀) g_t` guessed by
  the algorithm; `sumProd`: the Sum-Product `∑_z ∏_k g_k(z)`.
* `testA`, `testB`: the integer combinations of Sum-Products computed for the tests (a) and (b).
* `ENPData`: the unary language `L₀`, the formulas `φ_{1^n}`, the input length `m(n)` and the
  placement of a label in an input of length `m(n)`, and the machines as data (outputs and step
  counts of the Sum-Product algorithm, of the check and of the guess phase).
* The premises `enp_hyp_*` and the statement `enp_thm` of Theorem 6.14.
-/

open Filter

namespace EpRigidity.ENP

/-! ### The formula of the succinct reduction -/

/-- The 3CNF `φ` with `2^{ℓ₁+ℓ₂}` variables and clauses: clause `(ξ, η)` has the variables
`V_i(ξ, η) = (ξ, η) ⊕ S_i(η)` and the sign bits `b_i(η)`, `i = 0, 1, 2`. -/
structure Formula where
  ℓ₁ : ℕ
  ℓ₂ : ℕ
  S : Fin 3 → BVec ℓ₂ → BVec (ℓ₁ + ℓ₂)
  b : Fin 3 → BVec ℓ₂ → Bool

namespace Formula

variable (φ : Formula)

/-- The number `ν = ℓ₁ + ℓ₂` of bits of a variable label. -/
abbrev ν : ℕ := φ.ℓ₁ + φ.ℓ₂

/-- The variable `V_i(ξ, η) = (ξ, η) ⊕ S_i(η)` of literal `i` of clause `(ξ, η)`. -/
def var (i : Fin 3) (ξ : BVec φ.ℓ₁) (η : BVec φ.ℓ₂) : BVec φ.ν :=
  fun k => xor (Fin.append ξ η k) (φ.S i η k)

/-- Under the assignment `Y`, literal `i` of clause `(ξ, η)` is false iff
`(1 − Y(V_i)) ⊕ b_i(η) = 1` (the sign convention of Theorem B.1). -/
def LitFalse (Y : BVec φ.ν → Bool) (i : Fin 3) (ξ : BVec φ.ℓ₁) (η : BVec φ.ℓ₂) : Prop :=
  xor (!Y (φ.var i ξ η)) (φ.b i η) = true

instance decLitFalse (Y : BVec φ.ν → Bool) (i : Fin 3) (ξ : BVec φ.ℓ₁) (η : BVec φ.ℓ₂) :
    Decidable (φ.LitFalse Y i ξ η) :=
  inferInstanceAs (Decidable (xor (!Y (φ.var i ξ η)) (φ.b i η) = true))

/-- `Y` satisfies `φ`: no clause has three false literals. -/
def Sat (Y : BVec φ.ν → Bool) : Prop :=
  ∀ ξ η, ¬ ∀ i, φ.LitFalse Y i ξ η

end Formula

/-! ### Descriptions -/

/-- A description of `Y = ∑_{t < s} (j_t / j₀) g_t` on `{0,1}^h`. -/
structure Desc (h : ℕ) where
  s : ℕ
  j₀ : ℤ
  j : Fin s → ℤ
  g : Fin s → IGate h

namespace Desc

variable {h : ℕ}

/-- `J = ∑_t j_t g_t`, so that the described function is `Y = J / j₀`. -/
def J (D : Desc h) (z : BVec h) : ℤ := ∑ t, D.j t * (D.g t).val z

/-- The described function `Y = J / j₀` (real-valued). -/
noncomputable def Y (D : Desc h) (z : BVec h) : ℝ := (D.J z : ℝ) / D.j₀

/-- Admissible for the bounds `S` (number of gates), `Bj` (coefficients), `Bw` (weights). -/
def Adm (D : Desc h) (S : ℕ) (Bj Bw : ℤ) : Prop :=
  D.s ≤ S ∧ D.j₀ ≠ 0 ∧ |D.j₀| ≤ Bj ∧ (∀ t, |D.j t| ≤ Bj) ∧ ∀ t, (D.g t).Bdd Bw

/-- The length of the description: the bit lengths of all its integers. -/
def len (D : Desc h) : ℕ :=
  ilen D.j₀ + ∑ t, (ilen (D.j t) + ilen (D.g t).θ + ∑ i, ilen ((D.g t).w i))

/-- The largest bit length of a coefficient `j₀, j_t`. -/
def jmax (D : Desc h) : ℕ :=
  max (ilen D.j₀) (Finset.univ.sup fun t => ilen (D.j t))

/-- **Test (a)** as computed: `j₀² ∑ j_{t₁} j_{t₂} O(g_{t₁}, g_{t₂}) − 2 j₀ ∑ … + ∑ …`, the
expansion of `j₀⁴ ∑_z Y(z)² (1 − Y(z))²` with the Sum-Products replaced by the values `O`. -/
def testA (D : Desc h) (O : List (IGate h) → ℤ) : ℤ :=
  D.j₀ ^ 2 * ∑ t₁, ∑ t₂, D.j t₁ * D.j t₂ * O [D.g t₁, D.g t₂]
    - 2 * D.j₀ * ∑ t₁, ∑ t₂, ∑ t₃, D.j t₁ * D.j t₂ * D.j t₃ * O [D.g t₁, D.g t₂, D.g t₃]
    + ∑ t₁, ∑ t₂, ∑ t₃, ∑ t₄,
        D.j t₁ * D.j t₂ * D.j t₃ * D.j t₄ * O [D.g t₁, D.g t₂, D.g t₃, D.g t₄]

/-- The number `s² + s³ + s⁴` of Sum-Products of test (a). -/
def termsA (D : Desc h) : ℕ := D.s ^ 2 + D.s ^ 3 + D.s ^ 4

end Desc

/-! ### Test (b): the gates restricted to the clauses -/

namespace IGate

variable (φ : Formula)

/-- The gate `ξ ↦ g(V_i(ξ, η))` on `{0,1}^{ℓ₁}`: the coordinates `k < ℓ₁` of `V_i(ξ, η)` are
`ξ_k ⊕ S_i(η)_k`, the others are constants; so `w · V_i(ξ, η) = w' · ξ + K` with
`w'_k = ±w_k` and `K = w · V_i(0, η)`. -/
def restrictV (g : IGate φ.ν) (i : Fin 3) (η : BVec φ.ℓ₂) : IGate φ.ℓ₁ where
  w k := if φ.S i η (Fin.castAdd φ.ℓ₂ k) then -g.w (Fin.castAdd φ.ℓ₂ k) else g.w (Fin.castAdd φ.ℓ₂ k)
  θ := g.θ - ∑ k, g.w k * bitZ (φ.var i (fun _ => false) η) k

end IGate

namespace Desc

/-- The coefficient of gate `o` in `j₀ u_i`: `u_i = Y ∘ V_i` if `b_i(η) = 1` and
`u_i = 1 − Y ∘ V_i` if `b_i(η) = 0` (`none` is the constant gate). -/
def litCoef {h : ℕ} (D : Desc h) (bi : Bool) : Option (Fin D.s) → ℤ
  | some t => if bi then D.j t else -D.j t
  | none => if bi then 0 else D.j₀

/-- The gate `o` of `j₀ u_i` for the clauses with second part `η`. -/
def litGate (φ : Formula) (D : Desc φ.ν) (i : Fin 3) (η : BVec φ.ℓ₂) :
    Option (Fin D.s) → IGate φ.ℓ₁
  | some t => (D.g t).restrictV φ i η
  | none => IGate.one

/-- **Test (b)** as computed: `∑_η ∑_{o₁,o₂,o₃} (∏ coefficients) O(gates)`, the expansion of
`j₀³ ∑_η ∑_ξ u₁ u₂ u₃` with the Sum-Products replaced by the values `O`. -/
def testB (φ : Formula) (D : Desc φ.ν) (O : List (IGate φ.ℓ₁) → ℤ) : ℤ :=
  ∑ η : BVec φ.ℓ₂, ∑ o₁, ∑ o₂, ∑ o₃,
    D.litCoef (φ.b 0 η) o₁ * D.litCoef (φ.b 1 η) o₂ * D.litCoef (φ.b 2 η) o₃ *
      O [litGate φ D 0 η o₁, litGate φ D 1 η o₂, litGate φ D 2 η o₃]

/-- The number `2^{ℓ₂} (s + 1)³` of Sum-Products of test (b). -/
def termsB (φ : Formula) (D : Desc φ.ν) : ℕ := 2 ^ φ.ℓ₂ * (D.s + 1) ^ 3

end Desc

/-! ### The data -/

/-- The data of Theorem 6.14. Machines and running times are not formalized: the algorithms are
represented by their outputs and step counts, and the premises below state what the paper uses
about them. -/
structure ENPData where
  /-- the unary language `L₀` (`L₀ n` means `1^n ∈ L₀`) -/
  L₀ : ℕ → Prop
  /-- the formula `φ_{1^n}` of the succinct reduction -/
  φ : ℕ → Formula
  /-- the input length `m(n)` -/
  m : ℕ → ℕ
  /-- the placement of a variable label of `φ_{1^n}` in an input of length `m(n)` -/
  pl : (n : ℕ) → Placement (φ n).ν (m n)
  /-- the Sum-Product algorithm on `h` variables: its output and its number of steps -/
  spOut : (h : ℕ) → List (IGate h) → ℤ
  spSteps : (h : ℕ) → List (IGate h) → ℝ
  /-- the deterministic check of the guess-and-check algorithm on `(1^n, D)`: verdict and steps -/
  chkAcc : (n : ℕ) → Desc (φ n).ν → Prop
  chkSteps : (n : ℕ) → Desc (φ n).ν → ℝ
  /-- the steps of writing the guess `D` and checking its bounds -/
  admSteps : (n : ℕ) → Desc (φ n).ν → ℝ

namespace ENPData

variable (E : ENPData)

/-- The bound `S = ⌊2^{ε m(n)}⌋ + 1` on the number of gates (the gates of the circuit and the
constant). -/
noncomputable def gS (ε : ℚ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((ε : ℝ) * E.m n)⌋₊ + 1

/-- The bound `S!` on the coefficients `j_t, j₀` (`S^{S/2}` in the paper). -/
noncomputable def gBj (ε : ℚ) (n : ℕ) : ℤ := (E.gS ε n).factorial

/-- The bound `(ν + 1)!` on the weights (`B(ν) = (ν+1)^{(ν+1)/2}` in the paper). -/
def gBw (n : ℕ) : ℤ := ((E.φ n).ν + 1).factorial

end ENPData

/-! ### Named premises -/

/-- **The succinct reduction with projection structure** (Theorem B.1, applied to the machine of
Lemma B.5 for `L₀`, which runs in time `T = 2^{n+c₁}`): for large `n`, `ℓ₁ = log T = n + c₁`,
`ℓ₂ = O(log n + log log T) = O(log n)`, and `φ_{1^n}` is satisfiable iff `1^n ∈ L₀`. The constant
`c₁` of `ℓ₁ = n + c₁` comes from the machine; `c₂` bounds `ℓ₂`. -/
def enp_hyp_bsv (E : ENPData) : Prop :=
  ∃ c₁ c₂ : ℕ, ∀ᶠ n in atTop, (E.φ n).ℓ₁ = n + c₁ ∧ (E.φ n).ℓ₂ ≤ c₂ * Nat.log 2 n + c₂ ∧
    ((∃ Y, (E.φ n).Sat Y) ↔ E.L₀ n)

/-- **The input length**: `m(n) = n + O(log n)` is strictly increasing. -/
def enp_hyp_input (E : ENPData) : Prop :=
  StrictMono E.m ∧ ∃ C : ℕ, ∀ n, E.m n ≤ n + C * (Nat.log 2 (n + 2) + 1)

/-- **Sum-Products**, with the constant `c` ([Wil18, Theorem 24], `r ≤ 4`): for threshold functions on `h` variables with
weights in `[−h^h, h^h]`, the algorithm outputs `∑_z ∏ g_k(z)` within `2^{h/2} h^{O(r)}` steps. -/
def enp_sumprod_bound (E : ENPData) (c : ℕ) : Prop :=
  ∀ h : ℕ, 2 ≤ h → ∀ gs : List (IGate h), gs.length ≤ 4 →
    (∀ g ∈ gs, g.Bdd ((h : ℤ) ^ h)) →
      E.spOut h gs = sumProd gs ∧ E.spSteps h gs ≤ (2 : ℝ) ^ ((h : ℝ) / 2) * (h : ℝ) ^ c

/-- **Sum-Products** with some constant `c` (see `enp_sumprod_bound`). -/
def enp_hyp_sumprod (E : ENPData) : Prop :=
  ∃ c : ℕ, enp_sumprod_bound E c

/-- **The check**, with the constant `c` (proof of Theorem 6.14, "Checking (a)", "Checking (b)").
For every rational `ε` and every description `D` admissible for the bounds `gS, gBj, gBw`: on
`(1^n, D)` the check computes `φ_{1^n}`, the restricted gates, the Sum-Products of `testA` and
`testB` with the Sum-Product algorithm and the integer combinations, and accepts iff both are `0`.
Its steps are at most `c` times the steps of its Sum-Product calls, plus, for each of the
`termsA + termsB` terms, schoolbook arithmetic on at most four coefficients and one Sum-Product value
and `(n+2)^c` steps of bookkeeping (writing the inputs of the call), plus polynomial overhead
`c (n+2)^c (n + |D| + 2)²` (computing `φ_{1^n}`, the restricted gates, the loops). Writing the guess
and checking its bounds takes at most `c (n+2)^c (n + |D| + 2)²` steps (the bounds are compared by bit
length first, so `gBj` is never written out). -/
def enp_check_bound (E : ENPData) (c : ℕ) : Prop :=
  ∀ (ε : ℚ) (n : ℕ) (D : Desc (E.φ n).ν), D.Adm (E.gS ε n) (E.gBj ε n) (E.gBw n) →
    (E.chkAcc n D ↔ D.testA (E.spOut (E.φ n).ν) = 0 ∧
      Desc.testB (E.φ n) D (E.spOut (E.φ n).ℓ₁) = 0) ∧
    E.chkSteps n D ≤
      c * ((∑ t₁, ∑ t₂, E.spSteps _ [D.g t₁, D.g t₂]) +
        (∑ t₁, ∑ t₂, ∑ t₃, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃]) +
        (∑ t₁, ∑ t₂, ∑ t₃, ∑ t₄, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃, D.g t₄]) +
        (∑ η, ∑ o₁, ∑ o₂, ∑ o₃,
          E.spSteps _ [Desc.litGate (E.φ n) D 0 η o₁, Desc.litGate (E.φ n) D 1 η o₂,
            Desc.litGate (E.φ n) D 2 η o₃])) +
      c * ((D.termsA + Desc.termsB (E.φ n) D : ℕ) : ℝ) *
        (((4 * D.jmax + (E.φ n).ν + c : ℕ) : ℝ) ^ 2 + ((n : ℝ) + 2) ^ c) +
      c * ((n : ℝ) + 2) ^ c * ((n : ℝ) + D.len + 2) ^ 2 ∧
    E.admSteps n D ≤ c * ((n : ℝ) + 2) ^ c * ((n : ℝ) + D.len + 2) ^ 2

/-- **The check** with some constant `c` (see `enp_check_bound`). -/
def enp_hyp_check (E : ENPData) : Prop :=
  ∃ c : ℕ, enp_check_bound E c

/-- **The hierarchy step** (`L₀ ∉ NTIME(2^n/n)`, [SFM78, Žák83]). For rational `0 < ε < 1/8` and
`δ = 1/4 − 2ε`, the nondeterministic machine that on `1^n` guesses a description `D` admissible
for the bounds `gS, gBj, gBw` and accepts iff the check accepts within `2^{(1−δ)n}` steps in all
runs in time `O(2^{(1−δ)n})`, so it does not decide `L₀` on all large inputs. This needs the step
counts `admSteps`, `chkSteps` to be those of the actual algorithm (so that the clock is honest), and
the bounds `gS, gBj, gBw` and the clock `2^{(1−δ)n}` to be computable in the time allowed. -/
def enp_hyp_hierarchy (E : ENPData) : Prop :=
  ∀ ε : ℚ, 0 < ε → ε < 1 / 8 →
    ¬ ∀ᶠ n in atTop, (E.L₀ n ↔ ∃ D : Desc (E.φ n).ν,
      D.Adm (E.gS ε n) (E.gBj ε n) (E.gBw n) ∧
      E.admSteps n D + E.chkSteps n D ≤ (2 : ℝ) ^ ((1 - (1 / 4 - 2 * (ε : ℝ))) * n) ∧
      E.chkAcc n D)

/-! ### The statement -/

/-- **Theorem 6.14, the lower bound.** Let `L` be any language whose value on the input of length
`m(n)` carrying a label `z` of `φ_{1^n}` is `y_n(z)` for large `n`, where `y_n` is a satisfying
assignment of `φ_{1^n}` whenever one exists. Then for every `ε < 1/8` there are infinitely many `m`
for which no SUM∘ETHR circuit and no exact SUM∘THR circuit with at most `2^{εm}` gates computes `L`
on `{0,1}^m`.

The paper's language `L` is such a language (take `y_n` the lexicographically first satisfying
assignment, and the constant `0` when `φ_{1^n}` is unsatisfiable; `L` is `0` on the other inputs).
The membership `L ∈ E^NP` of the paper's statement is not formalized: neither proved nor a premise,
like membership in `E^NP` in Section 8. `exists_wit_lang` shows that the hypotheses on `wit` and `L`
can be met for all data. -/
def enp_thm : Prop :=
  ∀ E : ENPData, enp_hyp_bsv E → enp_hyp_input E → enp_hyp_sumprod E → enp_hyp_check E →
    enp_hyp_hierarchy E →
    ∀ wit : (n : ℕ) → BVec (E.φ n).ν → Bool,
      (∀ n, (∃ Y, (E.φ n).Sat Y) → (E.φ n).Sat (wit n)) →
    ∀ L : (m : ℕ) → BVec m → Bool,
      (∀ᶠ n in atTop, ∀ z, L (E.m n) ((E.pl n).place z) = wit n z) →
    ∀ ε : ℝ, ε < 1 / 8 →
      ∃ᶠ m : ℕ in atTop, ∀ s : ℕ, (s : ℝ) ≤ (2 : ℝ) ^ (ε * (m : ℝ)) →
        ¬ ExactSumThr m s (L m) ∧ ¬ SumEthr m s (L m)

end EpRigidity.ENP
