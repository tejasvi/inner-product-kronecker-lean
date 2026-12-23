import EpRigidity.Defs.Threshold
import EpRigidity.Defs.ModSym

/-!
# Section 7 of arXiv:2612.00720v7: the model `MOD_m^A ∘ AC⁰_d ∘ 𝒢`, eliminable accepting sets, the witness `f_r`

Source: Section 7 of the paper, paragraphs "Circuits" and "The witness", and the definition of eliminable sets
in Remark 3.4.

**Circuits** (Section 7): "A `MOD_m^A ∘ AC⁰_d ∘ 𝒢` circuit consists of one output gate
`[∑_j a_j z_j mod m ∈ A]`, with integer multiplicities `a_j`, above `d ≥ 0` layers of AND and OR gates
(negations free), above a bottom layer of gates from the family `𝒢` of [Williams, Section 6]: threshold and
exact threshold gates with arbitrary real weights, symmetric gates in which each literal occurs at most
`(n+S)^{c₀}` times, for a fixed `c₀`, conjunctions of affine parity constraints and their negations, and
rectangles. ... The size `S` counts all gates."

Formal reading (two parties, `x, y ∈ {0,1}^n`):
* bottom gates `BotGate n`: `thr`/`ethr` are the record's `AffForm.THR`/`ETHR`; `sym` is a symmetric
  function `φ` of the number of satisfied literal occurrences, with multiplicities `μ` per literal
  (`x_i`, `¬x_i`, `y_i`, `¬y_i`); `parity` is a conjunction of affine parity constraints over `𝔽₂`, or its
  complement; `rect` is `[x ∈ X ∧ y ∈ Y]`;
* AND/OR gates have levels `0, …, d-1` (layers `1, …, d`) and read possibly negated bottom gates and AND/OR
  gates of smaller level (so every gate has AND/OR depth at most `d`);
* the output gate reads every gate below it with an integer multiplicity (multiplicity `0` = no wire);
* the size counts the bottom gates, the AND/OR gates and the output gate;
* the literal bound of `𝒢` is the predicate `ModCirc.InG c₀`, which refers to the size.

**Eliminable accepting sets** (Remark 3.4): "Call the Chinese-remainder pattern of `A`
eliminable if repeatedly deleting slices of the current subgrid that lie entirely inside or entirely
outside `A` empties some coordinate."  Under `ℤ_m ≅ ∏_{p ∣ m} ℤ_{p^{v_p(m)}}` a slice is
`{ξ : ξ_p = a}`; here a slice is a pair `(p, a)` and the residue map is the cast `ℤ_m → ℤ_{p^{v_p(m)}}`.

**The witness** (Section 7): "For a prime `r` and `x, y ∈ ℤ_r^h`, given in binary with `b = ⌈log₂ r⌉`
bits per coordinate, so that `n = bh` bits go to each party, let `f_r(x,y) = [⟨x,y⟩ ≡ 0 (mod r)]`.
Correctness is required only on valid encodings."  Bit `t` of coordinate `i` is input bit
`finProdFinEquiv (t, i)` and has weight `2^t`.
-/

namespace EpRigidity.R1

open Finset

/-! ### Bottom gates -/

/-- The truth value of a literal: `pos = true` is the variable, `pos = false` its negation. -/
def litP (pos : Bool) (P : Prop) : Prop := if pos then P else ¬P

/-- An affine parity constraint `∑ u_i x_i + ∑ v_i y_i = c` over `𝔽₂`. -/
structure ParityCon (n : ℕ) where
  /-- coefficients on `x` -/
  u : Fin n → ZMod 2
  /-- coefficients on `y` -/
  v : Fin n → ZMod 2
  /-- right-hand side -/
  c : ZMod 2

/-- `x`, `y` satisfy the constraint. -/
def ParityCon.holds {n : ℕ} (P : ParityCon n) (x y : BVec n) : Prop :=
  (∑ i, P.u i * ((x i : ℕ) : ZMod 2)) + (∑ i, P.v i * ((y i : ℕ) : ZMod 2)) = P.c

/-- The bottom gate family `𝒢` of [Williams, §6] (Section 7). -/
inductive BotGate (n : ℕ)
  /-- threshold gate `[⟨a,x⟩ + ⟨b,y⟩ ≥ t]`, real weights -/
  | thr (L : AffForm n)
  /-- exact threshold gate `[⟨a,x⟩ + ⟨b,y⟩ = t]`, real weights -/
  | ethr (L : AffForm n)
  /-- symmetric gate `φ(#satisfied literal occurrences)`; `μxp i`, `μxn i`, `μyp i`, `μyn i` are the
  numbers of occurrences of `x_i`, `¬x_i`, `y_i`, `¬y_i` -/
  | sym (μxp μxn μyp μyn : Fin n → ℕ) (φ : ℕ → Bool)
  /-- conjunction of the affine parity constraints `cons`, complemented if `neg = true` -/
  | parity (k : ℕ) (cons : Fin k → ParityCon n) (neg : Bool)
  /-- combinatorial rectangle `[x ∈ X ∧ y ∈ Y]` -/
  | rect (X Y : Set (BVec n))

/-- Number of satisfied literal occurrences of a symmetric gate. -/
def symCount {n : ℕ} (μxp μxn μyp μyn : Fin n → ℕ) (x y : BVec n) : ℕ :=
  ∑ i, ((if x i = 1 then μxp i else μxn i) + (if y i = 1 then μyp i else μyn i))

/-- The value of a bottom gate. -/
def BotGate.val {n : ℕ} : BotGate n → BVec n → BVec n → Prop
  | .thr L, x, y => L.THR x y
  | .ethr L, x, y => L.ETHR x y
  | .sym μxp μxn μyp μyn φ, x, y => φ (symCount μxp μxn μyp μyn x y) = true
  | .parity _ cons neg, x, y => litP (!neg) (∀ j, (cons j).holds x y)
  | .rect X Y, x, y => x ∈ X ∧ y ∈ Y

/-- The literal bound of `𝒢`: in a symmetric gate every literal occurs at most `(n + S)^{c₀}` times
(`S` the size of the circuit); the other gates are unrestricted. -/
def BotGate.InG {n : ℕ} (c₀ S : ℕ) : BotGate n → Prop
  | .sym μxp μxn μyp μyn _ =>
      ∀ i, μxp i ≤ (n + S) ^ c₀ ∧ μxn i ≤ (n + S) ^ c₀ ∧ μyp i ≤ (n + S) ^ c₀ ∧
        μyn i ≤ (n + S) ^ c₀
  | _ => True

/-! ### `AC⁰_d ∘ 𝒢` circuits and the `MOD_m^A` output -/

/-- An `AC⁰_d ∘ 𝒢` circuit body: bottom gates and AND/OR gates of levels `< d` with possibly negated
inputs from bottom gates and from AND/OR gates of smaller level (`true` = unnegated wire). -/
structure Circ (n d : ℕ) where
  /-- number of bottom gates -/
  nb : ℕ
  /-- the bottom gates -/
  bot : Fin nb → BotGate n
  /-- number of AND/OR gates -/
  na : ℕ
  /-- level of an AND/OR gate (layer `lvl + 1`) -/
  lvl : Fin na → Fin d
  /-- `true` for AND, `false` for OR -/
  isAnd : Fin na → Bool
  /-- inputs from bottom gates, with polarity -/
  inB : Fin na → Finset (Fin nb × Bool)
  /-- inputs from AND/OR gates, with polarity -/
  inA : Fin na → Finset (Fin na × Bool)
  /-- AND/OR inputs come from smaller levels -/
  inA_lt : ∀ g q, q ∈ inA g → (lvl q.1 : ℕ) < lvl g

namespace Circ

variable {n d : ℕ} (C : Circ n d)

/-- Values of the AND/OR gates, computed with `k` rounds (exact once `k > lvl g`). -/
def aoVal (x y : BVec n) : ℕ → Fin C.na → Prop
  | 0, _ => False
  | k + 1, g =>
      if C.isAnd g = true then
        (∀ p ∈ C.inB g, litP p.2 ((C.bot p.1).val x y)) ∧
          (∀ q ∈ C.inA g, litP q.2 (aoVal x y k q.1))
      else
        (∃ p ∈ C.inB g, litP p.2 ((C.bot p.1).val x y)) ∨
          (∃ q ∈ C.inA g, litP q.2 (aoVal x y k q.1))

/-- The value of a gate below the output: bottom gates, then AND/OR gates (`d` rounds suffice). -/
def val (x y : BVec n) : Fin C.nb ⊕ Fin C.na → Prop :=
  Sum.elim (fun j => (C.bot j).val x y) (fun g => C.aoVal x y d g)

end Circ

/-- A `MOD_m^A ∘ AC⁰_d ∘ 𝒢` circuit: a body with an output gate `[∑_j a_j z_j mod m ∈ A]`. -/
structure ModCirc (n d m : ℕ) extends Circ n d where
  /-- integer multiplicities of the gates below the output -/
  a : Fin nb ⊕ Fin na → ℤ
  /-- the accepting set -/
  A : Set (ZMod m)

namespace ModCirc

variable {n d m : ℕ} (C : ModCirc n d m)

open Classical in
/-- The output `[∑_j a_j z_j mod m ∈ A]`. -/
def out (x y : BVec n) : Prop :=
  (∑ j, (C.a j : ZMod m) * (if C.val x y j then (1 : ZMod m) else 0)) ∈ C.A

/-- The size: all gates, including the output gate. -/
def size : ℕ := C.nb + C.na + 1

/-- The bottom gates lie in `𝒢` with literal bound `(n + S)^{c₀}`. -/
def InG (c₀ : ℕ) : Prop := ∀ j, (C.bot j).InG c₀ C.size

/-- The circuit computes `f` on the inputs with `valid x` and `valid y`. -/
def Computes (valid : BVec n → Prop) (f : BVec n → BVec n → Prop) : Prop :=
  ∀ x y, valid x → valid y → (C.out x y ↔ f x y)

end ModCirc

/-! ### Eliminable accepting sets -/

/-- `p^{v_p(m)}`, the maximal power of `p` dividing `m`. -/
def ppow (m p : ℕ) : ℕ := p ^ m.factorization p

/-- The residue `ξ_p = x mod p^{v_p(m)}` of `x ∈ ℤ_m`. -/
def res (m p : ℕ) : ZMod m →+* ZMod (ppow m p) :=
  ZMod.castHom (Nat.ordProj_dvd m p) (ZMod (ppow m p))

/-- A slice `{ξ : ξ_p = a}`: a prime factor `p` of `m` and a residue `a` modulo `p^{v_p(m)}`. -/
abbrev Slice (m : ℕ) := Σ p : m.primeFactors, ZMod (ppow m p)

/-- `x` lies in the subgrid left after deleting the slices in `D`. -/
def InSubgrid {m : ℕ} (D : List (Slice m)) (x : ZMod m) : Prop :=
  ∀ s ∈ D, res m s.1 x ≠ s.2

/-- Each slice, intersected with the subgrid left by the earlier deletions, lies inside `A` or
outside `A`. -/
def ValidElim {m : ℕ} (A : Set (ZMod m)) (L : List (Slice m)) : Prop :=
  ∀ (t : ℕ) (ht : t < L.length),
    (∀ x, InSubgrid (L.take t) x → res m (L[t]'ht).1 x = (L[t]'ht).2 → x ∈ A) ∨
      (∀ x, InSubgrid (L.take t) x → res m (L[t]'ht).1 x = (L[t]'ht).2 → x ∉ A)

/-- The deletions empty some coordinate: every residue modulo some `p^{v_p(m)}` is deleted. -/
def EmptiesCoord {m : ℕ} (L : List (Slice m)) : Prop :=
  ∃ p : m.primeFactors, ∀ a : ZMod (ppow m p), (⟨p, a⟩ : Slice m) ∈ L

/-- `A ⊆ ℤ_m` is eliminable (Remark 3.4). -/
def Eliminable (m : ℕ) (A : Set (ZMod m)) : Prop :=
  ∃ L : List (Slice m), ValidElim A L ∧ EmptiesCoord L

/-! ### The witness `f_r` -/

/-- `b = ⌈log₂ r⌉` bits per coordinate. -/
def bitsPer (r : ℕ) : ℕ := Nat.clog 2 r

/-- Coordinate `i` of an input `x ∈ {0,1}^{bh}`: `∑_{t<b} 2^t x_{(t,i)}`. -/
def decode {b h : ℕ} (x : BVec (b * h)) (i : Fin h) : ℕ :=
  ∑ t : Fin b, 2 ^ (t : ℕ) * (x (finProdFinEquiv (t, i)) : ℕ)

/-- A valid encoding of an element of `ℤ_r^h`: every coordinate is `< r`. -/
def ValidEnc (r : ℕ) {b h : ℕ} (x : BVec (b * h)) : Prop := ∀ i, decode x i < r

/-- `f_r(x, y) = [⟨x, y⟩ ≡ 0 (mod r)]` on encodings (`b` bits per coordinate, `h` coordinates). -/
def fR (r : ℕ) {b h : ℕ} (x y : BVec (b * h)) : Prop :=
  (∑ i, decode x i * decode y i) % r = 0

end EpRigidity.R1
