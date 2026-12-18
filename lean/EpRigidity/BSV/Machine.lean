import Mathlib

/-!
# Paper I, Appendix B: multitape Turing machines, records and the record predicates

* `TM k`: a deterministic Turing machine with `k ≥ 1` one-way infinite tapes over a finite alphabet
  containing `0, 1, #, ⊔`; all heads start on cell `0` in state `q₀`; a step reads the `k` scanned
  symbols, applies `δ : Q × Γ^k → Q × Γ^k × {−1, 0, 1}^k`, writes and moves, a head on cell `0`
  told to move by `−1` staying. The halting states are fixed by `δ`.
* `TM.init x y`: tape 1 (index `0`) holds `x # y` followed by blanks, the other tapes are blank.
  `TM.Accepts x y T`: the state after `T` steps is `q_acc`.
* `Record`: a timestamp, the states before and after the step, and for each tape the position,
  the symbols read and written and the move. `WF`, `STEP`, `INIT`, `TIME`, `RDOK`, `MEM` are the
  predicates of Appendix B ("Records"); the ranges `ts, pos_i ∈ [0, T−1]` of the record fields are
  part of `WF`.
-/

namespace EpRigidity.BSV

/-- Head moves `−1, 0, +1`. -/
inductive Move
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- The new position: `p + mv`, except that `−1` at `0` gives `0`. -/
def Move.apply : Move → ℕ → ℕ
  | .left, p => p - 1
  | .stay, p => p
  | .right, p => p + 1

/-- A deterministic multitape Turing machine (Appendix B, "Model"). -/
structure TM (k : ℕ) where
  Q : Type
  Γ : Type
  [instFQ : Fintype Q]
  [instDQ : DecidableEq Q]
  [instFΓ : Fintype Γ]
  [instDΓ : DecidableEq Γ]
  q₀ : Q
  qacc : Q
  qrej : Q
  zero : Γ
  one : Γ
  hash : Γ
  blank : Γ
  δ : Q → (Fin k → Γ) → Q × (Fin k → Γ) × (Fin k → Move)
  δ_acc : ∀ a, δ qacc a = (qacc, a, fun _ => .stay)
  δ_rej : ∀ a, δ qrej a = (qrej, a, fun _ => .stay)

attribute [instance] TM.instFQ TM.instDQ TM.instFΓ TM.instDΓ

variable {k : ℕ}

/-- A configuration: the state, the head positions and the tape contents. -/
structure Config (M : TM k) where
  q : M.Q
  pos : Fin k → ℕ
  tape : Fin k → ℕ → M.Γ

namespace TM

variable (M : TM k)

/-- The symbol of a bit. -/
def bitSym (b : Bool) : M.Γ := if b then M.one else M.zero

/-- The scanned symbols. -/
def scan (c : Config M) : Fin k → M.Γ := fun i => c.tape i (c.pos i)

/-- One step. -/
def step (c : Config M) : Config M :=
  { q := (M.δ c.q (M.scan c)).1
    pos := fun i => ((M.δ c.q (M.scan c)).2.2 i).apply (c.pos i)
    tape := fun i => Function.update (c.tape i) (c.pos i) ((M.δ c.q (M.scan c)).2.1 i) }

/-- The configuration after `t` steps. -/
def run (c : Config M) (t : ℕ) : Config M := M.step^[t] c

/-- The initial content of cell `p` of tape 1 on input `(x, y)`: `x_p` for `p < n`, `#` for
`p = n`, `y_{p−n−1}` for `n < p ≤ n + T`, blank after. -/
def tape1 {n T : ℕ} (x : Fin n → Bool) (y : Fin T → Bool) (p : ℕ) : M.Γ :=
  if h : p < n then M.bitSym (x ⟨p, h⟩)
  else if p = n then M.hash
  else if h' : p - n - 1 < T then M.bitSym (y ⟨p - n - 1, h'⟩)
  else M.blank

/-- The initial configuration on `(x, y)`: tape 1 (index `0`) holds `x # y`, the other tapes are
blank; all heads on cell `0`; state `q₀`. -/
def init {n T : ℕ} (hk : 0 < k) (x : Fin n → Bool) (y : Fin T → Bool) : Config M :=
  { q := M.q₀
    pos := fun _ => 0
    tape := fun i p => if i = ⟨0, hk⟩ then M.tape1 x y p else M.blank }

/-- `M(x, y)` accepts: the state after `T` steps is `q_acc`. -/
def Accepts {n T : ℕ} (hk : 0 < k) (x : Fin n → Bool) (y : Fin T → Bool) : Prop :=
  (M.run (M.init hk x y) T).q = M.qacc

end TM

/-- A record (Appendix B, "Records"): the timestamp, the state before and after the step, and for
each tape the position before the step, the symbols read and written and the move. -/
@[ext] structure Record (M : TM k) where
  ts : ℕ
  q : M.Q
  q' : M.Q
  pos : Fin k → ℕ
  rd : Fin k → M.Γ
  wr : Fin k → M.Γ
  mv : Fin k → Move

namespace Record

variable {M : TM k} (T : ℕ)

/-- `WF(A)`: the fields are in range and `(q', wr, mv) = δ(q, rd)`. -/
def WF (A : Record M) : Prop :=
  A.ts < T ∧ (∀ i, A.pos i < T) ∧ M.δ A.q A.rd = (A.q', A.wr, A.mv)

/-- `STEP(A, B)`: `q(B) = q'(A)` and `pos_i(B) = pos_i(A) + mv_i(A)` (with `−1` at `0` giving `0`). -/
def STEP (A B : Record M) : Prop :=
  B.q = A.q' ∧ ∀ i, B.pos i = (A.mv i).apply (A.pos i)

/-- `INIT(B)`: `q(B) = q₀` and all positions are `0`. -/
def INIT (B : Record M) : Prop :=
  B.q = M.q₀ ∧ ∀ i, B.pos i = 0

/-- `TIME(A, B)`. -/
def TIME (A B : Record M) : Prop :=
  WF T A ∧ WF T B ∧
    ((A.ts ≠ T - 1 ∧ B.ts = A.ts + 1 ∧ STEP A B) ∨
      (A.ts = T - 1 ∧ B.ts = 0 ∧ INIT B ∧ A.q' = M.qacc))

/-- The symbols allowed in cell `p` of tape `i` at the start: on tape 1, `x_p` for `p < n`, `#` for
`p = n`, any symbol in `{0, 1}` for `n < p ≤ n + T`, blank after; blank on the other tapes. -/
def InitAllowed {n : ℕ} (hk : 0 < k) (x : Fin n → Bool) (i : Fin k) (p : ℕ) (a : M.Γ) : Prop :=
  if i = ⟨0, hk⟩ then
    (if h : p < n then a = M.bitSym (x ⟨p, h⟩)
     else if p = n then a = M.hash
     else if p ≤ n + T then (a = M.zero ∨ a = M.one)
     else a = M.blank)
  else a = M.blank

/-- `RDOK_i(B)`: the symbol read on tape `i` is allowed by the initial content of its cell. -/
def RDOK {n : ℕ} (hk : 0 < k) (x : Fin n → Bool) (i : Fin k) (B : Record M) : Prop :=
  InitAllowed T hk x i (B.pos i) (B.rd i)

/-- `key_i(A) < key_i(B)` for `key_i = (pos_i, ts)` ordered lexicographically. -/
def KeyLT (i : Fin k) (A B : Record M) : Prop :=
  A.pos i < B.pos i ∨ (A.pos i = B.pos i ∧ A.ts < B.ts)

/-- `MEM_i(A, B)`: either `ts(B) = 0` and `RDOK_i(B)`, or `ts(B) ≠ 0`, `key_i(B) > key_i(A)`, and
`rd_i(B) = wr_i(A)` if `pos_i(B) = pos_i(A)`, `RDOK_i(B)` otherwise. -/
def MEM {n : ℕ} (hk : 0 < k) (x : Fin n → Bool) (i : Fin k) (A B : Record M) : Prop :=
  (B.ts = 0 ∧ RDOK T hk x i B) ∨
    (B.ts ≠ 0 ∧ KeyLT i A B ∧
      (if B.pos i = A.pos i then B.rd i = A.wr i else RDOK T hk x i B))

end Record

/-- **The checks of the trace lemma (Lemma B.2 (ii)).** Records `R(ξ)`, `ξ ∈ {0,1}^ℓ`, and
permutations `σ₀, …, σ_k` with `TIME(R(ξ), R(σ₀ ξ))` and `MEM_i(R(ξ), R(σ_i ξ))` for all `ξ`, `i`. -/
def TraceChecks {M : TM k} {n ℓ : ℕ} (hk : 0 < k) (x : Fin n → Bool)
    (R : (Fin ℓ → Bool) → Record M) (σ : Fin (k + 1) → Equiv.Perm (Fin ℓ → Bool)) : Prop :=
  ∀ ξ, Record.TIME (2 ^ ℓ) (R ξ) (R (σ 0 ξ)) ∧
    ∀ i : Fin k, Record.MEM (2 ^ ℓ) hk x i (R ξ) (R (σ i.succ ξ))

end EpRigidity.BSV
