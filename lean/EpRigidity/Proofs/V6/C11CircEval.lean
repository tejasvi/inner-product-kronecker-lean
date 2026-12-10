import EpRigidity.Defs.Networks

/-!
# Evaluation of Boolean circuits

Facts about the evaluation of the Boolean circuits of `EpRigidity.Defs.Networks`, used to turn
circuits into networks and to reduce problems to one another.

* `gate_val`: in a well-formed circuit, the value of gate `j` is its function applied to the values
  of its sources, read off the list of all gate values.
* `circMap`: renaming the inputs; the renamed circuit evaluates the original one on the composed
  input, and has the renamed topology.
* `foldOr`: appending `m` gates `lo k ∨ hi k` that read sources of a circuit and output them.
* `testBit_binVal`, `binVal_bits`, `binVal_onehot`: binary digits of `binVal`; the digits of
  `s < 2^m` have the value `s`; the unit vector `e_s` has the value `2^s`.
* `fold_shift`: for `s, k ∈ ℤ/n`, the non-cyclic shift `c_j = x_{j−s}` (`s ≤ j < s + n`, else `0`)
  satisfies `c_k ∨ c_{k+n} = x_{(k−s) mod n}`.
-/

open Finset

namespace EpRigidity

namespace C11Circ

variable {ι : Type}

/-! ## Gate values -/

theorem evalBoolGates_append (x : ι → Bool) (acc : List Bool) (l₁ l₂ : List (BoolGate ι)) :
    evalBoolGates x acc (l₁ ++ l₂) = evalBoolGates x (evalBoolGates x acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem evalBoolGates_length (x : ι → Bool) (acc : List Bool) (gs : List (BoolGate ι)) :
    (evalBoolGates x acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalBoolGates]
  | cons g gs ih => simp [evalBoolGates, ih]; omega

theorem evalBoolGates_prefix (x : ι → Bool) (acc : List Bool) (gs : List (BoolGate ι)) :
    acc <+: evalBoolGates x acc gs := by
  induction gs generalizing acc with
  | nil => exact List.prefix_refl _
  | cons g gs ih => exact (List.prefix_append _ _).trans (ih _)

/-- Reading an entry below the length of a prefix. -/
theorem getD_of_prefix {L₁ L₂ : List Bool} (h : L₁ <+: L₂) {i : ℕ} (hi : i < L₁.length) :
    L₂.getD i false = L₁.getD i false := by
  obtain ⟨t, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

theorem BoolSrc.Valid.mono {s : BoolSrc ι} {b b' : ℕ} (h : s.Valid b) (hb : b ≤ b') :
    s.Valid b' := by
  cases s with
  | inp _ => trivial
  | const _ => trivial
  | gate i => exact lt_of_lt_of_le (show i < b from h) hb

/-- A source valid at `b` has the same value on two lists of gate values when the first is a prefix
of the second of length at least `b`. -/
theorem BoolSrc.val_of_prefix (x : ι → Bool) {L₁ L₂ : List Bool} (h : L₁ <+: L₂) {b : ℕ}
    (hb : b ≤ L₁.length) {s : BoolSrc ι} (hs : s.Valid b) : s.val x L₁ = s.val x L₂ := by
  cases s with
  | inp _ => rfl
  | const _ => rfl
  | gate i => exact (getD_of_prefix h (lt_of_lt_of_le (show i < b from hs) hb)).symm

/-- The value of a gate in the middle of the list: it is computed from the values of the gates
before it. -/
theorem evalBoolGates_getD_mid (x : ι → Bool) (acc : List Bool) (l₁ : List (BoolGate ι))
    (g : BoolGate ι) (l₂ : List (BoolGate ι)) :
    (evalBoolGates x acc (l₁ ++ g :: l₂)).getD (acc.length + l₁.length) false =
      g.fn fun i => (g.src i).val x (evalBoolGates x acc l₁) := by
  rw [evalBoolGates_append]
  set A := evalBoolGates x acc l₁ with hA
  have hlen : A.length = acc.length + l₁.length := evalBoolGates_length _ _ _
  show (evalBoolGates x (A ++ [g.fn fun i => (g.src i).val x A]) l₂).getD _ false = _
  rw [getD_of_prefix (evalBoolGates_prefix _ _ _) (by simp [hlen]), ← hlen]
  simp

/-- **Gate values.** In a well-formed circuit, the value of gate `j` is its function applied to the
values of its sources. -/
theorem gate_val {o : Type} (C : BoolCircuit ι o) (hC : C.WF) (x : ι → Bool) (j : ℕ)
    (hj : j < C.gates.length) :
    (evalBoolGates x [] C.gates).getD j false =
      (C.gates[j]'hj).fn fun i => ((C.gates[j]'hj).src i).val x (evalBoolGates x [] C.gates) := by
  have hsplit : C.gates = C.gates.take j ++ (C.gates[j]'hj) :: C.gates.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hlen : (C.gates.take j).length = j := by simp [Nat.min_eq_left hj.le]
  have key := evalBoolGates_getD_mid x [] (C.gates.take j) (C.gates[j]'hj) (C.gates.drop (j + 1))
  rw [← hsplit, hlen] at key
  simp only [List.length_nil, Nat.zero_add] at key
  rw [key]
  congr 1
  funext i
  have hpre : evalBoolGates x [] (C.gates.take j) <+: evalBoolGates x [] C.gates := by
    conv_rhs => rw [hsplit, evalBoolGates_append]
    exact evalBoolGates_prefix _ _ _
  exact BoolSrc.val_of_prefix x hpre (by rw [evalBoolGates_length]; simp [hlen]) (hC.1 j hj i)

/-- Gate values, with the gate given by `getElem?`. -/
theorem gate_val' {o : Type} (C : BoolCircuit ι o) (hC : C.WF) (x : ι → Bool) (j : ℕ)
    (g : BoolGate ι) (hg : C.gates[j]? = some g) :
    (evalBoolGates x [] C.gates).getD j false =
      g.fn fun i => (g.src i).val x (evalBoolGates x [] C.gates) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hg
  exact gate_val C hC x j hj

/-! ## Renaming the inputs -/

variable {ι' : Type}

/-- Renaming the input of a source. -/
def srcMap (f : ι → ι') : BoolSrc ι → BoolSrc ι'
  | .inp i => .inp (f i)
  | .const b => .const b
  | .gate j => .gate j

/-- Renaming the inputs of a gate. -/
def gateMap (f : ι → ι') (g : BoolGate ι) : BoolGate ι' :=
  ⟨g.arity, fun i => srcMap f (g.src i), g.fn⟩

/-- Renaming the inputs of a circuit. -/
def circMap {o : Type} (f : ι → ι') (C : BoolCircuit ι o) : BoolCircuit ι' o :=
  ⟨C.gates.map (gateMap f), fun r => srcMap f (C.out r)⟩

/-- Renaming the inputs of a topology. -/
def topoMap {o : Type} (f : ι → ι')
    (T : List (Σ j : ℕ, Fin j → BoolSrc ι) × (o → BoolSrc ι)) :
    List (Σ j : ℕ, Fin j → BoolSrc ι') × (o → BoolSrc ι') :=
  (T.1.map fun p => ⟨p.1, fun i => srcMap f (p.2 i)⟩, fun r => srcMap f (T.2 r))

theorem srcMap_val (f : ι → ι') (x : ι' → Bool) (vals : List Bool) (s : BoolSrc ι) :
    (srcMap f s).val x vals = s.val (x ∘ f) vals := by
  cases s <;> rfl

theorem srcMap_valid (f : ι → ι') (b : ℕ) (s : BoolSrc ι) : (srcMap f s).Valid b ↔ s.Valid b := by
  cases s <;> exact Iff.rfl

theorem evalBoolGates_map (f : ι → ι') (x : ι' → Bool) (acc : List Bool) (gs : List (BoolGate ι)) :
    evalBoolGates x acc (gs.map (gateMap f)) = evalBoolGates (x ∘ f) acc gs := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalBoolGates]
    rw [ih]
    simp only [gateMap, srcMap_val]

theorem circMap_eval {o : Type} (f : ι → ι') (C : BoolCircuit ι o) (x : ι' → Bool) :
    (circMap f C).eval x = C.eval (x ∘ f) := by
  funext r
  simp only [BoolCircuit.eval, circMap, evalBoolGates_map, srcMap_val]

theorem circMap_size {o : Type} (f : ι → ι') (C : BoolCircuit ι o) :
    (circMap f C).size = C.size := by
  simp [circMap, BoolCircuit.size]

theorem circMap_WF {o : Type} (f : ι → ι') (C : BoolCircuit ι o) (hC : C.WF) :
    (circMap f C).WF := by
  have hlen : (circMap f C).gates.length = C.gates.length := by simp [circMap]
  refine ⟨fun j hj => ?_, fun r => ?_⟩
  · have hj' : j < C.gates.length := hlen ▸ hj
    have key : ∀ g' : BoolGate ι', g' = gateMap f (C.gates[j]'hj') →
        ∀ i : Fin g'.arity, (g'.src i).Valid j := by
      rintro g' rfl i
      exact (srcMap_valid f _ _).2 (hC.1 j hj' i)
    exact key _ (List.getElem_map _)
  · show (srcMap f (C.out r)).Valid _
    rw [hlen]
    exact (srcMap_valid f _ _).2 (hC.2 r)

theorem circMap_fanIn {o : Type} (f : ι → ι') (C : BoolCircuit ι o) {k : ℕ} (hC : C.FanInLE k) :
    (circMap f C).FanInLE k := by
  intro g hg
  simp only [circMap, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact hC g' hg'

theorem circMap_topology {o : Type} (f : ι → ι') (C : BoolCircuit ι o) :
    (circMap f C).topology = topoMap f C.topology := by
  simp [circMap, topoMap, BoolCircuit.topology, gateMap, Function.comp_def]

/-! ## Appending a layer of disjunctions -/

/-- Append to `M` the `m` gates `lo k ∨ hi k` (fan-in two), the output `k` reading the `k`-th of
them. -/
def foldOr {o : Type} (M : BoolCircuit ι o) {m : ℕ} (lo hi : Fin m → BoolSrc ι) :
    BoolCircuit ι (Fin m) :=
  ⟨M.gates ++ List.ofFn (fun k : Fin m =>
      (⟨2, ![lo k, hi k], fun v => v 0 || v 1⟩ : BoolGate ι)),
    fun k => .gate (M.gates.length + k)⟩

theorem foldOr_size {o : Type} (M : BoolCircuit ι o) {m : ℕ} (lo hi : Fin m → BoolSrc ι) :
    (foldOr M lo hi).size = M.size + m := by
  simp [foldOr, BoolCircuit.size]

theorem foldOr_WF {o : Type} (M : BoolCircuit ι o) (hM : M.WF) {m : ℕ} (lo hi : Fin m → BoolSrc ι)
    (hlo : ∀ k, (lo k).Valid M.gates.length) (hhi : ∀ k, (hi k).Valid M.gates.length) :
    (foldOr M lo hi).WF := by
  refine ⟨fun j hj => ?_, fun k => ?_⟩
  · have hg : (foldOr M lo hi).gates[j]? = some ((foldOr M lo hi).gates[j]'hj) :=
      List.getElem?_eq_getElem hj
    generalize (foldOr M lo hi).gates[j]'hj = g at hg ⊢
    intro i
    simp only [foldOr] at hg
    by_cases hjM : j < M.gates.length
    · rw [List.getElem?_append_left hjM, List.getElem?_eq_getElem hjM, Option.some_inj] at hg
      subst hg
      exact hM.1 j hjM i
    · have hle : M.gates.length ≤ j := not_lt.1 hjM
      rw [List.getElem?_append_right hle, List.getElem?_ofFn] at hg
      split_ifs at hg with h
      rw [Option.some_inj] at hg
      subst hg
      refine BoolSrc.Valid.mono ?_ hle
      fin_cases i
      · exact hlo _
      · exact hhi _
  · show M.gates.length + k < (M.gates ++ _).length
    simp

theorem foldOr_fanIn {o : Type} (M : BoolCircuit ι o) {m : ℕ} (lo hi : Fin m → BoolSrc ι) {k : ℕ}
    (hM : M.FanInLE k) (hk : 2 ≤ k) : (foldOr M lo hi).FanInLE k := by
  intro g hg
  simp only [foldOr, List.mem_append, List.mem_ofFn] at hg
  rcases hg with hg | ⟨_, rfl⟩
  · exact hM g hg
  · exact hk

theorem foldOr_eval {o : Type} (M : BoolCircuit ι o) (hM : M.WF) {m : ℕ}
    (lo hi : Fin m → BoolSrc ι)
    (hlo : ∀ k, (lo k).Valid M.gates.length) (hhi : ∀ k, (hi k).Valid M.gates.length)
    (x : ι → Bool) (k : Fin m) :
    (foldOr M lo hi).eval x k =
      ((lo k).val x (evalBoolGates x [] M.gates) || (hi k).val x (evalBoolGates x [] M.gates)) := by
  have hWF := foldOr_WF M hM lo hi hlo hhi
  have hget : (foldOr M lo hi).gates[M.gates.length + (k : ℕ)]? =
      some (⟨2, ![lo k, hi k], fun v => v 0 || v 1⟩ : BoolGate ι) := by
    simp only [foldOr]
    rw [List.getElem?_append_right (by omega), List.getElem?_ofFn]
    simp
  show (evalBoolGates x [] (foldOr M lo hi).gates).getD (M.gates.length + k) false = _
  rw [gate_val' _ hWF x _ _ hget]
  have hpre : evalBoolGates x [] M.gates <+: evalBoolGates x [] (foldOr M lo hi).gates := by
    simp only [foldOr]
    rw [evalBoolGates_append]
    exact evalBoolGates_prefix _ _ _
  have hlen : M.gates.length ≤ (evalBoolGates x [] M.gates).length := by
    rw [evalBoolGates_length]; simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← BoolSrc.val_of_prefix x hpre hlen (hlo k), ← BoolSrc.val_of_prefix x hpre hlen (hhi k)]

/-! ## Binary values -/

theorem binVal_castSucc {m : ℕ} (b : Fin (m + 1) → Bool) :
    binVal b = binVal (fun i : Fin m => b i.castSucc) + if b (Fin.last m) then 2 ^ m else 0 := by
  simp only [binVal]
  rw [Fin.sum_univ_castSucc]
  simp

theorem binVal_lt {m : ℕ} (b : Fin m → Bool) : binVal b < 2 ^ m := by
  induction m with
  | zero => simp [binVal]
  | succ m ih =>
    rw [binVal_castSucc, pow_succ]
    have := ih (fun i => b i.castSucc)
    split_ifs <;> omega

/-- The binary digits of `binVal b`. -/
theorem testBit_binVal {m : ℕ} (b : Fin m → Bool) (i : ℕ) :
    (binVal b).testBit i = if h : i < m then b ⟨i, h⟩ else false := by
  induction m generalizing i with
  | zero => simp [binVal]
  | succ m ih =>
    rw [binVal_castSucc]
    have hlt := binVal_lt (fun j : Fin m => b j.castSucc)
    set X := binVal (fun j : Fin m => b j.castSucc)
    have ihX := ih (fun j : Fin m => b j.castSucc) i
    by_cases hb : b (Fin.last m)
    · simp only [hb, ↓reduceIte]
      rw [add_comm]
      rcases lt_trichotomy i m with h | rfl | h
      · rw [Nat.testBit_two_pow_add_gt h, ihX, dite_eq_left h, dite_eq_left (by omega)]
        rfl
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hlt, dite_eq_left (by omega)]
        simp only [Bool.not_false]
        exact hb.symm
      · rw [dite_eq_right (by omega)]
        apply Nat.testBit_eq_false_of_lt
        calc 2 ^ m + X < 2 ^ m + 2 ^ m := by omega
          _ = 2 ^ (m + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [ihX]
      by_cases him : i < m
      · rw [dite_eq_left him, dite_eq_left (by omega)]
        rfl
      · rw [dite_eq_right him]
        by_cases him' : i = m
        · subst him'
          rw [dite_eq_left (by omega)]
          simp only [Bool.not_eq_true] at hb
          exact hb.symm
        · rw [dite_eq_right (by omega)]

/-- The binary digits of `s < 2^m` have the value `s`. -/
theorem binVal_bits {m s : ℕ} (hs : s < 2 ^ m) : binVal (fun i : Fin m => s.testBit i) = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_binVal]
  split_ifs with h
  · rfl
  · exact (Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h)))).symm

/-- The unit vector `e_s` has the value `2^s`. -/
theorem binVal_onehot {m : ℕ} (s : Fin m) : binVal (fun j => decide (j = s)) = 2 ^ (s : ℕ) := by
  simp [binVal]

/-! ## Folding the non-cyclic shift -/

/-- The non-cyclic shift of `x` by `s`: `x_{j−s}` for `s ≤ j < s + n`, and `0` otherwise. -/
def ncShift {n : ℕ} (s : Fin n) (x : Fin n → Bool) (j : ℕ) : Bool :=
  if h : (s : ℕ) ≤ j ∧ j < s + n then x ⟨j - s, by omega⟩ else false

theorem fold_shift {n : ℕ} (s k : Fin n) (x : Fin n → Bool) :
    (ncShift s x k || ncShift s x (k + n)) = shiftVec s x k := by
  unfold ncShift shiftVec
  by_cases hsk : (s : ℕ) ≤ k
  · rw [dite_eq_left ⟨hsk, by omega⟩, dite_eq_right (by omega), Bool.or_false]
    congr 1
    ext
    rw [Fin.sub_val_of_le (Fin.le_def.2 hsk)]
  · rw [dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩, Bool.false_or]
    congr 1
    ext
    rw [Fin.val_sub]
    simp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

end C11Circ

end EpRigidity
