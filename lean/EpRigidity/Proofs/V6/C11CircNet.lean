import EpRigidity.Proofs.V6.C11CircEval
import EpRigidity.Proofs.V6.C11CircNetGraph
import EpRigidity.Proofs.V6.C11NetShift

/-!
# From circuits to networks realizing every cyclic shift (Corollary 5.31 (a), (c))

Let `T` be a topology of fan-in at most `K` with inputs `Fin n ⊕ κ` (data inputs and *parameters*)
and `n` outputs, and suppose that for every `s ∈ ℤ/n` some well-formed circuit with topology `T`
and some assignment of the parameters compute `shift_s` of the data inputs. The multigraph
`circGraph (topoKey K T)` (copy vertices replace fan-out) has maximum degree at most `K + 3` and
`n + |κ| + (2 + g) + (gK + n)` vertices, `g` the number of gates. For each `s`, the functional
network of the circuit for `s` has, at a gate, the indicator that the outgoing wire carries the gate
function of the incoming wires; at a copy vertex, equality; at a data input, equality with its
external bit; at a parameter or a constant, the constant value; at the copy vertex of the output
`k`, equality of its external bit with the incoming wire. Its contraction is
`∑_w e_w ⊗ e_{C(w)} = ∑_w e_w ⊗ e_{shift_s(w)}` (`circNet_contract`, `shiftTensor_eq`). Hence
the network bound of Theorem 5.28 with `D = K + 3` (`NetShift.netshift_width`, from the price
comparison and the conclusions `PlaceConcl` of Lemma 5.25) bounds the number of vertices from below
(`core_bound`), and a linear
number of extra vertices is absorbed for large `n` (`absorb`; the conclusion of `master` is
`MasterProp K c n`: at most `g + n` gates and at most `n` parameters force `c n √(log n) ≤ g`).

* `shift_of_master`, `topo_of_master`: Corollary 5.31 (a) and (c) for fan-in `K` from `MasterProp`
  at a fan-in `K' ≥ K`; for `SHIFT_n` the shift bits are the parameters, assigned the binary digits
  of `s`; a topology computing every `shift_s` with gate functions depending on `s` has no
  parameters.
* `shift_lower`: from the price comparison and the conclusions of Lemma 5.25, for every fan-in `K`
  there are `c > 0` and `n₀` such that for
  `n ≥ n₀` every circuit of fan-in at most `K` computing `SHIFT_n`, and every such topology of
  fan-in at most `K`, has at least `c n √(log n)` gates.
-/

open Finset

namespace EpRigidity

namespace C11Circ

variable {n : ℕ} {κ : Type}

/-- Topologies of circuits with inputs `Fin n ⊕ κ` and `n` outputs. -/
abbrev Topo (n : ℕ) (κ : Type) : Type :=
  List (Σ j : ℕ, Fin j → BoolSrc (Fin n ⊕ κ)) × (Fin n → BoolSrc (Fin n ⊕ κ))

/-- The node read by a source, for a slot that may read the gates below `b` (other gates, which do
not occur in well-formed circuits, are replaced by the constant `0`). -/
def nodeAt (g b : ℕ) : BoolSrc (Fin n ⊕ κ) → Nd n κ g
  | .inp i => .inl i
  | .const c => .inr (.inl c)
  | .gate j => if h : j < b ∧ j < g then .inr (.inr ⟨j, h.2⟩) else .inr (.inl false)

theorem nodeAt_gate_lt {g b : ℕ} {s : BoolSrc (Fin n ⊕ κ)} {j : Fin g}
    (h : nodeAt g b s = .inr (.inr j)) : (j : ℕ) < b := by
  cases s with
  | inp i => simp [nodeAt] at h
  | const c => simp [nodeAt] at h
  | gate j' =>
    simp only [nodeAt] at h
    split_ifs at h with hj
    · simp only [Sum.inr.injEq] at h
      rw [← h]
      exact hj.1
    · simp at h

/-- The key of a slot of the topology `T`: the node read by the slot. -/
def topoKey (K : ℕ) (T : Topo n κ) : Sl n K T.1.length → Nd n κ T.1.length
  | .inl (j, i) =>
    if h : (i : ℕ) < (T.1[(j : ℕ)]'j.2).1 then
      nodeAt T.1.length j ((T.1[(j : ℕ)]'j.2).2 ⟨i, h⟩)
    else .inr (.inl false)
  | .inr k => nodeAt T.1.length T.1.length (T.2 k)

/-- Gates read only earlier gates. -/
theorem topoKey_rank (K : ℕ) (T : Topo n κ) (p : Sl n K T.1.length) (j : Fin T.1.length)
    (h : topoKey K T p = .inr (.inr j)) : K * ((j : ℕ) + 1) ≤ code p := by
  rcases p with ⟨j', i⟩ | k
  · simp only [topoKey] at h
    split_ifs at h with hi
    · have hlt := nodeAt_gate_lt h
      rw [code_inl]
      dsimp only
      have : K * ((j : ℕ) + 1) ≤ K * j' := Nat.mul_le_mul_left _ hlt
      omega
    · simp at h
  · simp only [topoKey] at h
    have hlt := nodeAt_gate_lt h
    rw [code_inr]
    have : K * ((j : ℕ) + 1) ≤ K * T.1.length := Nat.mul_le_mul_left _ hlt
    rw [mul_comm K T.1.length] at this
    omega

/-! ## The network of a circuit -/

/-- The gate function of gate `j` on `K` input bits (bits beyond the fan-in are ignored). -/
def gfn (C : BoolCircuit (Fin n ⊕ κ) (Fin n)) (K j : ℕ) (y : Fin K → Bool) : Bool :=
  if h : j < C.gates.length then
    (C.gates[j]'h).fn fun i => if h' : (i : ℕ) < K then y ⟨i, h'⟩ else false
  else false

/-- The value functions of the network of `C` with parameters `p`. -/
def circF (C : BoolCircuit (Fin n ⊕ κ) (Fin n)) (K : ℕ) (p : κ → Bool) :
    Vx n κ K C.topology.1.length → (Ed n K C.topology.1.length → Bool) → (Fin n → Bool) → Bool
  | .inl (.inl (.inl j)), _, x => x j
  | .inl (.inl (.inr c)), _, _ => p c
  | .inl (.inr (.inl b)), _, _ => b
  | .inl (.inr (.inr j)), σ, _ => gfn C K j fun i => σ (.inr (j, i))
  | .inr q, σ, _ => σ (.inl q)

/-- The value of a node of `C` on the data inputs `x` and the parameters `p`. -/
def nodeVal {g : ℕ} (C : BoolCircuit (Fin n ⊕ κ) (Fin n)) (p : κ → Bool) (x : Fin n → Bool) :
    Nd n κ g → Bool
  | .inl i => Sum.elim x p i
  | .inr (.inl b) => b
  | .inr (.inr j) => (evalBoolGates (Sum.elim x p) [] C.gates).getD j false

/-- The values of all vertices: a copy vertex carries the value of its key. -/
def circW (C : BoolCircuit (Fin n ⊕ κ) (Fin n)) (K : ℕ) (p : κ → Bool) (x : Fin n → Bool) :
    Vx n κ K C.topology.1.length → Bool
  | .inl u => nodeVal C p x u
  | .inr q => nodeVal C p x (topoKey K C.topology q)

theorem topology_length {ι o : Type} (C : BoolCircuit ι o) :
    C.topology.1.length = C.gates.length := by
  simp [BoolCircuit.topology]

theorem nodeVal_nodeAt (C : BoolCircuit (Fin n ⊕ κ) (Fin n)) (p : κ → Bool) (x : Fin n → Bool)
    {g b : ℕ} (hb : b ≤ g) {s : BoolSrc (Fin n ⊕ κ)} (hs : s.Valid b) :
    nodeVal C p x (nodeAt g b s) = s.val (Sum.elim x p) (evalBoolGates (Sum.elim x p) [] C.gates) := by
  cases s with
  | inp i => rfl
  | const c => rfl
  | gate j =>
    have hj : j < b := hs
    simp only [nodeAt, dite_eq_left (show j < b ∧ j < g from ⟨hj, lt_of_lt_of_le hj hb⟩)]
    rfl

theorem topoKey_gate (C : BoolCircuit (Fin n ⊕ κ) (Fin n)) (K : ℕ)
    (j : Fin C.topology.1.length) (i : Fin K) (hj : (j : ℕ) < C.gates.length)
    (hi : (i : ℕ) < (C.gates[(j : ℕ)]'hj).arity) :
    topoKey K C.topology (.inl (j, i)) =
      nodeAt C.topology.1.length j ((C.gates[(j : ℕ)]'hj).src ⟨i, hi⟩) := by
  have hT : C.topology.1[(j : ℕ)]'j.2 =
      ⟨(C.gates[(j : ℕ)]'hj).arity, (C.gates[(j : ℕ)]'hj).src⟩ := by
    simp [BoolCircuit.topology]
  simp only [topoKey]
  rw [hT, dite_eq_left hi]

/-- The values of the vertices solve the value equations. -/
theorem circW_fix (C : BoolCircuit (Fin n ⊕ κ) (Fin n)) (hC : C.WF) (K : ℕ) (hK : C.FanInLE K)
    (p : κ → Bool) (x : Fin n → Bool) (v : Vx n κ K C.topology.1.length) :
    circF C K p v (fun e => circW C K p x ((circGraph (topoKey K C.topology)).src e)) x =
      circW C K p x v := by
  rcases v with ((j | c) | (b | j)) | q
  · rfl
  · rfl
  · rfl
  · have hj : (j : ℕ) < C.gates.length := topology_length C ▸ j.2
    simp only [circF, circW, circGraph_src_inr, nodeVal]
    rw [gate_val C hC _ j hj, gfn, dite_eq_left hj]
    congr 1
    funext i
    have hiK : (i : ℕ) < K := lt_of_lt_of_le i.2 (hK _ (List.getElem_mem hj))
    rw [dite_eq_left hiK, topoKey_gate C K j ⟨i, hiK⟩ hj i.2]
    exact nodeVal_nodeAt C p x (le_of_lt j.2) (hC.1 j hj i)
  · simp only [circF, circGraph_src_inl, circW]
    cases hq : prev (topoKey K C.topology) q with
    | none => rfl
    | some q' =>
      simp only [Option.elim]
      rw [(prev_some hq).2.1]

/-- The value functions depend only on the entering edges and the input bit at the vertex. -/
theorem circF_local (C : BoolCircuit (Fin n ⊕ κ) (Fin n)) (K : ℕ) (p : κ → Bool)
    (v : Vx n κ K C.topology.1.length) (σ₁ σ₂ : Ed n K C.topology.1.length → Bool)
    (x₁ x₂ : Fin n → Bool)
    (hσ : ∀ e, (circGraph (topoKey K C.topology)).tgt e = v → σ₁ e = σ₂ e)
    (hx : ∀ j, (Sum.inl (Sum.inl (Sum.inl j)) : Vx n κ K C.topology.1.length) = v →
      x₁ j = x₂ j) :
    circF C K p v σ₁ x₁ = circF C K p v σ₂ x₂ := by
  rcases v with ((j | c) | (b | j)) | q
  · exact hx j rfl
  · rfl
  · rfl
  · simp only [circF]
    congr 1
    funext i
    exact hσ (.inr (j, i)) rfl
  · exact hσ (.inl q) rfl

/-- The output vertices carry the outputs of the circuit. -/
theorem circW_out (C : BoolCircuit (Fin n ⊕ κ) (Fin n)) (hC : C.WF) (K : ℕ) (p : κ → Bool)
    (x : Fin n → Bool) (k : Fin n) :
    circW C K p x (.inr (.inr k)) = C.eval (Sum.elim x p) k := by
  simp only [circW, topoKey]
  exact nodeVal_nodeAt C p x le_rfl ((topology_length C).symm ▸ hC.2 k)

/-- **The contraction of the network of a circuit** is `∑_w e_w ⊗ e_{C(w, p)}`. -/
theorem circNet_contract [Fintype κ] [DecidableEq κ] (C : BoolCircuit (Fin n ⊕ κ) (Fin n))
    (hC : C.WF) (K : ℕ) (hK : C.FanInLE K) (p : κ → Bool) (β : Fin n ⊕ Fin n → Bool) :
    (funNet (circGraph (topoKey K C.topology)) (fun j => .inl (.inl (.inl j)))
        (fun k => .inr (.inr k)) (circF C K p)).contract β =
      if ∀ k, β (Sum.inr k) = C.eval (Sum.elim (fun j => β (Sum.inl j)) p) k then 1 else 0 := by
  rw [funNet_contract _ _ _ _ rk (circGraph_rk _ (topoKey_rank K C.topology))
    (circF_local C K p) β (circW C K p fun j => β (Sum.inl j))
    (circW_fix C hC K hK p fun j => β (Sum.inl j))]
  simp only [circW_out C hC]

/-- The shift tensor at `β` is the indicator of `β|_t = shift_s(β|_a)`. -/
theorem shiftTensor_eq (s : Fin n) (β : Fin n ⊕ Fin n → Bool) :
    shiftTensor s β =
      if ∀ k, β (Sum.inr k) = shiftVec s (fun j => β (Sum.inl j)) k then 1 else 0 := by
  unfold shiftTensor
  simp only [ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_ite_eq]
  exact if_congr funext_iff rfl rfl

/-! ## The lower bound -/

/-- **The network bound applied to the network of a circuit**, from the price comparison and the
conclusions of Lemma 5.25. For every fan-in `K` there are `c > 0`
and `n₀` such that for `n ≥ n₀`, every topology `T` of fan-in at most `K` with inputs `Fin n ⊕ κ`
computing every cyclic shift (for each `s`, a circuit with topology `T` and a parameter
assignment) satisfies `c n √(log n) ≤ n + |κ| + (2 + g) + (gK + n)`, `g` the number of gates. -/
theorem core_bound {𝒳 : Set PricedSpace} (hp : INT_S71_price 𝒳) (hplace : PlaceConcl 𝒳)
    (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
      (T : Topo n κ), (∀ s : Fin n, ∃ C : BoolCircuit (Fin n ⊕ κ) (Fin n), C.topology = T ∧
        C.WF ∧ C.FanInLE K ∧ ∃ p : κ → Bool, ∀ x, C.eval (Sum.elim x p) = shiftVec s x) →
      c * n * Real.sqrt (Real.logb 2 n) ≤
        ((n + Fintype.card κ + (2 + T.1.length) + (T.1.length * K + n) : ℕ) : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := NetShift.netshift_width hp hplace (K + 3) 1 le_rfl
  refine ⟨c, hc, n₀, fun n hn κ _ _ T hall => ?_⟩
  have hinj : Function.Injective (Sum.elim (fun j => (.inl (.inl (.inl j)) :
      Vx n κ K T.1.length)) (fun k => .inr (.inr k))) := by
    rintro (j | k) (j' | k') h <;> simp_all
  have hreal : RealizesAllShifts (circGraph (topoKey K T)) 1
      (fun j => (.inl (.inl (.inl j)) : Vx n κ K T.1.length)) (fun k => .inr (.inr k)) := by
    intro s
    obtain ⟨C, hT, hWF, hK, p, hev⟩ := hall s
    subst hT
    refine ⟨funNet _ _ _ (circF C K p), funext fun β => ?_⟩
    rw [circNet_contract C hWF K hK p β, shiftTensor_eq]
    simp only [hev]
  have := h n hn (Vx n κ K T.1.length) (Ed n K T.1.length) (circGraph (topoKey K T)) _ _
    (circGraph_maxDeg _) hinj hreal
  rw [card_Vx] at this
  exact_mod_cast this

/-- A lower bound `c n √(log n) ≤ M g + A n` gives `c' n √(log n) ≤ g` for large `n`. -/
theorem absorb {c : ℝ} (hc : 0 < c) (M A : ℕ) (hM : 0 < M) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∀ g : ℕ,
      c * n * Real.sqrt (Real.logb 2 n) ≤ ((M * g + A * n : ℕ) : ℝ) →
        c' * n * Real.sqrt (Real.logb 2 n) ≤ g := by
  refine ⟨c / (2 * M), by positivity, 2 ^ ⌈(2 * A / c) ^ 2⌉₊, fun n hn g h => ?_⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (2 : ℝ) ^ ⌈(2 * A / c) ^ 2⌉₊ ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 2 ^ ⌈(2 * A / c) ^ 2⌉₊ := by positivity
  have hlog : (2 * A / c) ^ 2 ≤ Real.logb 2 n := by
    calc (2 * A / c) ^ 2 ≤ (⌈(2 * A / c) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ = Real.logb 2 (2 ^ ⌈(2 * A / c) ^ 2⌉₊) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two hpos hn1
  have hsq : 2 * A / c ≤ Real.sqrt (Real.logb 2 n) := by
    rw [Real.le_sqrt (by positivity) (le_trans (sq_nonneg _) hlog)]
    exact hlog
  have hA : (A : ℝ) * n ≤ c / 2 * n * Real.sqrt (Real.logb 2 n) := by
    have hAc : (A : ℝ) = c / 2 * (2 * A / c) := by field_simp
    calc (A : ℝ) * n = c / 2 * (2 * A / c) * n := by rw [← hAc]
      _ ≤ c / 2 * Real.sqrt (Real.logb 2 n) * n := by
          apply mul_le_mul_of_nonneg_right _ hn0
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = c / 2 * n * Real.sqrt (Real.logb 2 n) := by ring
  push_cast at h
  have hle : c / 2 * n * Real.sqrt (Real.logb 2 n) ≤ M * g := by linarith
  have e : c / (2 * M) * n * Real.sqrt (Real.logb 2 n) =
      (c / 2 * n * Real.sqrt (Real.logb 2 n)) / M := by
    field_simp
  rw [e, div_le_iff₀ hMpos]
  linarith

/-- The conclusion of the reduction lemma at `n` with the constant `c`: if a topology of fan-in at
most `K` with at most `g + n` gates, inputs `Fin n ⊕ κ` and `|κ| ≤ n` parameters computes every
cyclic shift (for each `s`, a circuit with this topology and a parameter assignment), then
`c n √(log n) ≤ g`. -/
def MasterProp (K : ℕ) (c : ℝ) (n : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Topo n κ) (g : ℕ), T.1.length ≤ g + n →
    Fintype.card κ ≤ n →
    (∀ s : Fin n, ∃ C : BoolCircuit (Fin n ⊕ κ) (Fin n), C.topology = T ∧ C.WF ∧
      C.FanInLE K ∧ ∃ p : κ → Bool, ∀ x, C.eval (Sum.elim x p) = shiftVec s x) →
    c * n * Real.sqrt (Real.logb 2 n) ≤ g

/-- **The reduction lemma.** From the price comparison and the conclusions of Lemma 5.25, for every
fan-in `K` there are `c > 0` and `n₀` such that `MasterProp K c n` holds for `n ≥ n₀`. -/
theorem master {𝒳 : Set PricedSpace} (hp : INT_S71_price 𝒳) (hplace : PlaceConcl 𝒳) (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → MasterProp K c n := by
  obtain ⟨c₀, hc₀, n₀, h⟩ := core_bound hp hplace K
  obtain ⟨c, hc, n₁, ha⟩ := absorb hc₀ (K + 1) (K + 6) (Nat.succ_pos K)
  refine ⟨c, hc, max (max n₀ n₁) 1, fun n hn κ _ _ T g hT hκ hall => ?_⟩
  have hn₀ : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  apply ha n hn₁ g
  refine le_trans (h n hn₀ κ T hall) ?_
  have hTK : T.1.length * K ≤ (g + n) * K := Nat.mul_le_mul_right K hT
  have hnat : n + Fintype.card κ + (2 + T.1.length) + (T.1.length * K + n) ≤
      (K + 1) * g + (K + 6) * n := by
    have e1 : (g + n) * K = g * K + n * K := by ring
    have e2 : (K + 1) * g = g * K + g := by ring
    have e3 : (K + 6) * n = n * K + 6 * n := by ring
    omega
  exact_mod_cast hnat

/-! ## Corollary 5.31 (a) and (c) for every fan-in -/

/-- A circuit for `SHIFT_n` with the shift bits set to the binary digits of `s` computes
`shift_s`. -/
theorem shift_bits_eval {K : ℕ} {C : BoolCircuit (shiftProblem.In n) (shiftProblem.Out n)}
    (hC : shiftProblem.SolvedBy n K C) (s : Fin n) (x : Fin n → Bool) :
    C.eval (Sum.elim x fun i : Fin (Nat.clog 2 n) => (s : ℕ).testBit i) = shiftVec s x := by
  have hs : (s : ℕ) < 2 ^ Nat.clog 2 n := lt_of_lt_of_le s.2 (Nat.le_pow_clog one_lt_two n)
  have hb : binVal (fun i : Fin (Nat.clog 2 n) =>
      (Sum.elim x (fun i : Fin (Nat.clog 2 n) => (s : ℕ).testBit i)) (Sum.inr i)) = s :=
    binVal_bits hs
  have hdom : shiftProblem.dom n (Sum.elim x fun i : Fin (Nat.clog 2 n) => (s : ℕ).testBit i) := by
    show binVal _ < n
    rw [hb]
    exact s.2
  rw [hC.2.2 _ hdom]
  funext k
  have hlt : binVal (fun i : Fin (Nat.clog 2 n) =>
      (Sum.elim x (fun i : Fin (Nat.clog 2 n) => (s : ℕ).testBit i)) (Sum.inr i)) < n := by
    rw [hb]
    exact s.2
  show (if h : binVal _ < n then shiftVec ⟨binVal _, h⟩ _ k else false) = _
  rw [dite_eq_left hlt]
  have hs' : (⟨binVal (fun i : Fin (Nat.clog 2 n) =>
      (Sum.elim x (fun i : Fin (Nat.clog 2 n) => (s : ℕ).testBit i)) (Sum.inr i)), hlt⟩ :
      Fin n) = s := Fin.ext hb
  rw [hs']
  rfl

theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem fanIn_mono {ι o : Type} {C : BoolCircuit ι o} {K K' : ℕ} (h : C.FanInLE K)
    (hK : K ≤ K') : C.FanInLE K' :=
  fun g hg => le_trans (h g hg) hK

/-- Corollary 5.31 (a) from the reduction lemma at a fan-in `K' ≥ K`. -/
theorem shift_of_master {K K' : ℕ} {c : ℝ} (hm : MasterProp K' c n) (hK : K ≤ K') :
    shiftProblem.LowerAt K n c := by
  intro C hC
  refine hm (Fin (Nat.clog 2 n)) C.topology C.size ?_ ?_ fun s =>
    ⟨C, rfl, hC.1, fanIn_mono hC.2.1 hK, fun i => (s : ℕ).testBit i, shift_bits_eval hC s⟩
  · exact le_trans (le_of_eq (topology_length C)) (Nat.le_add_right _ _)
  · rw [Fintype.card_fin]
    exact clog_le_self n

/-- Corollary 5.31 (c) from the reduction lemma at a fan-in `K' ≥ K`: the inputs are renamed into
`Fin n ⊕ Fin 0` (no parameters). -/
theorem topo_of_master {K K' : ℕ} {c : ℝ} (hm : MasterProp K' c n) (hK : K ≤ K') :
    ShiftTopologyLowerAt K n c := by
  intro T hT
  refine hm (Fin 0) (topoMap Sum.inl T) T.1.length (by simp [topoMap]) (by simp) fun s => ?_
  obtain ⟨C, hCT, hWF, hKC, hev⟩ := hT s
  refine ⟨circMap Sum.inl C, by rw [circMap_topology, hCT], circMap_WF _ _ hWF,
    circMap_fanIn _ _ (fanIn_mono hKC hK), Fin.elim0, fun x => ?_⟩
  rw [circMap_eval]
  exact hev x

/-- **Corollary 5.31 (a) and (c), for every fan-in `K`**, from the price comparison and the
conclusions of Lemma 5.25. -/
theorem shift_lower {𝒳 : Set PricedSpace} (hp : INT_S71_price 𝒳) (hplace : PlaceConcl 𝒳)
    (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      shiftProblem.LowerAt K n c ∧ ShiftTopologyLowerAt K n c := by
  obtain ⟨c, hc, n₀, h⟩ := master hp hplace K
  exact ⟨c, hc, n₀, fun n hn₀ => ⟨shift_of_master (h n hn₀) le_rfl,
    topo_of_master (h n hn₀) le_rfl⟩⟩

end C11Circ

end EpRigidity
