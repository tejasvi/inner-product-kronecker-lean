import EpRigidity.Proofs.V6.C11CircNet

/-!
# The non-cyclic shift and multiplication (Corollaries 5.31 (b), 5.33 and Remark 5.32 (2))

All bounds come from the reduction lemma `MasterProp` (the network bound of Theorem 5.28 applied to
the network of a circuit with parameter inputs) at the fan-in `max K 2`, and so from the price
comparison and the conclusions `PlaceConcl` of Lemma 5.25.

* Non-cyclic shift (Corollary 5.31 (b)): a circuit for it outputs `y_0, …, y_{2n−1}`; appending the
  `n` gates `z_k = y_k ∨ y_{k+n}` gives a circuit for `SHIFT_n`, because at most one of the two
  positions carries a bit of `x` and that position carries `x_{(k−s) mod n}` (`fold_shift`).
* Multiplication (Corollary 5.33): the product of `x` by `2^s`, resp. by `z^s` over `𝔽₂`, is the
  non-cyclic shift of `x` by `s` (no carries); appending the same `n` disjunctions gives the cyclic
  shift. The second operand `e_s` is given by the inputs of the second operand, which are the
  parameters of the network (the vertex of the input `j` of the second operand gets the constant
  table `e_{[j = s]}`, as the shift-bit vertices do for `SHIFT_n`); so no decoder is needed. A
  circuit for the full problem computes the promise problem.
* Remark 5.32 (2): the networks have maximum degree at most `K + 3` for fan-in `K`, so every bound
  holds for circuits of any constant fan-in `K` (with constants depending on `K`), including part (c)
  of Corollary 5.31 for topologies of fan-in at most `K`.
* Remark 5.32 (1) also follows from the case of one-bit wires: a network of maximum degree `D` with
  wires of width `b` gives, with the same vertices and the same contraction, a network with one-bit
  wires and maximum degree at most `bD`: replace every edge by `b` parallel one-bit edges (`widen`,
  `widen_realizes`, `netshiftBound_widen`).

Main results, each from the price comparison and the conclusions of Lemma 5.25: `all_lower` (the
seven lower bounds for every fan-in, Remark 5.32 (2)), `cor_shift_core` and `cor_mult_core` (the
conclusions of Corollaries 5.31 and 5.33), and `shiftMultLower_core` (the common lower bound for the
four problems).
-/

open Finset

namespace EpRigidity

namespace C11Circ

variable {n : ℕ}

/-! ## Evaluations -/

/-- A circuit for the non-cyclic shift with the shift bits set to the binary digits of `s` outputs
the non-cyclic shift by `s`. -/
theorem noncyc_bits_eval {K : ℕ}
    {C : BoolCircuit (noncycShiftProblem.In n) (noncycShiftProblem.Out n)}
    (hC : noncycShiftProblem.SolvedBy n K C) (s : Fin n) (x : Fin n → Bool) (k : Fin (2 * n)) :
    C.eval (Sum.elim x fun i : Fin (Nat.clog 2 n) => (s : ℕ).testBit i) k = ncShift s x k := by
  have hs : (s : ℕ) < 2 ^ Nat.clog 2 n := lt_of_lt_of_le s.2 (Nat.le_pow_clog one_lt_two n)
  have hb : binVal (fun i : Fin (Nat.clog 2 n) =>
      (Sum.elim x (fun i : Fin (Nat.clog 2 n) => (s : ℕ).testBit i)) (Sum.inr i)) = s :=
    binVal_bits hs
  have hdom : noncycShiftProblem.dom n
      (Sum.elim x fun i : Fin (Nat.clog 2 n) => (s : ℕ).testBit i) := by
    show binVal _ < n
    rw [hb]
    exact s.2
  rw [hC.2.2 _ hdom]
  show (if h : binVal _ ≤ (k : ℕ) ∧ (k : ℕ) < binVal _ + n then _ else false) = _
  unfold ncShift
  by_cases h1 : (s : ℕ) ≤ k ∧ (k : ℕ) < s + n
  · rw [dite_eq_left (by rw [hb]; exact h1), dite_eq_left h1]
    simp only [Sum.elim_inl]
    congr 1
    ext
    simp only [hb]
  · rw [dite_eq_right (by rw [hb]; exact h1), dite_eq_right h1]

/-- The integer product `x · 2^s` is the non-cyclic shift of `x` by `s`. -/
theorem intMul_onehot_eval {K : ℕ} {M : BoolCircuit (intMulPromise.In n) (intMulPromise.Out n)}
    (hM : intMulPromise.SolvedBy n K M) (s : Fin n) (x : Fin n → Bool) (k : Fin (2 * n)) :
    M.eval (Sum.elim x fun j => decide (j = s)) k = ncShift s x k := by
  have hdom : intMulPromise.dom n (Sum.elim x fun j => decide (j = s)) := ⟨s, fun j => rfl⟩
  rw [hM.2.2 _ hdom]
  show Nat.testBit (binVal (fun i => x i) * binVal (fun j => decide (j = s))) k = _
  rw [binVal_onehot, Nat.testBit_mul_two_pow, testBit_binVal]
  unfold ncShift
  by_cases h1 : (s : ℕ) ≤ k ∧ (k : ℕ) < s + n
  · rw [dite_eq_left h1, dite_eq_left (by omega)]
    simp [h1.1]
  · rw [dite_eq_right h1]
    by_cases h2 : (s : ℕ) ≤ k
    · rw [dite_eq_right (by omega)]
      simp
    · simp [h2]

/-- Over `𝔽₂`, the product `x · z^s` is the non-cyclic shift of `x` by `s`. -/
theorem f2MulCoeff_onehot (x : Fin n → Bool) (s : Fin n) (k : ℕ) :
    f2MulCoeff x (fun j => decide (j = s)) k = ncShift s x k := by
  unfold f2MulCoeff ncShift
  by_cases h1 : (s : ℕ) ≤ k ∧ k < s + n
  · rw [dite_eq_left h1]
    set i₀ : Fin n := ⟨k - s, by omega⟩ with hi₀
    have hS : (univ.filter fun p : Fin n × Fin n =>
        (p.1 : ℕ) + p.2 = k ∧ x p.1 = true ∧ decide (p.2 = s) = true) =
        if x i₀ = true then {(i₀, s)} else ∅ := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
      split_ifs with hx
      · simp only [mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, -, rfl⟩
          exact ⟨Fin.ext (by rw [hi₀]; simp only; omega), rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by rw [hi₀]; simp only; omega, hx, rfl⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        rintro hab hxa rfl
        apply hx
        have : a = i₀ := Fin.ext (by rw [hi₀]; simp only; omega)
        rw [← this]
        exact hxa
    rw [hS]
    by_cases hx : x i₀ = true
    · rw [ite_eq_left hx, hx]
      simp
    · rw [ite_eq_right hx]
      simp only [Bool.not_eq_true] at hx
      rw [hx]
      simp
  · rw [dite_eq_right h1]
    have hS : (univ.filter fun p : Fin n × Fin n =>
        (p.1 : ℕ) + p.2 = k ∧ x p.1 = true ∧ decide (p.2 = s) = true) = ∅ := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, Finset.notMem_empty,
        iff_false, not_and]
      rintro hab - rfl
      exact h1 ⟨by omega, by omega⟩
    rw [hS]
    simp

/-! ## The reductions -/

/-- **Corollary 5.31 (b)** from the reduction lemma at a fan-in `K' ≥ max K 2`. -/
theorem noncyc_of_master {K K' : ℕ} {c : ℝ} (hm : MasterProp K' c n) (hK : K ≤ K')
    (h2 : 2 ≤ K') : noncycShiftProblem.LowerAt K n c := by
  intro C hC
  let lo : Fin n → BoolSrc (Fin n ⊕ Fin (Nat.clog 2 n)) := fun k => C.out ⟨k, by omega⟩
  let hi : Fin n → BoolSrc (Fin n ⊕ Fin (Nat.clog 2 n)) := fun k => C.out ⟨k + n, by omega⟩
  have hlo : ∀ k, (lo k).Valid C.gates.length := fun k => hC.1.2 _
  have hhi : ∀ k, (hi k).Valid C.gates.length := fun k => hC.1.2 _
  let C' : BoolCircuit (Fin n ⊕ Fin (Nat.clog 2 n)) (Fin n) := foldOr C lo hi
  refine hm (Fin (Nat.clog 2 n)) C'.topology C.size ?_ ?_ fun s => ⟨C', rfl, foldOr_WF C hC.1 lo hi
    hlo hhi, foldOr_fanIn C lo hi (fanIn_mono hC.2.1 hK) h2, fun i => (s : ℕ).testBit i,
    fun x => ?_⟩
  · rw [topology_length]
    exact le_of_eq (foldOr_size C lo hi)
  · rw [Fintype.card_fin]
    exact clog_le_self n
  · funext k
    refine (foldOr_eval C hC.1 lo hi hlo hhi _ k).trans ?_
    exact (congrArg₂ (· || ·) (noncyc_bits_eval hC s x _) (noncyc_bits_eval hC s x _)).trans
      (fold_shift s k x)

/-- Corollary 5.33 for integer multiplication with the promise, from the reduction lemma at a
fan-in `K' ≥ max K 2`. -/
theorem intMulPromise_of_master {K K' : ℕ} {c : ℝ} (hm : MasterProp K' c n) (hK : K ≤ K')
    (h2 : 2 ≤ K') : intMulPromise.LowerAt K n c := by
  intro M hM
  let lo : Fin n → BoolSrc (Fin n ⊕ Fin n) := fun k => M.out ⟨k, by omega⟩
  let hi : Fin n → BoolSrc (Fin n ⊕ Fin n) := fun k => M.out ⟨k + n, by omega⟩
  have hlo : ∀ k, (lo k).Valid M.gates.length := fun k => hM.1.2 _
  have hhi : ∀ k, (hi k).Valid M.gates.length := fun k => hM.1.2 _
  let C' : BoolCircuit (Fin n ⊕ Fin n) (Fin n) := foldOr M lo hi
  refine hm (Fin n) C'.topology M.size ?_ ?_ fun s => ⟨C', rfl, foldOr_WF M hM.1 lo hi
    hlo hhi, foldOr_fanIn M lo hi (fanIn_mono hM.2.1 hK) h2, fun j => decide (j = s),
    fun x => ?_⟩
  · rw [topology_length]
    exact le_of_eq (foldOr_size M lo hi)
  · rw [Fintype.card_fin]
  · funext k
    refine (foldOr_eval M hM.1 lo hi hlo hhi _ k).trans ?_
    exact (congrArg₂ (· || ·) (intMul_onehot_eval hM s x _) (intMul_onehot_eval hM s x _)).trans
      (fold_shift s k x)

/-- Corollary 5.33 for multiplication over `𝔽₂` with the promise, from the reduction lemma at a
fan-in `K' ≥ max K 2` (the coefficient `c_{2n−1}` is `0`). -/
theorem f2MulPromise_of_master {K K' : ℕ} {c : ℝ} (hm : MasterProp K' c n) (hK : K ≤ K')
    (h2 : 2 ≤ K') : f2MulPromise.LowerAt K n c := by
  intro M hM
  let lo : Fin n → BoolSrc (Fin n ⊕ Fin n) := fun k => M.out ⟨k, by omega⟩
  let hi : Fin n → BoolSrc (Fin n ⊕ Fin n) := fun k =>
    if h : (k : ℕ) + n < 2 * n - 1 then M.out ⟨k + n, h⟩ else .const false
  have hlo : ∀ k, (lo k).Valid M.gates.length := fun k => hM.1.2 _
  have hhi : ∀ k, (hi k).Valid M.gates.length := by
    intro k
    show BoolSrc.Valid _ (if h : (k : ℕ) + n < 2 * n - 1 then M.out ⟨k + n, h⟩ else .const false)
    by_cases h : (k : ℕ) + n < 2 * n - 1
    · rw [dite_eq_left h]
      exact hM.1.2 _
    · rw [dite_eq_right h]
      trivial
  have heval : ∀ (s : Fin n) (x : Fin n → Bool) (k : Fin (2 * n - 1)),
      M.eval (Sum.elim x fun j => decide (j = s)) k = ncShift s x k := by
    intro s x k
    have hdom : f2MulPromise.dom n (Sum.elim x fun j => decide (j = s)) := ⟨s, fun j => rfl⟩
    rw [hM.2.2 _ hdom]
    exact f2MulCoeff_onehot x s k
  let C' : BoolCircuit (Fin n ⊕ Fin n) (Fin n) := foldOr M lo hi
  refine hm (Fin n) C'.topology M.size ?_ ?_ fun s => ⟨C', rfl, foldOr_WF M hM.1 lo hi
    hlo hhi, foldOr_fanIn M lo hi (fanIn_mono hM.2.1 hK) h2, fun j => decide (j = s),
    fun x => ?_⟩
  · rw [topology_length]
    exact le_of_eq (foldOr_size M lo hi)
  · rw [Fintype.card_fin]
  · funext k
    refine (foldOr_eval M hM.1 lo hi hlo hhi _ k).trans ?_
    have e1 : (lo k).val (Sum.elim x fun j => decide (j = s))
        (evalBoolGates (Sum.elim x fun j => decide (j = s)) [] M.gates) = ncShift s x k :=
      heval s x _
    have e2 : (hi k).val (Sum.elim x fun j => decide (j = s))
        (evalBoolGates (Sum.elim x fun j => decide (j = s)) [] M.gates) =
          ncShift s x (k + n) := by
      show BoolSrc.val _ _
        (if h : (k : ℕ) + n < 2 * n - 1 then M.out ⟨k + n, h⟩ else .const false) = _
      by_cases h : (k : ℕ) + n < 2 * n - 1
      · rw [dite_eq_left h]
        exact heval s x _
      · rw [dite_eq_right h]
        unfold ncShift
        rw [dite_eq_right (by omega)]
        rfl
    exact (congrArg₂ (· || ·) e1 e2).trans (fold_shift s k x)

/-- A circuit for integer multiplication computes the promise problem. -/
theorem intMul_of_promise {k : ℕ} {c : ℝ} (h : intMulPromise.LowerAt k n c) :
    intMulProblem.LowerAt k n c :=
  fun C hC => h C ⟨hC.1, hC.2.1, fun z _ => hC.2.2 z trivial⟩

/-- A circuit for multiplication over `𝔽₂` computes the promise problem. -/
theorem f2Mul_of_promise {k : ℕ} {c : ℝ} (h : f2MulPromise.LowerAt k n c) :
    f2MulProblem.LowerAt k n c :=
  fun C hC => h C ⟨hC.1, hC.2.1, fun z _ => hC.2.2 z trivial⟩

/-! ## All bounds, for every fan-in -/

/-- **Corollaries 5.31 and 5.33 for every fan-in `K`** (Remark 5.32 (2)), from the price comparison
and the conclusions of Lemma 5.25: there are `c > 0` and `n₀` such that for `n ≥ n₀` the seven lower
bounds `c n √(log n)` hold for circuits (and, for part (c), topologies) of fan-in at most `K`. -/
theorem all_lower {𝒳 : Set PricedSpace} (hp : INT_S71_price 𝒳) (hplace : PlaceConcl 𝒳) (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      shiftProblem.LowerAt K n c ∧ noncycShiftProblem.LowerAt K n c ∧
        ShiftTopologyLowerAt K n c ∧ intMulProblem.LowerAt K n c ∧
        f2MulProblem.LowerAt K n c ∧ intMulPromise.LowerAt K n c ∧ f2MulPromise.LowerAt K n c := by
  obtain ⟨c, hc, n₀, h⟩ := master hp hplace (max K 2)
  refine ⟨c, hc, n₀, fun n hn₀ => ?_⟩
  have hm := h n hn₀
  have hK : K ≤ max K 2 := le_max_left _ _
  have h2 : 2 ≤ max K 2 := le_max_right _ _
  exact ⟨shift_of_master hm hK, noncyc_of_master hm hK h2, topo_of_master hm hK,
    intMul_of_promise (intMulPromise_of_master hm hK h2),
    f2Mul_of_promise (f2MulPromise_of_master hm hK h2),
    intMulPromise_of_master hm hK h2, f2MulPromise_of_master hm hK h2⟩

/-! ## The conclusions of Corollaries 5.31 and 5.33 -/

/-- **The conclusion of Corollary 5.31** (shifting), from the price comparison and the conclusions of
Lemma 5.25. -/
theorem cor_shift_core {𝒳 : Set PricedSpace} (hp : INT_S71_price 𝒳) (hplace : PlaceConcl 𝒳) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      shiftProblem.LowerAt 2 n c ∧ noncycShiftProblem.LowerAt 2 n c ∧
        ShiftTopologyLowerAt 2 n c := by
  obtain ⟨c, hc, n₀, h⟩ := all_lower hp hplace 2
  exact ⟨c, hc, n₀, fun n hn => ⟨(h n hn).1, (h n hn).2.1, (h n hn).2.2.1⟩⟩

/-- **The conclusion of Corollary 5.33** (multiplication), from the price comparison and the
conclusions of Lemma 5.25. -/
theorem cor_mult_core {𝒳 : Set PricedSpace} (hp : INT_S71_price 𝒳) (hplace : PlaceConcl 𝒳) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      intMulProblem.LowerAt 2 n c ∧ f2MulProblem.LowerAt 2 n c ∧
        intMulPromise.LowerAt 2 n c ∧ f2MulPromise.LowerAt 2 n c := by
  obtain ⟨c, hc, n₀, h⟩ := all_lower hp hplace 2
  exact ⟨c, hc, n₀, fun n hn =>
    ⟨(h n hn).2.2.2.1, (h n hn).2.2.2.2.1, (h n hn).2.2.2.2.2.1, (h n hn).2.2.2.2.2.2⟩⟩

/-- **The common lower bound** `c n √(log n)` for the cyclic shift, the non-cyclic shift,
multiplication over `𝔽₂` and integer multiplication, from the price comparison and the conclusions
of Lemma 5.25. -/
theorem shiftMultLower_core {𝒳 : Set PricedSpace} (hp : INT_S71_price 𝒳)
    (hplace : PlaceConcl 𝒳) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ShiftMultLower c n := by
  obtain ⟨c, hc, n₀, h⟩ := all_lower hp hplace 2
  exact ⟨c, hc, n₀, fun n hn =>
    ⟨(h n hn).1, (h n hn).2.1, (h n hn).2.2.2.2.1, (h n hn).2.2.2.1⟩⟩

/-! ## Remark 5.32 (1): wires of width `b` -/

/-- The multigraph with every edge replaced by `b` parallel edges. -/
def widen {V E : Type} (G : MGraph V E) (b : ℕ) : MGraph V (E × Fin b) :=
  ⟨fun p => G.src p.1, fun p => G.tgt p.1⟩

theorem widen_degree {V E : Type} [Fintype E] [DecidableEq V] (G : MGraph V E) (b : ℕ) (v : V) :
    (widen G b).degree v = b * G.degree v := by
  have h1 : (univ.filter fun p : E × Fin b => (widen G b).src p = v) =
      (univ.filter fun e => G.src e = v) ×ˢ (univ : Finset (Fin b)) := by
    ext ⟨e, i⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    rfl
  have h2 : (univ.filter fun p : E × Fin b => (widen G b).tgt p = v) =
      (univ.filter fun e => G.tgt e = v) ×ˢ (univ : Finset (Fin b)) := by
    ext ⟨e, i⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    rfl
  unfold MGraph.degree
  rw [h1, h2, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  ring

/-- Bits on `b` parallel one-bit edges are strings on one `b`-bit edge. -/
def widenEquiv (E : Type) (b : ℕ) :
    ((p : E × Fin b) → Fin 1 → Bool) ≃ ((e : E) → Fin b → Bool) where
  toFun σ e i := σ (e, i) 0
  invFun τ p _ := τ p.1 p.2
  left_inv σ := by
    funext p j
    rw [Subsingleton.elim j 0]
  right_inv _ := rfl

/-- A network with `b`-bit edges gives a network with one-bit edges on the widened multigraph, with
the same contraction. -/
theorem widen_realizes {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : MGraph V E)
    (b : ℕ) {m : ℕ} (a t : Fin m → V) (h : RealizesAllShifts G b a t) :
    RealizesAllShifts (widen G b) 1 a t := by
  intro s
  obtain ⟨N, hN⟩ := h s
  refine ⟨⟨fun v σl βl => N.table v (fun e i => σl ⟨(e.1, i), e.2⟩ 0) βl⟩, ?_⟩
  rw [← hN]
  funext β
  exact Equiv.sum_comp (widenEquiv E b)
    (fun σ => ∏ v, N.table v (fun e => σ e.1) (fun l => β l.1))

/-- **Remark 5.32 (1) from the case of one-bit wires**: the network bound for maximum degree `bD`
and one-bit wires gives the network bound for maximum degree `D` and wires of width `b` (the
multigraph with `b` parallel one-bit edges in place of each edge has the same vertices, maximum
degree at most `bD`, and realizes every cyclic shift). -/
theorem netshiftBound_widen {D b : ℕ} (h : NetShift.NetShiftBound (b * D) 1) :
    NetShift.NetShiftBound D b := by
  unfold NetShift.NetShiftBound at h ⊢
  obtain ⟨c, hc, n₀, h⟩ := h
  refine ⟨c, hc, n₀, fun n hn V E _ _ _ _ G a t hD hinj hreal => ?_⟩
  refine h n hn V (E × Fin b) (widen G b) a t (fun v => ?_) hinj (widen_realizes G b a t hreal)
  rw [widen_degree]
  exact Nat.mul_le_mul_left b (hD v)

end C11Circ

end EpRigidity
