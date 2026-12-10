import EpRigidity.Proofs.V6.C11UpBool
import EpRigidity.Proofs.V6.C11CircOps

/-!
# Upper bounds over `𝔽₂` and for the shifts (Theorem 5.34 (i))

* Over `𝔽₂` a division-free arithmetic circuit is a Boolean circuit: with codes of length one
  (`a ↦ [a = 1]`), addition and subtraction are `XOR` gates and multiplication is an `AND` gate
  (`f2Gad`); a scalar multiplication becomes an `AND` gate with a constant. The value at the point
  `a, b ∈ {0,1}^n` of the coefficient `∑_{i+j=k} a_i b_j` is the parity of the number of pairs
  with `a_i = b_j = 1` (`f2_eval_coeff`). So Theorem 5.26 over `𝔽₂` gives a Boolean circuit for
  multiplication over `𝔽₂` with one gate per arithmetic gate (`f2mul_circ`).
* The decoder (`decG`): from the binary digits of `s`, layer `t + 1` computes, for every
  `u < 2^{t+1}`, the conjunction of the indicator `[s mod 2^t = u mod 2^t]` of layer `t` with
  `[s_t = ⌊u/2^t⌋]`; after `T = ⌈log₂ n⌉` layers this is the unit vector `e_s`, with
  `2^{T+1} − 2 < 4n` gates (`dec_val`).
* The shifts: multiply `x` by `z^s` (the unit vector `e_s` as second operand); the product is the
  non-cyclic shift (`f2MulCoeff_onehot`), and the disjunctions `c_k ∨ c_{k+n}` give the cyclic
  shift (`fold_shift`), with `c_{2n−1} = 0`.
-/

open Finset

namespace EpRigidity

namespace C11Up

open C11Circ

variable {ι : Type}

/-! ## Arithmetic circuits over `𝔽₂` -/

/-- A circuit with the single gate `f(a_0, b_0)`, on codes of length one. -/
def oneGate (f : Bool → Bool → Bool) : BoolCircuit (Fin 1 ⊕ Fin 1) (Fin 1) :=
  ⟨[gate2 f (.inp (Sum.inl 0)) (.inp (Sum.inr 0))], fun _ => .gate 0⟩

theorem oneGate_ok (f : Bool → Bool → Bool) :
    (oneGate f).WF ∧ (oneGate f).FanInLE 2 ∧ (oneGate f).size ≤ 1 := by
  refine ⟨⟨fun j hj i => ?_, fun _ => show 0 < 1 from Nat.one_pos⟩, fun g hg => ?_, le_refl _⟩
  · have hj0 : j = 0 := by simpa [oneGate] using hj
    subst hj0
    fin_cases i <;> trivial
  · simp only [oneGate, List.mem_singleton] at hg
    rw [hg]
    exact le_refl 2

theorem oneGate_eval (f : Bool → Bool → Bool) (z : Fin 1 ⊕ Fin 1 → Bool) (r : Fin 1) :
    (oneGate f).eval z r = f (z (Sum.inl 0)) (z (Sum.inr 0)) := rfl

/-- The gadgets over `𝔽₂`: codes of length one. -/
def f2Gad : Gadgets (ZMod 2) 1 :=
  ⟨fun a _ => decide (a = 1), oneGate xor, oneGate xor, oneGate (· && ·)⟩

theorem f2Gad_good : f2Gad.Good 1 := by
  refine ⟨fun B hB => ?_, fun a b => ⟨?_, ?_, ?_⟩⟩
  · simp only [f2Gad, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> exact oneGate_ok _
  · funext r
    show xor (decide (a = 1)) (decide (b = 1)) = decide (a + b = 1)
    revert a b; decide
  · funext r
    show xor (decide (a = 1)) (decide (b = 1)) = decide (a - b = 1)
    revert a b; decide
  · funext r
    show (decide (a = 1) && decide (b = 1)) = decide (a * b = 1)
    revert a b; decide

/-- The coefficient `∑_{i+j=k} a_i b_j` at a point of `{0,1}^{2n}` over `𝔽₂` is the parity of the
number of pairs `(i, j)` with `i + j = k` and `a_i = b_j = 1`. -/
theorem f2_eval_coeff {n : ℕ} (a b : Fin n → Bool) (k : ℕ) :
    decide (MvPolynomial.eval (Sum.elim (fun i => if a i then (1 : ZMod 2) else 0)
      (fun j => if b j then 1 else 0)) (polyProdCoeff (ZMod 2) n k) = 1) = f2MulCoeff a b k := by
  unfold polyProdCoeff f2MulCoeff
  simp only [map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
  have h : ∀ p ∈ univ.filter (fun p : Fin n × Fin n => (p.1 : ℕ) + p.2 = k),
      ((if a p.1 then (1 : ZMod 2) else 0) * if b p.2 then 1 else 0) =
        if (a p.1 = true ∧ b p.2 = true) then 1 else 0 := by
    intro p _
    cases a p.1 <;> cases b p.2 <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_boole, Finset.filter_filter]
  congr 1
  exact propext ZMod.natCast_eq_one_iff_odd

/-- **Multiplication over `𝔽₂`** from Theorem 5.26: a Boolean circuit with at most
`C n (1 + log n)^α` gates. -/
theorem f2mul_circ (hD : DFT_T71) {α : ℝ} (hα : 1 / 2 < α) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∃ Circ, f2MulProblem.SolvedBy n 2 Circ ∧
      (Circ.size : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ α := by
  obtain ⟨C, hC⟩ := hD α hα
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨gates, hlen, hcomp⟩ := hC (ZMod 2) n hn
  have hval := (hcomp 0 (by omega)).1
  have hj : ∀ k : Fin (2 * n - 1), ∃ j < gates.length,
      (evalAGates [] gates).getD j 0 = polyProdCoeff (ZMod 2) n k := fun k => (hcomp k k.2).2
  choose jk hjk hjP using hj
  set inS : Fin n ⊕ Fin n → Fin 1 → BoolSrc (Fin n ⊕ Fin n) := fun i _ => .inp i
  set X : (Fin n ⊕ Fin n → Bool) → Fin n ⊕ Fin n → ZMod 2 := fun z i => if z i then 1 else 0
  have hX : ∀ z i l, sv z [] (inS i l) = f2Gad.enc (X z i) l := by
    intro z i l
    show z i = decide ((if z i then (1 : ZMod 2) else 0) = 1)
    cases z i <;> decide
  obtain ⟨hok, hsz, hvalid, hcode⟩ :=
    compile_spec f2Gad f2Gad_good inS (fun _ _ => trivial) X hX gates hval
  set st := compile f2Gad inS gates
  refine ⟨⟨st.1, fun k => codeS st.2 (jk k) 0⟩, ?_, ?_⟩
  · obtain ⟨hwf, hfan⟩ := circ_ok hok (out := fun k => codeS st.2 (jk k) 0)
      (fun k => hvalid _ (hjk k) 0)
    refine ⟨hwf, hfan, fun z _ => funext fun (k : Fin (2 * n - 1)) => ?_⟩
    have e1 : (⟨st.1, fun k => codeS st.2 (jk k) 0⟩ :
        BoolCircuit (f2MulProblem.In n) (f2MulProblem.Out n)).eval z k =
          sv z st.1 (codeS st.2 (jk k) 0) := rfl
    have e2 : f2MulProblem.val n z k =
        f2MulCoeff (fun i => z (Sum.inl i)) (fun j => z (Sum.inr j)) (k : ℕ) := rfl
    rw [e1, e2, show sv z st.1 (codeS st.2 (jk k) 0) = _ from congrFun (hcode z _ (hjk k)) 0,
      avals_getD_of_eq (X z) (hjP k), ← f2_eval_coeff]
    have hXz : X z = Sum.elim (fun i => if z (Sum.inl i) = true then 1 else 0)
        (fun j => if z (Sum.inr j) = true then 1 else 0) := by
      funext i; cases i <;> rfl
    rw [hXz]
    rfl
  · calc (st.1.length : ℝ) ≤ gates.length := by exact_mod_cast (by simpa using hsz)
      _ ≤ _ := hlen

/-! ## The decoder -/

/-- The sources of the decoder after `t` layers (the gate list starting after `N` gates): the
indicator that the number formed by the low `t` digits is `u`. -/
def decS (N t u : ℕ) : BoolSrc ι := if t = 0 then .const true else .gate (N + 2 ^ t - 2 + u)

/-- The decoder: `t` layers on the digits `bit`. -/
def decG (G : List (BoolGate ι)) (bit : ℕ → BoolSrc ι) : ℕ → List (BoolGate ι)
  | 0 => G
  | t + 1 => layer (decG G bit t) (fun u => gate2 (fun d c => d && (c == decide (2 ^ t ≤ u)))
      (decS G.length t (u % 2 ^ t)) (bit t)) (2 ^ (t + 1))

theorem two_le_pow_succ (t : ℕ) : 2 ≤ 2 ^ (t + 1) := Nat.le_self_pow (by omega) 2

theorem decG_length (G : List (BoolGate ι)) (bit : ℕ → BoolSrc ι) (t : ℕ) :
    (decG G bit t).length = G.length + 2 ^ (t + 1) - 2 := by
  induction t with
  | zero => simp [decG]
  | succ t ih =>
    simp only [decG, layer_length, ih]
    have : 2 ≤ 2 ^ (t + 1) := Nat.le_self_pow (by omega) 2
    rw [pow_succ 2 (t + 1)]
    omega

theorem decS_valid (G : List (BoolGate ι)) (bit : ℕ → BoolSrc ι) (t u : ℕ) (hu : u < 2 ^ t) :
    (decS G.length t u : BoolSrc ι).Valid (decG G bit t).length := by
  unfold decS
  split_ifs with h
  · trivial
  · show G.length + 2 ^ t - 2 + u < _
    rw [decG_length, pow_succ]
    have : 2 ≤ 2 ^ t := Nat.le_self_pow h 2
    omega

theorem decG_of_valid (x : ι → Bool) (G : List (BoolGate ι)) (bit : ℕ → BoolSrc ι) (t : ℕ)
    {s : BoolSrc ι} (hs : s.Valid G.length) : sv x (decG G bit t) s = sv x G s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [decG]
    rw [sv_layer_of_valid _ _ _ _ (vmono hs (by rw [decG_length]; have := two_le_pow_succ t; omega)),
      ih]

theorem gok_decG {G : List (BoolGate ι)} (hG : GOK G) {bit : ℕ → BoolSrc ι}
    (hb : ∀ i, (bit i).Valid G.length) (t : ℕ) : GOK (decG G bit t) := by
  induction t with
  | zero => exact hG
  | succ t ih =>
    exact gok_layer2 ih (fun u _ => decS_valid G bit t _ (Nat.mod_lt _ (by positivity)))
      (fun u _ => vmono (hb t) (by rw [decG_length]; have := two_le_pow_succ t; omega))

theorem dec_arith {v u P : ℕ} (b : Bool) (hv : v < P) (hu : u < 2 * P) :
    (decide (v = u % P) && (b == decide (P ≤ u))) = decide (v + b.toNat * P = u) := by
  have hm : u % P + (if P ≤ u then P else 0) = u := by
    rcases Nat.lt_or_ge u P with h | h
    · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega)]; simp
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), ite_eq_left h]; omega
  rw [Bool.eq_iff_iff]
  cases b <;> by_cases h : P ≤ u <;> simp [h] at hm ⊢ <;> omega

/-- **The decoder.** After `t` layers, the source `decS N t u` (for `u < 2^t`) carries the
indicator that the digits `bit_0, …, bit_{t−1}` form the number `u`. -/
theorem dec_val (x : ι → Bool) (G : List (BoolGate ι)) (bit : ℕ → BoolSrc ι)
    (hb : ∀ i, (bit i).Valid G.length) (t u : ℕ) (hu : u < 2 ^ t) :
    sv x (decG G bit t) (decS G.length t u) = decide (bv t (fun i => sv x G (bit i)) = u) := by
  induction t generalizing u with
  | zero =>
    have : u = 0 := by simpa using hu
    subst this
    simp [decS, bv]
  | succ t ih =>
    have hP : 0 < 2 ^ t := by positivity
    have e : (decS G.length (t + 1) u : BoolSrc ι) = .gate ((decG G bit t).length + u) := by
      rw [decG_length]; simp [decS]
    simp only [decG]
    rw [e, sv_layer2 x _ _ _ _ _ (fun v _ => decS_valid G bit t _ (Nat.mod_lt _ hP))
      (fun v _ => vmono (hb t) (by rw [decG_length]; have := two_le_pow_succ t; omega)) u hu,
      ih _ (Nat.mod_lt _ hP), decG_of_valid x G bit t (hb t), bv_succ]
    exact dec_arith _ (bv_lt _ _) (by rw [pow_succ] at hu; omega)

theorem pow_clog_lt {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n < 2 * n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self one_lt_two h
    have h2 : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two h
    calc 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
          rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
      _ < 2 * n := by omega
  · have : n = 1 := by omega
    subst this
    simp

/-! ## The shifts -/

/-- The digit sources of the shift: input `inr i` for `i < ⌈log₂ n⌉`. -/
def shBit (n : ℕ) (i : ℕ) : BoolSrc (Fin n ⊕ Fin (Nat.clog 2 n)) :=
  if h : i < Nat.clog 2 n then .inp (Sum.inr ⟨i, h⟩) else .const false

/-- The wiring of the multiplication circuit in the shift circuits: `x` and the decoder output. -/
def shσ (n : ℕ) : Fin n ⊕ Fin n → BoolSrc (Fin n ⊕ Fin (Nat.clog 2 n)) :=
  Sum.elim (fun i => .inp (Sum.inl i)) (fun j => decS 0 (Nat.clog 2 n) j)

/-- The common part of the two shift circuits: the decoder, then the multiplication circuit `M`
with second operand `e_s`. -/
def shG {n : ℕ} (M : BoolCircuit (Fin n ⊕ Fin n) (Fin (2 * n - 1))) :
    List (BoolGate (Fin n ⊕ Fin (Nat.clog 2 n))) :=
  emit (decG [] (shBit n) (Nat.clog 2 n)) M (shσ n)

/-- The coefficients `c_k` of the product, with `c_k = 0` for `k ≥ 2n − 1`. -/
def shC {n : ℕ} (M : BoolCircuit (Fin n ⊕ Fin n) (Fin (2 * n - 1))) (k : ℕ) :
    BoolSrc (Fin n ⊕ Fin (Nat.clog 2 n)) :=
  if h : k < 2 * n - 1 then
    rsrc (decG [] (shBit n) (Nat.clog 2 n)).length (shσ n) (M.out ⟨k, h⟩)
  else .const false

theorem shG_spec {n : ℕ} (hn : 1 ≤ n) {M : BoolCircuit (Fin n ⊕ Fin n) (Fin (2 * n - 1))}
    (hM : f2MulProblem.SolvedBy n 2 M) :
    GOK (shG M) ∧ (shG M).length ≤ 4 * n + M.size ∧
      (∀ k, (shC M k).Valid (shG M).length) ∧
      ∀ z : Fin n ⊕ Fin (Nat.clog 2 n) → Bool, ∀ h : binVal (fun i => z (Sum.inr i)) < n,
        ∀ k, sv z (shG M) (shC M k) =
          ncShift ⟨_, h⟩ (fun j => z (Sum.inl j)) k := by
  have hb : ∀ i, (shBit n i).Valid
      ([] : List (BoolGate (Fin n ⊕ Fin (Nat.clog 2 n)))).length := by
    intro i; unfold shBit; split_ifs <;> trivial
  have hnT : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  have hσ : ∀ k, (shσ n k).Valid (decG [] (shBit n) (Nat.clog 2 n)).length := by
    intro k
    cases k with
    | inl i => trivial
    | inr j => exact decS_valid [] (shBit n) _ j (by omega)
  refine ⟨gok_emit (gok_decG GOK.nil hb _) hM.1 hM.2.1 hσ, ?_, fun k => ?_, fun z h k => ?_⟩
  · unfold shG
    rw [emit_length, decG_length]
    have : 2 ^ Nat.clog 2 n < 2 * n := pow_clog_lt hn
    simp only [List.length_nil, zero_add, pow_succ]
    omega
  · unfold shC
    split_ifs
    · exact emit_out_valid hM.1 hσ _
    · trivial
  · set s : Fin n := ⟨_, h⟩
    have hbits : bv (Nat.clog 2 n) (fun i => sv z [] (shBit n i)) = s := by
      rw [bv_eq_binVal]
      congr 1
      funext i
      simp [shBit, i.2]
    have hin : (fun k => sv z (decG [] (shBit n) (Nat.clog 2 n)) (shσ n k)) =
        Sum.elim (fun i => z (Sum.inl i)) (fun j : Fin n => decide (j = s)) := by
      funext k
      cases k with
      | inl i => rfl
      | inr j =>
        show sv z _ (decS 0 _ j) = _
        have := dec_val z [] (shBit n) hb (Nat.clog 2 n) j (by omega)
        simp only [List.length_nil] at this
        rw [this, hbits]
        by_cases e : j = s
        · subst e; simp
        · have : (s : ℕ) ≠ j := fun h' => e (Fin.ext h'.symm)
          simp [e, this]
    unfold shC
    split_ifs with hk
    · unfold shG
      rw [sv_emit_out z _ M _ hσ, hin]
      exact (congrFun (hM.2.2 _ trivial) ⟨k, hk⟩).trans (f2MulCoeff_onehot (fun j => z (Sum.inl j)) s k)
    · have hs : (s : ℕ) < n := s.2
      unfold ncShift
      rw [dite_eq_right (fun hh : (s : ℕ) ≤ k ∧ k < s + n => by omega)]
      rfl

/-- The cyclic shift circuit: the disjunctions `c_k ∨ c_{k+n}`. -/
def cycCirc {n : ℕ} (M : BoolCircuit (Fin n ⊕ Fin n) (Fin (2 * n - 1))) :
    BoolCircuit (Fin n ⊕ Fin (Nat.clog 2 n)) (Fin n) :=
  ⟨layer (shG M) (fun k => gate2 (· || ·) (shC M k) (shC M (k + n))) n,
    fun k => .gate ((shG M).length + k)⟩

/-- The non-cyclic shift circuit: the coefficients `c_0, …, c_{2n−1}`. -/
def ncCirc {n : ℕ} (M : BoolCircuit (Fin n ⊕ Fin n) (Fin (2 * n - 1))) :
    BoolCircuit (Fin n ⊕ Fin (Nat.clog 2 n)) (Fin (2 * n)) :=
  ⟨shG M, fun k => shC M k⟩

/-- **The shifts** from a circuit `M` for multiplication over `𝔽₂`: the cyclic and the non-cyclic
shift have circuits with at most `5n + |M|` gates. -/
theorem shift_circ_of {n : ℕ} (hn : 1 ≤ n) {M : BoolCircuit (Fin n ⊕ Fin n) (Fin (2 * n - 1))}
    (hM : f2MulProblem.SolvedBy n 2 M) :
    (shiftProblem.SolvedBy n 2 (cycCirc M) ∧ (cycCirc M).size ≤ 5 * n + M.size) ∧
      noncycShiftProblem.SolvedBy n 2 (ncCirc M) ∧ (ncCirc M).size ≤ 5 * n + M.size := by
  obtain ⟨hok, hlen, hval, hspec⟩ := shG_spec hn hM
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨hwf, hfan⟩ := circ_ok (gok_layer2 (f := fun _ => (· || ·)) (w := n) hok
      (fun u _ => hval u) (fun u _ => hval (u + n)))
      (out := fun k : Fin n => .gate ((shG M).length + k))
      (fun k => show (shG M).length + k < _ by rw [layer_length]; omega)
    refine ⟨hwf, hfan, fun (z : Fin n ⊕ Fin (Nat.clog 2 n) → Bool) hz =>
      funext fun (k : Fin n) => ?_⟩
    have e1 : (cycCirc M).eval z k = sv z (layer (shG M)
        (fun k => gate2 (· || ·) (shC M k) (shC M (k + n))) n) (.gate ((shG M).length + k)) :=
      rfl
    have e2 : shiftProblem.val n z k = shiftVec ⟨_, hz⟩ (fun j => z (Sum.inl j)) k :=
      dite_eq_left hz
    refine e1.trans ?_
    rw [sv_layer2 z (shG M) (fun _ => (· || ·)) _ _ n (fun u _ => hval u)
      (fun u _ => hval (u + n)) k k.2, hspec z hz, hspec z hz]
    exact (fold_shift _ k _).trans e2.symm
  · show (layer (shG M) _ n).length ≤ _
    rw [layer_length]
    omega
  · obtain ⟨hwf, hfan⟩ := circ_ok hok (out := fun k : Fin (2 * n) => shC M k) (fun k => hval k)
    refine ⟨hwf, hfan, fun (z : Fin n ⊕ Fin (Nat.clog 2 n) → Bool) hz =>
      funext fun (k : Fin (2 * n)) => ?_⟩
    have e1 : (ncCirc M).eval z k = sv z (shG M) (shC M k) := rfl
    refine e1.trans ?_
    rw [hspec z hz]
    rfl
  · show (shG M).length ≤ _
    omega

end C11Up

end EpRigidity
