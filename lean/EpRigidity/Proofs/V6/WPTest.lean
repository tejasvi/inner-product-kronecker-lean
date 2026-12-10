import EpRigidity.Proofs.V6.WPNormalize

/-!
# The test circuits and the length of descriptions

Appending gates does not change the values of the earlier nodes. In a copy of `E` after `R`, the
node standing for node `u` of `E` has the value of `u` on the input `t ↦ (value of inp t)`, by the
characterization `Circuit.eq_nodeVal`. So the output of `assemble E` computes
`⋀_j (E(v_j(i)) ⊕ b_j(i))`, which is `1` exactly when every literal `λ_j(i)` is false under
`x_v = E(v)`. Before normalization the circuit has `w(Dec_n) + 3w(E) + 10` wires, and its gates
outside the copies of `E` have fan-in at most two; normalizing increases neither.

* `wp_lem_test_i_holds`, `wp_lem_test_ii_holds`, `wp_eq_desc_holds`: the statements
  `wp_lem_test_i`, `wp_lem_test_ii` and `wp_eq_desc`.
-/

open Real Filter

namespace EpRigidity

namespace WP

namespace RawCircuit

variable {q : ℕ} (R : RawCircuit q)

theorem append_gate_castAdd (k : ℕ) (G : (i : Fin k) → RawGate (q + R.m + i)) (j : Fin R.m) :
    (R.append k G).gate (Fin.castAdd k j) = R.gate j := by
  simp [append]

theorem append_gate_natAdd (k : ℕ) (G : (i : Fin k) → RawGate (q + R.m + i)) (i : Fin k) :
    (R.append k G).gate (Fin.natAdd R.m i) = (G i).castLE (by simp [Nat.add_assoc]) := by
  simp [append]

theorem valN_append_lt (k : ℕ) (G : (i : Fin k) → RawGate (q + R.m + i)) (x : Fin q → Bool) :
    ∀ v, v < q + R.m → (R.append k G).valN x v = R.valN x v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hvq : v < q
    · rw [valN_input _ _ hvq, valN_input _ _ hvq]
    · obtain ⟨i, rfl⟩ : ∃ i, v = q + i := ⟨v - q, by omega⟩
      have hi : i < R.m := by omega
      have h1 := (R.append k G).valN_gate x (Fin.castAdd k ⟨i, hi⟩)
      have h2 := R.valN_gate x ⟨i, hi⟩
      simp only [Fin.val_castAdd] at h1 h2
      rw [h1, h2, append_gate_castAdd]
      congr 1
      funext s
      have hs := ((R.gate ⟨i, hi⟩).preds s).isLt
      exact ih _ hs (by simp only at hs; omega)

theorem valN_append_gate (k : ℕ) (G : (i : Fin k) → RawGate (q + R.m + i)) (x : Fin q → Bool)
    (i : Fin k) : (R.append k G).valN x (q + R.m + i) =
      (G i).func fun s => (R.append k G).valN x ((G i).preds s) := by
  have h1 := (R.append k G).valN_gate x (Fin.natAdd R.m i)
  simp only [Fin.val_natAdd] at h1
  conv_lhs => rw [Nat.add_assoc]
  rw [h1, append_gate_natAdd]
  rfl

theorem wires_append (k : ℕ) (G : (i : Fin k) → RawGate (q + R.m + i)) :
    (R.append k G).wires = R.wires + ∑ i, (G i).arity := by
  show ∑ i : Fin (R.m + k), ((R.append k G).gate i).arity = _
  rw [Fin.sum_univ_add]
  simp only [append_gate_castAdd, append_gate_natAdd]
  rfl

theorem faninLE_append (k : ℕ) (G : (i : Fin k) → RawGate (q + R.m + i)) {φ : ℕ}
    (hR : R.FaninLE φ) (hG : ∀ i, (G i).arity ≤ φ) : (R.append k G).FaninLE φ := by
  intro i
  refine Fin.addCases (motive := fun i : Fin (R.m + k) => ((R.append k G).gate i).arity ≤ φ)
    (fun j => ?_) (fun j => ?_) i
  · rw [append_gate_castAdd]; exact hR j
  · rw [append_gate_natAdd]; exact hG j

theorem valN_withCopy {N : ℕ} (E : Circuit N) (inp : Fin N → Fin (q + R.m)) (x : Fin q → Bool)
    (u : ℕ) (hu : u < N + E.m) :
    (R.withCopy E inp).valN x (R.copyIdx inp u) =
      E.nodeVal (fun t => R.valN x (inp t)) ⟨u, hu⟩ := by
  let y : Fin (N + E.m) → Bool := fun u => (R.withCopy E inp).valN x (R.copyIdx inp u)
  have hin : (fun j => y (Fin.castAdd E.m j)) = fun t => R.valN x (inp t) := by
    funext t
    show (R.withCopy E inp).valN x (R.copyIdx inp t) = _
    rw [copyIdx, dite_eq_left t.isLt]
    exact R.valN_append_lt _ _ x _ (inp _).isLt
  have hy : ∀ i : Fin E.m, y ⟨N + i, Nat.add_lt_add_left i.isLt N⟩ =
      (E.gate i).func fun t =>
        y (Fin.castLE (Nat.add_le_add_left i.isLt.le N) ((E.gate i).preds t)) := by
    intro i
    show (R.withCopy E inp).valN x (R.copyIdx inp (N + i)) = _
    rw [copyIdx, dite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact R.valN_append_gate _ _ x i
  have key := E.eq_nodeVal y hy u hu
  rw [hin] at key
  exact key

theorem wires_withCopy {N : ℕ} (E : Circuit N) (inp : Fin N → Fin (q + R.m)) :
    (R.withCopy E inp).wires = R.wires + E.wires :=
  R.wires_append _ _

theorem faninLE_withCopy {N : ℕ} (E : Circuit N) (inp : Fin N → Fin (q + R.m)) {φ : ℕ}
    (hR : R.FaninLE φ) (hE : E.FaninLE φ) : (R.withCopy E inp).FaninLE φ :=
  R.faninLE_append _ _ hR hE

theorem valN_final (o b : Fin 3 → ℕ) (ho : ∀ j, o j < q + R.m) (hb : ∀ j, b j < q + R.m)
    (x : Fin q → Bool) :
    (R.append 5 (R.finalGates o b ho hb)).valN x (q + R.m + 4) =
      ((xor (R.valN x (o 0)) (R.valN x (b 0)) && xor (R.valN x (o 1)) (R.valN x (b 1))) &&
        xor (R.valN x (o 2)) (R.valN x (b 2))) := by
  have g : ∀ (i : ℕ) (hi : i < 5), (R.append 5 (R.finalGates o b ho hb)).valN x (q + R.m + i) =
      finF i ((R.append 5 (R.finalGates o b ho hb)).valN x (finA o (q + R.m) i))
        ((R.append 5 (R.finalGates o b ho hb)).valN x (finB b (q + R.m) i)) :=
    fun i hi => R.valN_append_gate 5 _ x ⟨i, hi⟩
  have e : ∀ v, v < q + R.m → (R.append 5 (R.finalGates o b ho hb)).valN x v = R.valN x v :=
    R.valN_append_lt _ _ x
  rw [g 4 (by norm_num)]
  simp only [finA, finB, finF]
  rw [show q + R.m + 3 = q + R.m + (3 : ℕ) from rfl, g 3 (by norm_num),
    show q + R.m + 2 = q + R.m + (2 : ℕ) from rfl, g 2 (by norm_num)]
  have g0 := g 0 (by norm_num)
  have g1 := g 1 (by norm_num)
  simp only [Nat.add_zero] at g0
  simp only [finA, finB, finF, Nat.reduceLT, ite_true] at g0 g1 ⊢
  rw [g0, g1, e _ (ho 0), e _ (hb 0), e _ (ho 1), e _ (hb 1), e _ (ho 2), e _ (hb 2)]
  simp

end RawCircuit

namespace Decoder

variable {q N : ℕ} (Dec : Decoder q N)

theorem valN_assemble (E : Circuit N) (i : Fin q → Bool) :
    (Dec.assemble E).valN i (Dec.assembleOut E) =
      ((xor (E.eval (Dec.label i 0)) (Dec.bit i 0) &&
          xor (E.eval (Dec.label i 1)) (Dec.bit i 1)) &&
        xor (E.eval (Dec.label i 2)) (Dec.bit i 2)) := by
  have hfin := (Dec.R3 E).valN_final (Dec.outs E) (fun j => Dec.bOut j) (Dec.outs_lt E)
    (Dec.bOut_lt · (E := E)) i
  have hR1 := Dec.circ.copyIdx_lt (Dec.vOut 0) E.out.isLt
  have hR2 := (Dec.circ.withCopy E (Dec.vOut 0)).copyIdx_lt (Dec.inp1 E) E.out.isLt
  -- the values in `R3` of the nodes of `R2`, `R1` and the decoder
  have e3 : ∀ v, v < q + (Dec.R2 E).m → (Dec.R3 E).valN i v = (Dec.R2 E).valN i v :=
    (Dec.R2 E).valN_append_lt _ _ i
  have e2 : ∀ v, v < q + (Dec.circ.withCopy E (Dec.vOut 0)).m →
      (Dec.R2 E).valN i v = (Dec.circ.withCopy E (Dec.vOut 0)).valN i v :=
    (Dec.circ.withCopy E (Dec.vOut 0)).valN_append_lt _ _ i
  have e1 : ∀ v, v < q + Dec.circ.m →
      (Dec.circ.withCopy E (Dec.vOut 0)).valN i v = Dec.circ.valN i v :=
    Dec.circ.valN_append_lt _ _ i
  have hm1 : (Dec.circ.withCopy E (Dec.vOut 0)).m = Dec.circ.m + E.m := rfl
  have hm2 : (Dec.R2 E).m = Dec.circ.m + E.m + E.m := rfl
  have hbit : ∀ j, (Dec.R3 E).valN i (Dec.bOut j) = Dec.bit i j := by
    intro j
    have := (Dec.bOut j).isLt
    rw [e3 _ (by omega), e2 _ (by omega), e1 _ (by omega)]
    rfl
  have ho0 : (Dec.R3 E).valN i (Dec.outs E 0) = E.eval (Dec.label i 0) := by
    show (Dec.R3 E).valN i (Dec.circ.copyIdx (Dec.vOut 0) E.out) = _
    rw [e3 _ (by omega), e2 _ (by omega)]
    exact Dec.circ.valN_withCopy E (Dec.vOut 0) i _ E.out.isLt
  have ho1 : (Dec.R3 E).valN i (Dec.outs E 1) = E.eval (Dec.label i 1) := by
    show (Dec.R3 E).valN i ((Dec.circ.withCopy E (Dec.vOut 0)).copyIdx (Dec.inp1 E) E.out) = _
    rw [e3 _ (by omega)]
    refine ((Dec.circ.withCopy E (Dec.vOut 0)).valN_withCopy E (Dec.inp1 E) i _ E.out.isLt).trans ?_
    show E.nodeVal _ E.out = E.nodeVal _ E.out
    congr 1
    funext t
    have := (Dec.vOut 1 t).isLt
    exact e1 _ this
  have ho2 : (Dec.R3 E).valN i (Dec.outs E 2) = E.eval (Dec.label i 2) := by
    show (Dec.R3 E).valN i ((Dec.R2 E).copyIdx (Dec.inp2 E) E.out) = _
    refine ((Dec.R2 E).valN_withCopy E (Dec.inp2 E) i _ E.out.isLt).trans ?_
    show E.nodeVal _ E.out = E.nodeVal _ E.out
    congr 1
    funext t
    have := (Dec.vOut 2 t).isLt
    show (Dec.R2 E).valN i (Dec.vOut 2 t) = _
    rw [e2 _ (by omega), e1 _ this]
    rfl
  show ((Dec.R3 E).append 5 _).valN i (q + (Dec.R3 E).m + 4) = _
  rw [hfin, ho0, ho1, ho2, hbit, hbit, hbit]

/-- The function of `D^E` is the function of the circuit before normalization. -/
theorem outVal_test (E : Circuit N) (i : Fin q → Bool) :
    outVal (Dec.test E) i = (Dec.assemble E).valN i (Dec.assembleOut E) := by
  unfold test
  rcases h : (Dec.assemble E).normalize (Dec.assembleOut E) with b | F
  · exact (RawCircuit.normalize_inl h i).symm
  · exact (RawCircuit.normalize_inr h).1 i

theorem wires_assemble (E : Circuit N) :
    (Dec.assemble E).wires = Dec.circ.wires + 3 * E.wires + 10 := by
  have h0 : (Dec.assemble E).wires = (Dec.R3 E).wires + ∑ i, ((Dec.R3 E).finalGates (Dec.outs E)
      (fun j => Dec.bOut j) (Dec.outs_lt E) (Dec.bOut_lt · (E := E)) i).arity :=
    (Dec.R3 E).wires_append _ _
  have h3 : (Dec.R3 E).wires = (Dec.R2 E).wires + E.wires := (Dec.R2 E).wires_withCopy E _
  have h2 : (Dec.R2 E).wires = (Dec.circ.withCopy E (Dec.vOut 0)).wires + E.wires :=
    (Dec.circ.withCopy E (Dec.vOut 0)).wires_withCopy E _
  have h1 : (Dec.circ.withCopy E (Dec.vOut 0)).wires = Dec.circ.wires + E.wires :=
    Dec.circ.wires_withCopy E _
  rw [h0, h3, h2, h1]
  simp [RawCircuit.finalGates, RawGate.two]
  ring

theorem faninLE_assemble (E : Circuit N) {φ : ℕ} (hD : Dec.circ.FaninLE 2) (hE : E.FaninLE φ) :
    (Dec.assemble E).FaninLE (max 2 φ) := by
  have hD' : Dec.circ.FaninLE (max 2 φ) := fun i => (hD i).trans (le_max_left _ _)
  have hE' : E.FaninLE (max 2 φ) := fun i => (hE i).trans (le_max_right _ _)
  have h1 : (Dec.circ.withCopy E (Dec.vOut 0)).FaninLE (max 2 φ) :=
    Dec.circ.faninLE_withCopy E _ hD' hE'
  have h2 : (Dec.R2 E).FaninLE (max 2 φ) :=
    (Dec.circ.withCopy E (Dec.vOut 0)).faninLE_withCopy E _ h1 hE'
  have h3 : (Dec.R3 E).FaninLE (max 2 φ) := (Dec.R2 E).faninLE_withCopy E _ h2 hE'
  exact (Dec.R3 E).faninLE_append _ _ h3 fun i => le_max_left _ _

end Decoder

theorem Literal.val_eq_false_iff {N : ℕ} (l : Literal N) (a : (Fin N → Bool) → Bool) :
    l.val a = false ↔ xor (a l.var) l.pos = true := by
  unfold Literal.val
  cases a l.var <;> cases l.pos <;> simp

/-- **Lemma 8.8 (i).** -/
theorem wp_lem_test_i_holds : wp_lem_test_i := by
  intro W n E
  have h1 : ∀ i, outVal (W.test n E) i = true ↔ ∀ j, ((W.dec n).lit i j).val E.eval = false := by
    intro i
    rw [show W.test n E = (W.dec n).test E from rfl, Decoder.outVal_test, Decoder.valN_assemble]
    simp only [Literal.val_eq_false_iff, Decoder.lit, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ j
      fin_cases j
      exacts [h0, h1, h2]
    · intro h
      exact ⟨⟨h 0, h 1⟩, h 2⟩
  refine ⟨h1, forall_congr' fun i => ?_⟩
  rw [← Bool.not_eq_true, h1 i]
  simp only [not_forall, Bool.not_eq_false]

theorem RawCircuit.wires_le_of_faninLE {q : ℕ} (R : RawCircuit q) (h : R.FaninLE 2) :
    R.wires ≤ 2 * R.m := by
  unfold RawCircuit.wires
  calc ∑ i, (R.gate i).arity ≤ ∑ _i : Fin R.m, 2 := Finset.sum_le_sum fun i _ => h i
    _ = 2 * R.m := by simp [mul_comm]

/-- **Lemma 8.8 (ii).** -/
theorem wp_lem_test_ii_holds : wp_lem_test_ii := by
  rintro W ⟨-, c, hc⟩
  refine ⟨2 * c + 10, ?_⟩
  filter_upwards [eventually_ge_atTop W.n₀, eventually_ge_atTop 1] with n hn hn1
  intro E φ D hφ hD
  obtain ⟨-, hm, hfan, -⟩ := hc n hn
  obtain ⟨-, hw, hf⟩ := RawCircuit.normalize_inr hD
  refine ⟨?_, hf _ ((W.dec n).faninLE_assemble E hfan hφ)⟩
  have h1 := (W.dec n).wires_assemble E
  have h2 := (W.dec n).circ.wires_le_of_faninLE hfan
  have h3 : (W.dec n).circ.wires ≤ 2 * (c * n) := h2.trans (by omega)
  have h4 : D.wires ≤ 2 * (c * n) + 3 * E.wires + 10 := by omega
  nlinarith

/-- **The display after Definition 8.3.** -/
theorem wp_eq_desc_holds : wp_eq_desc := by
  intro N E φ hφ
  set X := N + E.wires + 2 with hX
  set L := E.idxBits with hLdef
  have hL : L + 1 ≤ X := by
    have : L ≤ N + E.wires + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := N + E.wires + 1)).le
    omega
  have hm := E.gates_le_wires
  have hs1 : ∑ i, 2 ^ (E.gate i).arity ≤ E.wires * 2 ^ φ := by
    calc ∑ i, 2 ^ (E.gate i).arity ≤ ∑ _i : Fin E.m, 2 ^ φ :=
          Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num) (hφ i)
      _ = E.m * 2 ^ φ := by simp
      _ ≤ E.wires * 2 ^ φ := Nat.mul_le_mul_right _ hm
  have hs2 : ∑ i, (E.gate i).arity * L = E.wires * L := by
    rw [← Finset.sum_mul]; rfl
  have hdesc : desc E ≤ E.wires * 2 ^ φ + E.wires * L + 5 * L + 1 := by
    unfold desc
    rw [Finset.sum_add_distrib, ← hLdef, hs2]
    omega
  have hP : 1 ≤ 2 ^ φ := Nat.one_le_two_pow
  have hX2 : 2 ≤ X := by omega
  have hX3 : 8 ≤ X ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ X ^ 3 := Nat.pow_le_pow_left hX2 3
  have hX5 : 8 * X ^ 2 ≤ X ^ 5 := by
    calc 8 * X ^ 2 ≤ X ^ 3 * X ^ 2 := Nat.mul_le_mul_right _ hX3
      _ = X ^ 5 := by ring
  have hw : E.wires + 2 ≤ X := by omega
  have hwL : E.wires * L ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have hXX : 6 * X + 1 ≤ 7 * (X * X) := by nlinarith
  have hsq : X ^ 2 = X * X := by ring
  have hpoly : E.wires + E.wires * L + 5 * L + 1 ≤ X ^ 5 := by omega
  have h5 : E.wires * L + 5 * L + 1 ≤ 2 ^ φ * (E.wires * L + 5 * L + 1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hnat : desc E ≤ 2 ^ φ * X ^ 5 := by
    calc desc E ≤ E.wires * 2 ^ φ + E.wires * L + 5 * L + 1 := hdesc
      _ ≤ E.wires * 2 ^ φ + 2 ^ φ * (E.wires * L + 5 * L + 1) := by omega
      _ = 2 ^ φ * (E.wires + E.wires * L + 5 * L + 1) := by ring
      _ ≤ 2 ^ φ * X ^ 5 := Nat.mul_le_mul_left _ hpoly
  have hXR : (0 : ℝ) < (X : ℝ) := by positivity
  have hcast : ((X : ℕ) : ℝ) = (N : ℝ) + E.wires + 2 := by rw [hX]; push_cast; ring
  rw [← hcast, Real.rpow_add two_pos, Real.rpow_natCast, mul_comm (5 : ℝ),
    Real.rpow_mul (by norm_num), Real.rpow_logb two_pos (by norm_num) hXR]
  have : ((desc E : ℕ) : ℝ) ≤ ((2 ^ φ * X ^ 5 : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at this
  rw [show ((5 : ℝ)) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact this

end WP

end EpRigidity
