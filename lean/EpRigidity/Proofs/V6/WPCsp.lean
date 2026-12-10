import EpRigidity.Statements.S8WP

/-!
# The circuit-CSP of a circuit

For a circuit `F` with `q` inputs, the node values on `x` satisfy `v(j) = x_j` for an input `j`
and `v(q + i) = G_i(v(u_1), …, v(u_d))` for gate `i` (`nodeVal_castAdd`, `nodeVal_gate`); an
assignment `y` satisfies the gate constraints of `Φ_F` exactly when it satisfies these equations,
and then `y` is the vector of node values on its restriction to the inputs, by strong induction on
the node. So `y ↦ y|_{inputs}` is a bijection from the satisfying assignments of `Φ_F` onto
`{x : F(x) = 1}`.

* `wp_circuit_gates_le_wires_holds`, `wp_lem_csp_holds`: the statements
  `wp_circuit_gates_le_wires` and `wp_lem_csp`.
-/

namespace EpRigidity

namespace WP

theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

namespace Circuit

variable {q : ℕ} (F : Circuit q)

theorem gates_le_wires : F.m ≤ F.wires := by
  unfold wires
  calc F.m = ∑ _i : Fin F.m, 1 := by simp
    _ ≤ ∑ i, (F.gate i).arity := Finset.sum_le_sum fun i _ => (F.gate i).arity_pos

theorem prefixVal_castAdd (x : Fin q → Bool) : ∀ (i : ℕ) (hi : i ≤ F.m) (j : Fin q),
    F.prefixVal x i hi (Fin.castAdd i j) = x j
  | 0, _, _ => rfl
  | i + 1, hi, j => by
    have h : (Fin.castAdd (i + 1) j : Fin (q + (i + 1))) = Fin.castSucc (Fin.castAdd i j) := rfl
    rw [prefixVal, h, Fin.snoc_castSucc]
    exact prefixVal_castAdd x i _ j

theorem nodeVal_castAdd (x : Fin q → Bool) (j : Fin q) :
    F.nodeVal x (Fin.castAdd F.m j) = x j :=
  F.prefixVal_castAdd x F.m le_rfl j

theorem nodeVal_castLE (x : Fin q → Bool) : ∀ (k i : ℕ) (hik : i + k = F.m) (j : Fin (q + i)),
    F.nodeVal x (Fin.castLE (by omega) j) = F.prefixVal x i (by omega) j
  | 0, i, hik, j => by
    obtain rfl : i = F.m := by omega
    try rfl
  | k + 1, i, hik, j => by
    refine (nodeVal_castLE x k (i + 1) (by omega) (Fin.castSucc j)).trans ?_
    rw [prefixVal, Fin.snoc_castSucc]

theorem prefixVal_last (x : Fin q → Bool) (i : ℕ) (h : i + 1 ≤ F.m) :
    F.prefixVal x (i + 1) h (Fin.last (q + i)) =
      (F.gate ⟨i, h⟩).func fun t =>
        F.prefixVal x i (Nat.le_of_succ_le h) ((F.gate ⟨i, h⟩).preds t) := by
  simp [prefixVal, Fin.snoc]

theorem nodeVal_gate (x : Fin q → Bool) (i : Fin F.m) :
    F.nodeVal x ⟨q + i, Nat.add_lt_add_left i.isLt q⟩ =
      (F.gate i).func fun t =>
        F.nodeVal x (Fin.castLE (Nat.add_le_add_left i.isLt.le q) ((F.gate i).preds t)) := by
  refine (F.nodeVal_castLE x (F.m - (i + 1)) (i + 1) (by omega) (Fin.last (q + i))).trans ?_
  rw [prefixVal_last]
  simp only [Fin.eta]
  congr 1
  funext t
  exact (F.nodeVal_castLE x (F.m - i) i (by omega) _).symm

@[simp] theorem gateScope_zero (i : Fin F.m) :
    F.gateScope i 0 = ⟨q + i, Nat.add_lt_add_left i.isLt q⟩ := rfl

@[simp] theorem gateScope_succ (i : Fin F.m) (t : Fin (F.gate i).arity) :
    F.gateScope i t.succ = Fin.castLE (Nat.add_le_add_left i.isLt.le q) ((F.gate i).preds t) :=
  rfl

theorem gateCon_sat (i : Fin F.m) (y : Fin (q + F.m) → Bool) :
    (F.gateCon i).table (y ∘ (F.gateCon i).scope) = true ↔
      y ⟨q + i, Nat.add_lt_add_left i.isLt q⟩ =
        (F.gate i).func fun t =>
          y (Fin.castLE (Nat.add_le_add_left i.isLt.le q) ((F.gate i).preds t)) := by
  show decide (y (F.gateScope i 0) = (F.gate i).func fun t => y (F.gateScope i t.succ)) = true ↔ _
  rw [decide_eq_true_eq, gateScope_zero]
  simp only [gateScope_succ]

theorem outCon_sat (y : Fin (q + F.m) → Bool) :
    F.outCon.table (y ∘ F.outCon.scope) = true ↔ y F.out = true :=
  Iff.rfl

theorem csp_sat_iff (y : Fin (q + F.m) → Bool) :
    F.csp.Sat y ↔
      (∀ i : Fin F.m, y ⟨q + i, Nat.add_lt_add_left i.isLt q⟩ =
        (F.gate i).func fun t =>
          y (Fin.castLE (Nat.add_le_add_left i.isLt.le q) ((F.gate i).preds t))) ∧
      y F.out = true := by
  show (∀ c ∈ List.ofFn F.gateCon ++ [F.outCon], c.table (y ∘ c.scope) = true) ↔ _
  simp only [List.mem_append, List.mem_ofFn, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun i => (F.gateCon_sat i y).1 (h _ (Or.inl ⟨i, rfl⟩)),
      (F.outCon_sat y).1 (h _ (Or.inr rfl))⟩
  · rintro ⟨hg, ho⟩ c (⟨i, rfl⟩ | rfl)
    · exact (F.gateCon_sat i y).2 (hg i)
    · exact (F.outCon_sat y).2 ho

theorem eq_nodeVal (y : Fin (q + F.m) → Bool)
    (hy : ∀ i : Fin F.m, y ⟨q + i, Nat.add_lt_add_left i.isLt q⟩ =
      (F.gate i).func fun t =>
        y (Fin.castLE (Nat.add_le_add_left i.isLt.le q) ((F.gate i).preds t))) :
    ∀ (j : ℕ) (hj : j < q + F.m),
      y ⟨j, hj⟩ = F.nodeVal (fun j => y (Fin.castAdd F.m j)) ⟨j, hj⟩ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases hjq : j < q
    · exact (F.nodeVal_castAdd (fun j => y (Fin.castAdd F.m j)) ⟨j, hjq⟩).symm
    · obtain ⟨i, rfl⟩ : ∃ i, j = q + i := ⟨j - q, by omega⟩
      have hi : i < F.m := by omega
      have h1 := hy ⟨i, hi⟩
      have h2 := F.nodeVal_gate (fun j => y (Fin.castAdd F.m j)) ⟨i, hi⟩
      simp only at h1 h2
      rw [h1, h2]
      congr 1
      funext t
      have ht := ((F.gate ⟨i, hi⟩).preds t).isLt
      exact ih _ (by omega) _

theorem csp_numSat : F.csp.numSat = Nat.card {x : Fin q → Bool // F.eval x = true} := by
  unfold CircuitCSP.numSat
  apply Nat.card_congr
  exact
    { toFun := fun y => ⟨fun j => y.1 (Fin.castAdd F.m j), by
        have h := (F.csp_sat_iff y.1).1 y.2
        have he := F.eq_nodeVal y.1 h.1 F.out.1 F.out.2
        unfold eval
        rw [← he]; exact h.2⟩
      invFun := fun x => ⟨F.nodeVal x.1, by
        refine (F.csp_sat_iff _).2 ⟨fun i => F.nodeVal_gate x.1 i, x.2⟩⟩
      left_inv := fun y => by
        have h := (F.csp_sat_iff y.1).1 y.2
        apply Subtype.ext
        funext ⟨j, hj⟩
        exact (F.eq_nodeVal y.1 h.1 j hj).symm
      right_inv := fun x => Subtype.ext (funext fun j => F.nodeVal_castAdd x.1 j) }

theorem csp_sigma : F.csp.sigma = F.wires + F.m + 1 := by
  simp [CircuitCSP.sigma, csp, List.sum_ofFn, gateCon, outCon, wires, Finset.sum_add_distrib]

theorem csp_maxArity {φ : ℕ} (hF : F.FaninLE φ) : F.csp.maxArity ≤ φ + 1 := by
  unfold CircuitCSP.maxArity
  apply foldr_max_le
  intro a ha
  simp only [csp, List.map_append, List.map_ofFn, List.mem_append, List.mem_ofFn,
    List.map_cons, List.map_nil, List.mem_singleton] at ha
  rcases ha with ⟨i, rfl⟩ | rfl
  · simp [gateCon, hF i]
  · simp [outCon]

end Circuit

/-- **After Definition 8.3.** -/
theorem wp_circuit_gates_le_wires_holds : wp_circuit_gates_le_wires :=
  fun _ F => F.gates_le_wires

/-- **Lemma 8.5 (i)–(iii).** -/
theorem wp_lem_csp_holds : wp_lem_csp := by
  intro q F φ hF
  refine ⟨F.csp_numSat, F.csp_sigma, ?_, F.csp_maxArity hF⟩
  have := F.gates_le_wires
  rw [F.csp_sigma]; omega

end WP

end EpRigidity
