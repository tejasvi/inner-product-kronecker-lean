import EpRigidity.Proofs.V6.WPCsp

/-!
# Normalizing construction circuits

A node becomes a constant exactly when `cstN` gives `some b`, and then its value is `b` on every
input. The gates of the normalized circuit are the gates that remain, in their order; a node `v`
that remains gets the index `newIdx v`, and the old node of a new node `u` is `origIdx u`. The
values of the nodes of the normalized circuit are the values of their old nodes, by the
characterization `Circuit.eq_nodeVal` of the values of a circuit. Each new gate has at most as many
predecessors as its old gate, and distinct gates come from distinct old gates.

* `wp_normalize_holds`: the statement `wp_normalize`.
-/

open Real

namespace EpRigidity

namespace WP

namespace RawCircuit

variable {q : ℕ} (R : RawCircuit q)

theorem valN_input (x : Fin q → Bool) {v : ℕ} (h : v < q) : R.valN x v = x ⟨v, h⟩ := by
  rw [valN, dite_eq_left h]

theorem valN_gate (x : Fin q → Bool) (i : Fin R.m) :
    R.valN x (q + i) = (R.gate i).func fun s => R.valN x ((R.gate i).preds s) := by
  rw [valN, dite_eq_right (by omega)]
  have h : q + (i : ℕ) - q < R.m := by omega
  rw [dite_eq_left h]
  have hi : (⟨q + (i : ℕ) - q, h⟩ : Fin R.m) = i := Fin.ext (by simp)
  rw [hi]

theorem cstN_of_lt {v : ℕ} (hv : v < q) : R.cstN v = none := by
  rw [cstN, dite_eq_left hv]

/-- A node that becomes the constant `b` has the value `b` on every input. -/
theorem valN_of_cstN (x : Fin q → Bool) :
    ∀ (v : ℕ) (b : Bool), R.cstN v = some b → R.valN x v = b := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro b hb
    by_cases hvq : v < q
    · rw [R.cstN_of_lt hvq] at hb; exact absurd hb (by simp)
    · by_cases hvm : v - q < R.m
      · obtain ⟨i, rfl⟩ : ∃ i : Fin R.m, v = q + i := ⟨⟨v - q, hvm⟩, by simp; omega⟩
        rw [cstN_gate] at hb
        rw [valN_gate]
        unfold RawGate.cstOf at hb
        split_ifs at hb with h
        cases hb
        congr 1
        funext s
        exact ih _ ((R.gate i).preds s).isLt _ (Option.eq_some_of_isSome (h s))
      · rw [cstN, dite_eq_right hvq, dite_eq_right hvm] at hb; exact absurd hb (by simp)

/-- The old node of the node `u` of the normalized circuit. -/
def origIdx (u : ℕ) : ℕ :=
  if u < q then u else q + if h : u - q < R.normM then (R.orig ⟨u - q, h⟩ : ℕ) else 0

theorem origIdx_newIdx {v : ℕ} (hv : v < q + R.m) (h : R.cstN v = none) :
    R.origIdx (R.newIdx v) = v := by
  by_cases hvq : v < q
  · rw [R.newIdx_of_lt hvq, origIdx, ite_eq_left hvq]
  · rw [R.newIdx_of_ge (by omega) (by omega) h, origIdx, ite_eq_right (by omega)]
    set a := R.survIso.symm ⟨⟨v - q, by omega⟩, R.mem_surv.2 (by
      show R.cstN (q + (v - q)) = none
      rw [Nat.add_sub_cancel' (by omega)]; exact h)⟩ with ha
    have h1 : q + (a : ℕ) - q < R.normM := by have := a.isLt; omega
    rw [dite_eq_left h1]
    have h2 : (⟨q + (a : ℕ) - q, h1⟩ : Fin R.normM) = a := Fin.ext (by simp)
    rw [h2, orig, ha, OrderIso.apply_symm_apply]
    simp only
    omega

theorem card_liveIdx_le (j : Fin R.m) : (R.liveIdx j).card ≤ (R.gate j).arity :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

theorem orig_injective : Function.Injective R.orig :=
  fun _ _ h => R.survIso.injective (Subtype.ext h)

variable {R}

theorem normalize_inl {out : Fin (q + R.m)} {b : Bool} (h : R.normalize out = .inl b)
    (x : Fin q → Bool) : R.valN x out = b := by
  unfold normalize at h
  split_ifs at h with hc
  obtain ⟨c, hcs⟩ := Option.ne_none_iff_exists'.1 hc
  rw [hcs] at h
  cases h
  exact R.valN_of_cstN x _ _ hcs

theorem normalize_inr {out : Fin (q + R.m)} {F : Circuit q} (h : R.normalize out = .inr F) :
    (∀ x, F.eval x = R.valN x out) ∧ F.wires ≤ R.wires ∧ ∀ φ, R.FaninLE φ → F.FaninLE φ := by
  unfold normalize at h
  split_ifs at h with hc
  cases h
  refine ⟨fun x => ?_, ?_, fun φ hφ i => (R.card_liveIdx_le _).trans (hφ _)⟩
  · -- the values of the normalized circuit are the values of the old nodes
    let F := R.normCircuit out hc
    let y : Fin (q + R.normM) → Bool := fun u => R.valN x (R.origIdx u)
    have hin : (fun j => y (Fin.castAdd F.m j)) = x := by
      funext j
      show R.valN x (R.origIdx j) = x j
      rw [origIdx, ite_eq_left j.isLt, R.valN_input x j.isLt]
    have hy : ∀ i : Fin F.m, y ⟨q + i, Nat.add_lt_add_left i.isLt q⟩ =
        (F.gate i).func fun t =>
          y (Fin.castLE (Nat.add_le_add_left i.isLt.le q) ((F.gate i).preds t)) := by
      intro i
      have hoi : R.origIdx (q + i) = q + R.orig i := by
        rw [origIdx, ite_eq_right (by omega)]
        have hi : (i : ℕ) < R.normM := i.isLt
        have h1 : q + (i : ℕ) - q < R.normM := by omega
        rw [dite_eq_left h1]
        have h2 : (⟨q + (i : ℕ) - q, h1⟩ : Fin R.normM) = i := Fin.ext (by simp)
        rw [h2]
      show R.valN x (R.origIdx (q + i)) = _
      rw [hoi, valN_gate]
      show _ = (R.gate (R.orig i)).func _
      congr 1
      funext s
      by_cases hs : R.cstN ((R.gate (R.orig i)).preds s) = none
      · rw [dite_eq_left hs]
        show _ = R.valN x (R.origIdx ((R.liveIdx (R.orig i)).orderEmbOfFin rfl
          (((R.liveIdx (R.orig i)).orderIsoOfFin rfl).symm ⟨_, R.newIdx_mem_liveIdx _ s hs⟩)))
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
        simp only
        rw [R.origIdx_newIdx (lt_of_lt_of_le ((R.gate (R.orig i)).preds s).isLt
          (by have := (R.orig i).isLt; omega)) hs]
      · rw [dite_eq_right hs]
        obtain ⟨c, hcs⟩ := Option.ne_none_iff_exists'.1 hs
        rw [hcs, R.valN_of_cstN x _ _ hcs]
        rfl
    have key := F.eq_nodeVal y hy (R.newIdx out) (R.newIdx_lt out.isLt hc)
    rw [hin] at key
    show F.nodeVal x ⟨R.newIdx out, R.newIdx_lt out.isLt hc⟩ = _
    rw [← key]
    show R.valN x (R.origIdx (R.newIdx out)) = _
    rw [R.origIdx_newIdx out.isLt hc]
  · -- wires
    show ∑ i : Fin R.normM, (R.liveIdx (R.orig i)).card ≤ ∑ j, (R.gate j).arity

    calc ∑ i : Fin R.normM, (R.liveIdx (R.orig i)).card
        ≤ ∑ i : Fin R.normM, (R.gate (R.orig i)).arity :=
          Finset.sum_le_sum fun i _ => R.card_liveIdx_le _
      _ = ∑ j ∈ Finset.univ.map ⟨R.orig, R.orig_injective⟩, (R.gate j).arity :=
          (Finset.sum_map Finset.univ ⟨R.orig, R.orig_injective⟩ fun j => (R.gate j).arity).symm
      _ ≤ ∑ j, (R.gate j).arity := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end RawCircuit

/-- **Normalizing.** -/
theorem wp_normalize_holds : wp_normalize :=
  fun _ _ _ => ⟨fun _ h x => RawCircuit.normalize_inl h x, fun _ h => RawCircuit.normalize_inr h⟩

end WP

end EpRigidity
