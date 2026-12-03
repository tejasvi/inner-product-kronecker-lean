import EpRigidity.Statements.S7Rank

/-!
# Pair isolation (Lemma 7.87)

Let `r ∈ ℝ^p` (for the lemma, the ramp `R_{a,b}`) and `z(x, y) = ⟨r + η, x⟩ + ⟨v, y⟩` on
`{0,1}^p × {0,1}^p`.

* For an ordered pair of distinct inputs `(x, y) ≠ (x', y')`, the equation `z(x, y) = z(x', y')` is the
  affine equation `⟨x − x', η⟩ + ⟨y − y', v⟩ = ⟨r, x' − x⟩` in `(η, v)`, whose linear part is nonzero.
  Outside these finitely many hyperplanes, `z` is injective.
* A point of the box `[−L, L]^p × [−ω, ω]^p` outside all of them exists: on the moment curve
  `η_i = t^{i+1}`, `v_i = t^{p+i+1}`, each equation becomes a nonzero polynomial equation in `t` (the
  coefficient of `t^{i+1}` is `x_i − x'_i` and that of `t^{p+i+1}` is `y_i − y'_i`), so only finitely
  many `t` are excluded, while `(0, min(1, L, ω))` is infinite and the curve stays in the box there.
* If `z` is injective, let `ε > 0` be smaller than all gaps between distinct values of `z`.  For each
  input `s` with `f(s) = 1` take the gates `[z ≥ z(s)]` and `[z ≥ z(s) + ε]`, whose sum is `[· = s]`
  modulo `2`; for `f(s) = 0` take `[z ≥ z(s)]` twice.  These `2 · 4^p` gates have `x`-direction
  `r + η` (ramp unit `1`) and `y`-weights `v`, and their parity is `f`.
-/

open Finset

namespace EpRigidity

open TP Classical

namespace RankPI

variable {p : ℕ}

/-- Ordered pairs of distinct inputs. -/
abbrev Pairs (p : ℕ) := {q : (BVec p × BVec p) × (BVec p × BVec p) // q.1 ≠ q.2}

/-- The linear part `(x − x', y − y')` of the equation `z(x, y) = z(x', y')`. -/
noncomputable def hyp (q : Pairs p) : (Fin p → ℝ) × (Fin p → ℝ) :=
  (fun i => bval q.1.1.1 i - bval q.1.2.1 i, fun i => bval q.1.1.2 i - bval q.1.2.2 i)

/-- The right-hand side `⟨r, x' − x⟩` of the equation `z(x, y) = z(x', y')`. -/
noncomputable def rhs (r : Fin p → ℝ) (q : Pairs p) : ℝ :=
  ∑ i, r i * (bval q.1.2.1 i - bval q.1.1.1 i)

/-- The form `z(x, y) = ⟨r + η, x⟩ + ⟨v, y⟩`. -/
noncomputable def zf (r η v : Fin p → ℝ) (s : BVec p × BVec p) : ℝ :=
  ∑ i, (r i + η i) * bval s.1 i + ∑ i, v i * bval s.2 i

lemma bval_inj {x x' : BVec p} (h : ∀ i, bval x i = bval x' i) : x = x' := by
  funext i
  have := h i
  simp only [bval, Nat.cast_inj] at this
  exact Fin.ext this

lemma hyp_ne (q : Pairs p) : hyp q ≠ 0 := by
  intro h
  apply q.2
  have h1 : ∀ i, bval q.1.1.1 i = bval q.1.2.1 i := fun i => by
    have := congrFun (congrArg Prod.fst h) i
    simp only [hyp, Prod.fst_zero, Pi.zero_apply] at this
    linarith
  have h2 : ∀ i, bval q.1.1.2 i = bval q.1.2.2 i := fun i => by
    have := congrFun (congrArg Prod.snd h) i
    simp only [hyp, Prod.snd_zero, Pi.zero_apply] at this
    linarith
  exact Prod.ext (bval_inj h1) (bval_inj h2)

/-- Outside the hyperplanes, `z` is injective. -/
lemma zf_inj (r η v : Fin p → ℝ)
    (h : ∀ q : Pairs p, ∑ i, (hyp q).1 i * η i + ∑ i, (hyp q).2 i * v i ≠ rhs r q) :
    Function.Injective (zf r η v) := by
  intro s s' hss
  by_contra hne
  apply h ⟨(s, s'), hne⟩
  rw [← sub_eq_zero]
  have key : ∑ i, (hyp ⟨(s, s'), hne⟩).1 i * η i + ∑ i, (hyp ⟨(s, s'), hne⟩).2 i * v i -
      rhs r ⟨(s, s'), hne⟩ = zf r η v s - zf r η v s' := by
    simp only [hyp, rhs, zf, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [key, hss, sub_self]

/-- The equation of a pair restricted to the moment curve. -/
noncomputable def poly (r : Fin p → ℝ) (q : Pairs p) : Polynomial ℝ :=
  ∑ i : Fin p, Polynomial.C ((hyp q).1 i) * Polynomial.X ^ ((i : ℕ) + 1) +
    ∑ i : Fin p, Polynomial.C ((hyp q).2 i) * Polynomial.X ^ (p + (i : ℕ) + 1) -
    Polynomial.C (rhs r q)

lemma poly_eval (r : Fin p → ℝ) (q : Pairs p) (t : ℝ) :
    (poly r q).eval t = ∑ i, (hyp q).1 i * t ^ ((i : ℕ) + 1) +
      ∑ i, (hyp q).2 i * t ^ (p + (i : ℕ) + 1) - rhs r q := by
  simp [poly, Polynomial.eval_finsetSum]

lemma poly_coeff_fst (r : Fin p → ℝ) (q : Pairs p) (i0 : Fin p) :
    (poly r q).coeff ((i0 : ℕ) + 1) = (hyp q).1 i0 := by
  have h2 : ∀ i : Fin p, ¬ ((i0 : ℕ) + 1 = p + (i : ℕ) + 1) := fun i => by omega
  have h1 : ∀ i : Fin p, ((i0 : ℕ) + 1 = (i : ℕ) + 1) ↔ i = i0 := fun i => by
    rw [Nat.add_right_cancel_iff, eq_comm, Fin.val_inj]
  simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, h1, h2, if_false, sum_const_zero,
    sum_ite_eq', mem_univ, if_true, add_zero, Nat.add_one_ne_zero, sub_zero]

lemma poly_coeff_snd (r : Fin p → ℝ) (q : Pairs p) (i0 : Fin p) :
    (poly r q).coeff (p + (i0 : ℕ) + 1) = (hyp q).2 i0 := by
  have h1 : ∀ i : Fin p, ¬ (p + (i0 : ℕ) + 1 = (i : ℕ) + 1) := fun i => by omega
  have h2 : ∀ i : Fin p, (p + (i0 : ℕ) + 1 = p + (i : ℕ) + 1) ↔ i = i0 := fun i => by
    rw [Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, eq_comm, Fin.val_inj]
  simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, h1, h2, if_false, sum_const_zero,
    sum_ite_eq', mem_univ, if_true, zero_add, Nat.add_one_ne_zero, sub_zero]

lemma poly_ne_zero (r : Fin p → ℝ) (q : Pairs p) : poly r q ≠ 0 := by
  intro h0
  apply hyp_ne q
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := poly_coeff_fst r q i
    rw [h0, Polynomial.coeff_zero] at this
    exact this.symm
  · have := poly_coeff_snd r q i
    rw [h0, Polynomial.coeff_zero] at this
    exact this.symm

/-- A point of the box outside all the hyperplanes. -/
lemma exists_good (r : Fin p → ℝ) (L ω : ℝ) (hL : 0 < L) (hω : 0 < ω) :
    ∃ η v : Fin p → ℝ, (∀ i, |η i| ≤ L) ∧ (∀ i, |v i| ≤ ω) ∧
      ∀ q : Pairs p, ∑ i, (hyp q).1 i * η i + ∑ i, (hyp q).2 i * v i ≠ rhs r q := by
  have hδ : (0 : ℝ) < min 1 (min L ω) := lt_min one_pos (lt_min hL hω)
  have hfin : (⋃ q : Pairs p, {t : ℝ | (poly r q).IsRoot t}).Finite :=
    Set.finite_iUnion fun q => Polynomial.finite_setOfPred_isRoot (poly_ne_zero r q)
  obtain ⟨t, ⟨ht0, htδ⟩, htB⟩ := ((Set.Ioo_infinite hδ).sdiff hfin).nonempty
  have ht1 : t ≤ 1 := (htδ.trans_le (min_le_left _ _)).le
  have htL : t ≤ L := (htδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have htω : t ≤ ω := (htδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  refine ⟨fun i => t ^ ((i : ℕ) + 1), fun i => t ^ (p + (i : ℕ) + 1), fun i => ?_, fun i => ?_,
    fun q hq => htB ?_⟩
  · rw [abs_of_pos (pow_pos ht0 _)]
    exact (pow_le_of_le_one ht0.le ht1 (by omega)).trans htL
  · rw [abs_of_pos (pow_pos ht0 _)]
    exact (pow_le_of_le_one ht0.le ht1 (by omega)).trans htω
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨q, by rw [Polynomial.IsRoot, poly_eval, hq, sub_self]⟩

/-- Pair isolation: if `z` is injective, every function is the parity of `2 · 4^p` gates with
`x`-direction `r + η` and `y`-weights `v`. -/
lemma circuit (r η v : Fin p → ℝ) (hinj : Function.Injective (zf r η v))
    (f : BVec p → BVec p → Prop) :
    ∃ (N : ℕ) (g : Fin N → ThrGate p), N ≤ 2 * 4 ^ p ∧ (∀ l, (g l).w = fun i => r i + η i) ∧
      (∀ l, (g l).v = v) ∧ ∀ x y, ((∑ l, if (g l).fires x y then (1 : ZMod 2) else 0) = 1 ↔ f x y) := by
  set z := zf r η v with hz
  let F : (BVec p × BVec p) × (BVec p × BVec p) → ℝ :=
    fun st => if z st.1 = z st.2 then 1 else |z st.1 - z st.2|
  set ε : ℝ := (univ : Finset ((BVec p × BVec p) × (BVec p × BVec p))).inf' univ_nonempty F
    with hεdef
  have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun st _ => by
    simp only [F]
    split_ifs with h
    · exact one_pos
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  have hgap : ∀ s t, s ≠ t → ε ≤ |z s - z t| := fun s t hst => by
    have := Finset.inf'_le F (mem_univ (s, t))
    simp only [F, if_neg (fun h => hst (hinj h))] at this
    exact this
  let gate : Fin 2 × (BVec p × BVec p) → ThrGate p := fun cs =>
    ⟨fun i => r i + η i, v, z cs.2 + if cs.1 = 1 ∧ f cs.2.1 cs.2.2 then ε else 0⟩
  refine ⟨Fintype.card (Fin 2 × (BVec p × BVec p)), gate ∘ (Fintype.equivFin _).symm, ?_,
    fun l => rfl, fun l => rfl, fun x y => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ← mul_pow]
    norm_num
  · have hfires : ∀ cs, (gate cs).fires x y ↔
        z cs.2 + (if cs.1 = 1 ∧ f cs.2.1 cs.2.2 then ε else 0) ≤ z (x, y) := fun cs => Iff.rfl
    have hsum : (∑ l, if ((gate ∘ (Fintype.equivFin (Fin 2 × (BVec p × BVec p))).symm) l).fires x y
        then (1 : ZMod 2) else 0) = ∑ cs, if (gate cs).fires x y then (1 : ZMod 2) else 0 :=
      Equiv.sum_comp (Fintype.equivFin _).symm (fun cs => if (gate cs).fires x y then 1 else 0)
    have hterm : ∀ s : BVec p × BVec p,
        ((if (gate (0, s)).fires x y then (1 : ZMod 2) else 0) +
          if (gate (1, s)).fires x y then (1 : ZMod 2) else 0) =
        if s = (x, y) then (if f x y then 1 else 0) else 0 := by
      intro s
      rw [hfires, hfires]
      simp only [show ((0 : Fin 2) = 1) = False from propext ⟨fun h => absurd h (by decide),
        False.elim⟩, false_and, if_false, add_zero, true_and]
      by_cases hf : f s.1 s.2
      · rw [if_pos hf]
        by_cases hst : s = (x, y)
        · subst hst
          rw [if_pos le_rfl, if_neg (by linarith), if_pos rfl, if_pos hf]
          rfl
        · rw [if_neg hst]
          have hg := hgap s (x, y) hst
          rcases lt_or_ge (z s) (z (x, y)) with hlt | hge
          · rw [abs_of_neg (by linarith)] at hg
            rw [if_pos hlt.le, if_pos (by linarith)]
            decide
          · have hne : z s ≠ z (x, y) := fun h => hst (hinj h)
            rw [if_neg (by intro h; exact hne (le_antisymm h hge)), if_neg (by linarith)]
            simp
      · rw [if_neg hf, add_zero]
        have : ¬ (s = (x, y) ∧ f x y) := fun h => hf (h.1 ▸ h.2)
        by_cases hst : s = (x, y)
        · rw [if_pos hst, if_neg (fun h => this ⟨hst, h⟩)]
          split_ifs <;> decide
        · rw [if_neg hst]
          split_ifs <;> decide
    rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, ← sum_add_distrib]
    simp only [hterm, sum_ite_eq', mem_univ, if_true]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

end RankPI

open RankPI in
/-- **Lemma 7.87** (pair isolation). -/
theorem nc_lem_PI_holds : nc_lem_PI := by
  intro p _ a _ b L ω hL hω
  refine ⟨⟨Fintype.card (Pairs p), fun j => hyp ((Fintype.equivFin _).symm j),
    fun j => rhs (ramp a b) ((Fintype.equivFin _).symm j), fun j => hyp_ne _, ?_⟩, ?_⟩
  · intro η v _ _ hH
    exact zf_inj (ramp a b) η v fun q => by
      simpa only [Equiv.symm_apply_apply] using hH (Fintype.equivFin _ q)
  · intro f
    obtain ⟨η, v, hη, hv, hgood⟩ := exists_good (ramp a b) L ω hL hω
    obtain ⟨N, g, hN, hw, hv', hcomp⟩ := circuit (ramp a b) η v (zf_inj _ η v hgood) f
    refine ⟨N, g, 1, hN, fun l => ⟨1, ⟨one_pos, b, 0, η, hη, fun i => ?_⟩, fun i => ?_⟩, hcomp⟩
    · rw [hw l]; ring
    · rw [hv' l, mul_one]; exact hv i

end EpRigidity
