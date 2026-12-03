import EpRigidity.Proofs.V4.FrameAdditive
import EpRigidity.Proofs.V4.ModmDiag1

/-!
# Counting tools for configurations of active gates

* Summing over `x`: if `#{y : P(x, y)} ≤ A` for every `x` in a set `Typ`, then
  `Pr[P] ≤ A/2^k + Pr[x ∉ Typ]`.
* The jump `T^d_u[i, j]` over `ℤ_m` depends on `d` only through its cell, that is, through the number
  of differences `u(i') − u(j') ≥ d`. Hence a set of gates together with the cells of their cuts
  determines the weighted sum of their jumps.
* The configurations (sets of at most `a` pairs `(l, cell)` with `l ∈ S` and a cell among `k² + 1`
  values) number at most `(1 + 2|S|k²)^a` for `k ≥ 1`.
* A family of pairwise disjoint subsets of a nonempty set `U`, each of size at least `|U|/4`, has at most
  `4` members.
-/

open Finset

namespace EpRigidity

namespace RDCore

open TP Classical

variable {k : ℕ}

/-- Summing a bound for each `x` of a set `Typ` (and the trivial bound `2^k` outside it). -/
theorem prXY_le_perx (P : BVec k → BVec k → Prop) (Typ : BVec k → Prop) (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ x, Typ x → ((univ.filter fun y => P x y).card : ℝ) ≤ A) :
    prXY P ≤ A / 2 ^ k + prX (fun x => ¬ Typ x) := by
  have hperx : ∀ x : BVec k, ((univ.filter fun y => P x y).card : ℝ) ≤
      A + if Typ x then 0 else 2 ^ k := by
    intro x
    by_cases hx : Typ x
    · rw [if_pos hx, add_zero]
      exact h x hx
    · rw [if_neg hx]
      have h1 := card_le_univ (univ.filter fun y => P x y)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      have : ((univ.filter fun y => P x y).card : ℝ) ≤ 2 ^ k := by exact_mod_cast h1
      linarith
  have hcount := FrameAdditive.card_filter_prod_fst P
  have htot : ((univ.filter fun p : BVec k × BVec k => P p.1 p.2).card : ℝ) ≤
      2 ^ k * A + 2 ^ k * (univ.filter fun x : BVec k => ¬ Typ x).card := by
    rw [hcount]
    push_cast
    calc ∑ x : BVec k, ((univ.filter (P x)).card : ℝ)
        ≤ ∑ x : BVec k, (A + if Typ x then 0 else 2 ^ k) := sum_le_sum fun x _ => hperx x
      _ = 2 ^ k * A + 2 ^ k * (univ.filter fun x : BVec k => ¬ Typ x).card := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          have : ∑ x : BVec k, (if Typ x then (0 : ℝ) else 2 ^ k) =
              ∑ x : BVec k, (2 ^ k * if ¬ Typ x then (1 : ℝ) else 0) := by
            refine sum_congr rfl fun x _ => ?_
            by_cases h : Typ x <;> simp [h]
          rw [this, ← mul_sum, sum_boole]
          push_cast
          ring
  unfold prXY prX
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have e : (A / 2 ^ k + ((univ.filter fun x : BVec k => ¬ Typ x).card : ℝ) / 2 ^ k) * 4 ^ k =
      2 ^ k * A + 2 ^ k * (univ.filter fun x : BVec k => ¬ Typ x).card := by
    rw [h4]
    field_simp
  rw [div_le_iff₀ (by positivity)]
  convert htot using 1
  rw [← e]
  congr 4
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- The jump over `ℤ_m` depends on the cut only through its cell. -/
theorem jumpZm_eq_of_rank {m : ℕ} (u : Fin k → ℝ) {d d' : ℝ} (h : DT.rankAt u d = DT.rankAt u d')
    (i j : Fin k) : jumpZm m u d i j = jumpZm m u d' i j := by
  have h1 : u i - u j ∈ DT.diffs u := mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
  have h0 : (0 : ℝ) ∈ DT.diffs u := mem_image.mpr ⟨(i, i), mem_univ _, sub_self _⟩
  unfold jumpZm
  rw [if_congr ((DT.le_iff_rankAt h1 d).trans (by rw [h]) |>.trans (DT.le_iff_rankAt h1 d').symm)
    rfl rfl, if_congr ((DT.le_iff_rankAt h0 d).trans (by rw [h]) |>.trans
      (DT.le_iff_rankAt h0 d').symm) rfl rfl]

variable {N : ℕ}

/-- The configuration of a set `A` of gates at `(x, y)`: the gates with the cells of their cuts. -/
noncomputable def cfgOf (g : Fin N → DirGate k) (A : Finset (Fin N)) (x y : BVec k) :
    Finset (Fin N × ℕ) :=
  A.image fun l => (l, DT.rankAt (g l).u (cut (g l) x y))

/-- Equal configurations give equal weighted jump sums. -/
theorem sum_eq_of_cfg {m : ℕ} (c : Fin N → ZMod m) (g : Fin N → DirGate k) {x y y' : BVec k}
    {A A' : Finset (Fin N)} (h : cfgOf g A x y = cfgOf g A' x y') (i j : Fin k) :
    ∑ l ∈ A, c l * jumpZm m (g l).u (cut (g l) x y) i j =
      ∑ l ∈ A', c l * jumpZm m (g l).u (cut (g l) x y') i j := by
  have hA : A = A' := by
    have := congrArg (fun T => T.image Prod.fst) h
    simpa [cfgOf, Finset.image_image, Function.comp_def] using this
  subst hA
  refine sum_congr rfl fun l hl => ?_
  have hmem : (l, DT.rankAt (g l).u (cut (g l) x y)) ∈ cfgOf g A x y' :=
    h ▸ mem_image_of_mem _ hl
  obtain ⟨l', _, hll'⟩ := mem_image.mp hmem
  simp only [Prod.mk.injEq] at hll'
  obtain ⟨rfl, hr⟩ := hll'
  rw [jumpZm_eq_of_rank _ hr.symm i j]

/-- The configuration space: at most `a` pairs `(l, r)` with `l ∈ S` and `r ≤ k²`. -/
noncomputable def cfgSpace (S : Finset (Fin N)) (a : ℕ) : Finset (Finset (Fin N × ℕ)) :=
  (S ×ˢ range (k ^ 2 + 1)).powerset.filter fun T => T.card ≤ a

theorem cfgOf_mem (g : Fin N → DirGate k) {A S : Finset (Fin N)} (hAS : A ⊆ S) {a : ℕ}
    (ha : A.card ≤ a) (x y : BVec k) : cfgOf g A x y ∈ cfgSpace (k := k) S a := by
  simp only [cfgSpace, mem_filter, mem_powerset]
  refine ⟨fun lr hlr => ?_, card_image_le.trans ha⟩
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hlr
  simp only [mem_product, mem_range]
  exact ⟨hAS hl, Nat.lt_succ_of_le (DT.rankAt_le _ _)⟩

theorem card_cfgSpace_le (S : Finset (Fin N)) (a : ℕ) (hk : 1 ≤ k) :
    ((cfgSpace (k := k) S a).card : ℝ) ≤ (1 + 2 * (S.card : ℝ) * k ^ 2) ^ a := by
  refine (FrameClosure.card_small_subsets_le _ a).trans ?_
  rw [card_product, card_range]
  push_cast
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : (S.card : ℝ) * (k ^ 2 + 1) ≤ 2 * S.card * k ^ 2 := by
    have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    nlinarith [mul_le_mul_of_nonneg_left hk2 h0]
  gcongr

/-- Pairwise disjoint subsets of a nonempty `U`, each of size at least `|U|/4`, are at most `4`. -/
theorem card_family_le_four {α : Type*} (U : Finset α) (F : Finset (Finset α))
    (hsub : ∀ Z ∈ F, Z ⊆ U) (hdisj : ∀ Z ∈ F, ∀ Z' ∈ F, Z ≠ Z' → Disjoint Z Z')
    (hbig : ∀ Z ∈ F, (U.card : ℝ) / 4 ≤ Z.card) (hU : 0 < U.card) : F.card ≤ 4 := by
  have h1 : (F.biUnion id).card = ∑ Z ∈ F, Z.card :=
    card_biUnion fun Z hZ Z' hZ' hne => hdisj Z hZ Z' hZ' hne
  have h2 : (F.biUnion id).card ≤ U.card := card_le_card (biUnion_subset.mpr hsub)
  have h3 : (F.card : ℝ) * ((U.card : ℝ) / 4) ≤ ∑ Z ∈ F, (Z.card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hbig
  have h4 : ∑ Z ∈ F, (Z.card : ℝ) ≤ U.card := by
    rw [h1] at h2
    exact_mod_cast h2
  have hU' : (0 : ℝ) < U.card := by exact_mod_cast hU
  have : (F.card : ℝ) ≤ 4 := by nlinarith
  exact_mod_cast this

end RDCore

end EpRigidity
