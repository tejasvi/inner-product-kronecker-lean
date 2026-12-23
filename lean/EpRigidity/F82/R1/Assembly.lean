import EpRigidity.F82.R1.Hyps
import EpRigidity.F82.R1.Amplify1
import EpRigidity.Proofs.M.Covering

/-!
# Low rank over `𝔽_p`: derandomization and assembly (proof of Theorem 7.1)

Section 7, proof of Theorem 7.1, "Low rank over `𝔽_p`": "Give every gate below the output the error
`ε' = ε/S` ... and fix the coins by averaging. The result is a matrix `C̃` on valid rows and columns that
differs from `C` in at most `εN²` entries ... It is `0/1`-valued, because the approximations have `0/1`
values and the polynomial of Lemma 6.5(b) agrees with a Boolean function."

* `RandMat.exists_good`: a random matrix of pointwise error `≤ ε` has a fixing of its coins that is wrong on
  at most `ε |S|` entries of any finite set `S` of entries (averaging).
* `poly_assembly`: a polynomial `P` that agrees with `f` on `0/1` points, applied entrywise to `0/1`-valued
  approximations of `s` gates, each wrong on at most `ε'|S|` entries of `S`, is wrong on at most
  `s ε' |S|` entries (union bound) and takes values `f(g)` for `0/1` vectors `g`.

(Fixing the coins of each gate separately suffices, because the union bound only uses the number of wrong
entries of each gate.)
-/

namespace EpRigidity.R1

open Finset

open Classical in
/-- **Averaging.**  Some fixing of the coins is wrong on at most `ε |S|` entries of `S`. -/
theorem RandMat.exists_good {X Y F : Type} (R : RandMat X Y F) (T : X → Y → F) (ε : ℝ)
    (hR : R.ErrLe T ε) (S : Finset (X × Y)) :
    ∃ ω, ((S.filter fun q : X × Y => R.M ω q.1 q.2 ≠ T q.1 q.2).card : ℝ) ≤ ε * S.card := by
  classical
  by_contra hcon
  have hgt : ∀ ω, ε * S.card < ((S.filter fun q : X × Y => R.M ω q.1 q.2 ≠ T q.1 q.2).card : ℝ) := by
    intro ω
    by_contra h'
    exact hcon ⟨ω, not_lt.mp h'⟩
  -- `∑_ω w(ω) · #wrong(ω) ≤ ε |S|` by exchanging the sums
  have key : ∑ ω, R.w ω * ((S.filter fun q : X × Y => R.M ω q.1 q.2 ≠ T q.1 q.2).card : ℝ) ≤ ε * S.card := by
    have h1 : ∀ ω, R.w ω * ((S.filter fun q : X × Y => R.M ω q.1 q.2 ≠ T q.1 q.2).card : ℝ) =
        ∑ q ∈ S, (if R.M ω q.1 q.2 ≠ T q.1 q.2 then R.w ω else 0) := by
      intro ω
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ q ∈ S, ∑ ω, (if R.M ω q.1 q.2 ≠ T q.1 q.2 then R.w ω else 0)
        = ∑ q ∈ S, ∑ ω ∈ univ.filter (fun ω => R.M ω q.1 q.2 ≠ T q.1 q.2), R.w ω := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_filter]
      _ ≤ ∑ _q ∈ S, ε := Finset.sum_le_sum fun q _ => hR q.1 q.2
      _ = ε * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- but `∑_ω w(ω) · #wrong(ω) > ∑_ω w(ω) · ε |S| = ε |S|`
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < R.w ω := by
    by_contra h
    have : ∑ ω, R.w ω ≤ 0 := Finset.sum_nonpos fun ω _ => not_lt.mp fun hw => h ⟨ω, hw⟩
    rw [R.w_sum] at this
    norm_num at this
  have hlt : ∑ ω, R.w ω * (ε * S.card) <
      ∑ ω, R.w ω * ((S.filter fun q : X × Y => R.M ω q.1 q.2 ≠ T q.1 q.2).card : ℝ) :=
    Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hgt ω).le (R.w_nonneg ω))
      ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hgt ω₀) hω₀⟩
  rw [← Finset.sum_mul, R.w_sum, one_mul] at hlt
  linarith

/-- **Assembly (union bound).**  `P` agrees with `f` on `0/1` points; the `0/1`-valued approximations `gt j`
of the gate values `G j` are each wrong on at most `ε' |S|` entries of `S`.  Then `P(gt)` is wrong (against
`f(G)`) on at most `s ε' |S|` entries of `S`. -/
theorem poly_assembly {X Y : Type} {p : ℕ} [Fact p.Prime] {s : ℕ} (P : MvPolynomial (Fin s) (ZMod p))
    (f : (Fin s → Fin 2) → ZMod p) (hP : ∀ g, MvPolynomial.eval (ThmM.pt01 g) P = f g)
    (G : Fin s → X → Y → Fin 2) (gt : Fin s → Matrix X Y (ZMod p)) (S : Finset (X × Y)) (ε' : ℝ)
    (herr : ∀ j, ((S.filter fun q : X × Y => gt j q.1 q.2 ≠ ((G j q.1 q.2 : ℕ) : ZMod p)).card : ℝ) ≤
      ε' * S.card) :
    ((S.filter fun q : X × Y => MvPolynomial.eval (fun j => gt j q.1 q.2) P ≠
        f (fun j => G j q.1 q.2)).card : ℝ) ≤ s * ε' * S.card := by
  classical
  have hsub : (S.filter fun q : X × Y => MvPolynomial.eval (fun j => gt j q.1 q.2) P ≠
      f (fun j => G j q.1 q.2)) ⊆
      univ.biUnion (fun j => S.filter fun q : X × Y => gt j q.1 q.2 ≠ ((G j q.1 q.2 : ℕ) : ZMod p)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_biUnion]
    by_contra hnone
    apply hq.2
    have hall : (fun j => gt j q.1 q.2) = ThmM.pt01 (fun j => G j q.1 q.2) := by
      funext j
      by_contra hj
      exact hnone ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq.1, hj⟩⟩
    rw [hall, hP]
  calc ((S.filter fun q : X × Y => MvPolynomial.eval (fun j => gt j q.1 q.2) P ≠
        f (fun j => G j q.1 q.2)).card : ℝ)
      ≤ ((univ.biUnion (fun j => S.filter fun q =>
          gt j q.1 q.2 ≠ ((G j q.1 q.2 : ℕ) : ZMod p))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ j : Fin s, ((S.filter fun q : X × Y => gt j q.1 q.2 ≠ ((G j q.1 q.2 : ℕ) : ZMod p)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin s, ε' * S.card := Finset.sum_le_sum fun j _ => herr j
    _ = s * ε' * S.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- On `0/1`-valued inputs the polynomial takes the values of `f`. -/
theorem poly_eval_bool {p : ℕ} [Fact p.Prime] {s : ℕ} (P : MvPolynomial (Fin s) (ZMod p))
    (f : (Fin s → Fin 2) → ZMod p) (hP : ∀ g, MvPolynomial.eval (ThmM.pt01 g) P = f g)
    (z : Fin s → ZMod p) (hz : ∀ j, z j = 0 ∨ z j = 1) :
    ∃ g : Fin s → Fin 2, MvPolynomial.eval z P = f g := by
  classical
  have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hzg : z = ThmM.pt01 (fun j => if z j = 1 then (1 : Fin 2) else 0) := by
    funext j
    unfold ThmM.pt01
    rcases hz j with h | h
    · simp [h, h01]
    · simp [h]
  refine ⟨fun j => if z j = 1 then 1 else 0, ?_⟩
  rw [← hP]
  exact congrArg (fun v => MvPolynomial.eval v P) hzg

end EpRigidity.R1
