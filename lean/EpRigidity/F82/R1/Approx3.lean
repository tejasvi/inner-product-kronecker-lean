import EpRigidity.F82.R1.Approx2
import EpRigidity.MAcc.ProdCover

/-!
# The approximation `C̃` of the single-prime test (proof of Theorem 7.1, "Low rank over `𝔽_p`")

Section 7: "By Lemma 6.5(b), `C` is a polynomial of degree at most `p^e - 1` over `𝔽_p` in the `g_j`. ...
Give every gate below the output the error `ε' = ε/S`, ... and fix the coins by averaging. The result is a
matrix `C̃` on valid rows and columns that differs from `C` in at most `εN²` entries ... It is `0/1`-valued".

* `ModCirc.Lint`: the integer input `L = ∑_j a_j g_j` of the output gate.
* `gate_mats`: every gate below the output, read on encodings of `ℤ_r^h`, has a fixed `0/1` matrix over `𝔽_p`
  with at most `rGate …` rank-one terms that is wrong in at most `ε N²` entries (`bot_approx`, `ao_approx`,
  averaging `RandMat.exists_good`).
* `test_approx`: for a residue `κ` modulo `p^e`, `e = v_p(m)`, the test `[L ≡ κ (mod p^e)]` has a `0/1`
  approximation `C̃` with at most `(S'+1)^{p^e-1} rGate^{p^e-1}` rank-one terms (`S' = nb + na`) that is wrong
  in at most `S' ε N²` entries: the polynomial `MAcc.pp_poly_gen` (the slice test as a multilinear polynomial
  of degree `≤ p^e - 1` in the gate values) applied entrywise to the matrices of `gate_mats`
  (`poly_assembly`, `poly_eval_bool`, `isLowRank_eval`).
-/

namespace EpRigidity.R1

open Finset

open Classical in
/-- The integer input `L = ∑_j a_j g_j` of the output gate. -/
noncomputable def ModCirc.Lint {n d m : ℕ} (C : ModCirc n d m) (x y : BVec n) : ℤ :=
  ∑ j, C.a j * (if C.val x y j then 1 else 0)

open Classical in
theorem ModCirc.out_sum_eq {n d m : ℕ} (C : ModCirc n d m) (x y : BVec n) :
    (∑ j, (C.a j : ZMod m) * (if C.val x y j then (1 : ZMod m) else 0)) = ((C.Lint x y : ℤ) : ZMod m) := by
  rw [ModCirc.Lint, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem cast_fin2_ite (c : Prop) [Decidable c] {p : ℕ} :
    (((if c then (1 : Fin 2) else 0 : Fin 2) : ℕ) : ZMod p) = if c then 1 else 0 := by
  split_ifs <;> simp

/-- The rank bound for all gates below the output.  For `d = 0` there are no AND/OR gates, and only the
bottom-gate bound is used (this keeps the exponent `n^{1/2}` of Theorem 7.1 for `d = 0`). -/
noncomputable def rGate (p : ℕ) (Cp1 Cp2 : ℝ) (n S S' d : ℕ) (ε : ℝ) : ℕ :=
  if d = 0 then max 1 ⌊(2:ℝ) ^ (Cp1 * Real.logb 2 (((n : ℝ) + S + 2) / ε))⌋₊ else
  max 1 (max ⌊(2:ℝ) ^ (Cp1 * Real.logb 2 (((n : ℝ) + S + 2) / ε))⌋₊
    (1 + (⌊(2:ℝ) ^ (bnd51 p Cp2 n S S' d ε)⌋₊ + 1) ^ (p - 1)))

theorem one_le_rGate (p : ℕ) (Cp1 Cp2 : ℝ) (n S S' d : ℕ) (ε : ℝ) : 1 ≤ rGate p Cp1 Cp2 n S S' d ε := by
  unfold rGate
  split_ifs
  · exact le_max_left _ _
  · exact le_max_left _ _

theorem bot_le_rGate (p : ℕ) (Cp1 Cp2 : ℝ) (n S S' d : ℕ) (ε : ℝ) :
    ⌊(2:ℝ) ^ (Cp1 * Real.logb 2 (((n : ℝ) + S + 2) / ε))⌋₊ ≤ rGate p Cp1 Cp2 n S S' d ε := by
  unfold rGate
  split_ifs
  · exact le_max_right _ _
  · exact le_max_of_le_right (le_max_left _ _)

theorem ao_le_rGate (p : ℕ) (Cp1 Cp2 : ℝ) (n S S' d : ℕ) (ε : ℝ) (hd : d ≠ 0) :
    1 + (⌊(2:ℝ) ^ (bnd51 p Cp2 n S S' d ε)⌋₊ + 1) ^ (p - 1) ≤ rGate p Cp1 Cp2 n S S' d ε := by
  unfold rGate
  rw [ite_eq_right hd]
  exact le_max_of_le_right (le_max_right _ _)

open Classical in
/-- **Fixed approximations of the gates** on valid encodings. -/
theorem gate_mats {c₀ : ℕ} (hW61 : W_lem61 c₀) (hW51 : W_lem51) (p : ℕ) [Fact p.Prime] :
    ∃ Cp1 Cp2 : ℝ, ∀ (r h b d m : ℕ) [NeZero r] (C : ModCirc (b * h) d m), C.InG c₀ →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ j : Fin C.nb ⊕ Fin C.na,
        ∃ M : Matrix (Vec r h) (Vec r h) (ZMod p), (∀ x y, M x y = 0 ∨ M x y = 1) ∧
          IsLowRank (rGate p Cp1 Cp2 (b * h) C.size (C.nb + C.na) d ε) M ∧
          ((univ.filter fun q : Vec r h × Vec r h =>
              M q.1 q.2 ≠ if C.val (enc r b h q.1) (enc r b h q.2) j then 1 else 0).card : ℝ) ≤
            ε * ((univ : Finset (Vec r h × Vec r h)).card : ℝ) := by
  obtain ⟨Cp1, -, Hbot⟩ := bot_approx hW61 p
  obtain ⟨Cp2, -, Hao⟩ := ao_approx hW61 hW51 p
  refine ⟨Cp1, Cp2, fun r h b d m _ C hC ε hε hε1 j => ?_⟩
  obtain ⟨R, hRB, hRE, hRrank⟩ : ∃ R : RandMat (Vec r h) (Vec r h) (ZMod p), R.Boolean ∧
      R.ErrLe (fun x y => ind01 (fun x y => C.val x y j) (enc r b h x) (enc r b h y)) ε ∧
      ∀ ω, IsLowRank (rGate p Cp1 Cp2 (b * h) C.size (C.nb + C.na) d ε) (R.M ω) := by
    rcases j with j | g
    · obtain ⟨R, hB, hE, hK⟩ := Hbot r h b d m C hC ε hε hε1 j
      exact ⟨R, hB, hE, fun ω => (hK ω).mono (bot_le_rGate _ _ _ _ _ _ _ _)⟩
    · obtain ⟨R, hB, hE, hK⟩ := Hao r h b d m C hC ε hε hε1 g
      have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos (C.lvl g))
      exact ⟨R, hB, hE, fun ω => (hK ω).mono (ao_le_rGate _ _ _ _ _ _ _ _ hd0)⟩
  obtain ⟨ω, hω⟩ := R.exists_good _ ε hRE univ
  refine ⟨R.M ω, hRB ω, hRrank ω, ?_⟩
  rw [Finset.filter_congr_decidable] at hω
  exact hω

/-- **The approximation `C̃` of the slice test** `[L ≡ κ (mod p^e)]`, `e = v_p(m)`. -/
theorem test_approx {c₀ : ℕ} (hW61 : W_lem61 c₀) (hW51 : W_lem51) (p : ℕ) [Fact p.Prime] :
    ∃ Cp1 Cp2 : ℝ, ∀ (r h b d m : ℕ) [NeZero r] (C : ModCirc (b * h) d m), C.InG c₀ →
      ∀ (κ : ZMod (p ^ m.factorization p)) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ Ct : Matrix (Vec r h) (Vec r h) (ZMod p), (∀ x y, Ct x y = 0 ∨ Ct x y = 1) ∧
          IsLowRank ((C.nb + C.na + 1) ^ (p ^ m.factorization p - 1) *
            rGate p Cp1 Cp2 (b * h) C.size (C.nb + C.na) d ε ^ (p ^ m.factorization p - 1)) Ct ∧
          ((univ.filter fun q : Vec r h × Vec r h => Ct q.1 q.2 ≠
              if ((C.Lint (enc r b h q.1) (enc r b h q.2) : ℤ) : ZMod (p ^ m.factorization p)) = κ
              then 1 else 0).card : ℝ) ≤
            ((C.nb + C.na : ℕ) : ℝ) * ε * ((univ : Finset (Vec r h × Vec r h)).card : ℝ) := by
  obtain ⟨Cp1, Cp2, Hg⟩ := gate_mats hW61 hW51 p
  refine ⟨Cp1, Cp2, fun r h b d m _ C hC κ ε hε hε1 => ?_⟩
  classical
  obtain ⟨e, he⟩ : ∃ e : Fin (C.nb + C.na) ≃ Fin C.nb ⊕ Fin C.na, e = finSumFinEquiv.symm :=
    ⟨_, rfl⟩
  choose M hM01 hMR hMerr using Hg r h b d m C hC ε hε hε1
  -- the slice test as a polynomial in the gate values
  obtain ⟨P, hPdeg, -, hPsupp, hPval⟩ := EpRigidity.MAcc.pp_poly_gen (p := p) (s := C.nb + C.na)
    (m.factorization p) (fun j => C.a (e j)) ({κ}ᶜ : Set (ZMod (p ^ m.factorization p)))
  obtain ⟨f, hf⟩ : ∃ f : (Fin (C.nb + C.na) → Fin 2) → ZMod p, f = fun g =>
      if ((∑ j, C.a (e j) * ((g j : ℕ) : ℤ) : ℤ) : ZMod (p ^ m.factorization p)) = κ then 1 else 0 :=
    ⟨_, rfl⟩
  have hP : ∀ g, MvPolynomial.eval (ThmM.pt01 g) P = f g := by
    intro g
    rw [hPval g, hf]
    simp only [Set.mem_compl_singleton_iff, ne_eq, ite_not]
  -- the gate values as `0/1` vectors
  obtain ⟨G, hG⟩ : ∃ G : Fin (C.nb + C.na) → Vec r h → Vec r h → Fin 2,
      G = fun j x y => if C.val (enc r b h x) (enc r b h y) (e j) then 1 else 0 := ⟨_, rfl⟩
  have herr : ∀ j, ((univ.filter fun q : Vec r h × Vec r h =>
      M (e j) q.1 q.2 ≠ ((G j q.1 q.2 : ℕ) : ZMod p)).card : ℝ) ≤
      ε * ((univ : Finset (Vec r h × Vec r h)).card : ℝ) := by
    intro j
    have hc : ∀ q : Vec r h × Vec r h, ((G j q.1 q.2 : ℕ) : ZMod p) =
        if C.val (enc r b h q.1) (enc r b h q.2) (e j) then 1 else 0 := by
      intro q
      rw [hG]
      exact cast_fin2_ite _
    have hsub : (univ.filter fun q : Vec r h × Vec r h =>
        M (e j) q.1 q.2 ≠ ((G j q.1 q.2 : ℕ) : ZMod p)) ⊆
        univ.filter fun q : Vec r h × Vec r h =>
          M (e j) q.1 q.2 ≠ if C.val (enc r b h q.1) (enc r b h q.2) (e j) then 1 else 0 := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, by rw [← hc q]; exact hq.2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hMerr (e j))
  have hpa := poly_assembly P f hP G (fun j => M (e j)) univ ε herr
  -- `f(G)` is the slice test of `L`
  have hsumZ : ∀ x y : Vec r h, (∑ j, C.a (e j) * ((G j x y : ℕ) : ℤ)) =
      C.Lint (enc r b h x) (enc r b h y) := by
    intro x y
    rw [ModCirc.Lint, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hG]
    split_ifs <;> simp
  have hfG : ∀ x y : Vec r h, f (fun j => G j x y) =
      if ((C.Lint (enc r b h x) (enc r b h y) : ℤ) : ZMod (p ^ m.factorization p)) = κ
      then 1 else 0 := by
    intro x y
    rw [← hsumZ x y, hf]
  -- the degree bound for the monomials
  have hD : ∀ μ ∈ P.support, ∑ j, μ j ≤ p ^ m.factorization p - 1 := by
    intro μ hμ
    have h1 := MvPolynomial.le_totalDegree hμ
    rw [Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)] at h1
    exact h1.trans hPdeg
  refine ⟨fun x y => MvPolynomial.eval (fun j => M (e j) x y) P, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨g, hg⟩ := poly_eval_bool P f hP (fun j => M (e j) x y) (fun j => hM01 (e j) x y)
    simp only [hg, hf]
    split_ifs
    · right
      rfl
    · left
      rfl
  · have hrank := isLowRank_eval (R := rGate p Cp1 Cp2 (b * h) C.size (C.nb + C.na) d ε) P
      (one_le_rGate _ _ _ _ _ _ _ _) hD (fun j => M (e j)) (fun j => hMR (e j))
    exact hrank.mono (Nat.mul_le_mul_right _ hPsupp)
  · have hsub : (univ.filter fun q : Vec r h × Vec r h =>
        MvPolynomial.eval (fun j => M (e j) q.1 q.2) P ≠
          if ((C.Lint (enc r b h q.1) (enc r b h q.2) : ℤ) : ZMod (p ^ m.factorization p)) = κ
          then 1 else 0) ⊆
        univ.filter fun q : Vec r h × Vec r h =>
          MvPolynomial.eval (fun j => M (e j) q.1 q.2) P ≠ f (fun j => G j q.1 q.2) := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, fun heq => hq.2 (heq.trans (hfG q.1 q.2))⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hpa

end EpRigidity.R1
