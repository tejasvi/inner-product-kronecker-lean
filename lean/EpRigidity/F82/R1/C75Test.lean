import EpRigidity.F82.R1.Main1

/-!
# The one-sided test and the density of `f_n` (proof of Theorem 7.5)

Section 7, proof of Theorem 7.5: "Let `L` be the input of the output gate and `T_i = [L mod p_i^{e_i} ∉ B_i]`.
The circuit accepts exactly when some `T_i = 1`, so `T_i ≤ f_q` for every `i`. Since `Pr[f_q = 1] ≥ 1/q`, some
`T = T_i` has `Pr[T = 1] ≥ σ₀ := 1/(q r_m)`. Put `p = p_i` and `e = e_i`. By Lemma 6.5(b), `T` is a polynomial
of degree at most `p^e - 1` over `𝔽_p` in the gates. ... Construct the low-rank approximation `C̃` of `T` as in
the proof of Theorem 7.1".

* `test_approx_set`: the approximation `C̃` of `[L mod p^e ∉ B]` for any `B ⊆ ℤ_{p^e}`, with the rank bound
  and error bound of `test_approx` (the polynomial is the record's `pp_poly_gen`, which gives `[· ∉ B]`
  directly); `TestSpecSet` packages its conclusion.
* `card_ipZ_zero`: `N² ≤ n #{(x, y) ∈ (ℤ_n^h)² : ⟨x, y⟩ = 0}`, `N = n^h`, i.e. `Pr[f_n = 1] ≥ 1/n`.
-/

namespace EpRigidity.R1

open Finset

open Classical in
/-- **The approximation `C̃` of the test** `[L mod p^e ∉ B]`, `e = v_p(m)`, for any `B ⊆ ℤ_{p^e}`. -/
theorem test_approx_set {c₀ : ℕ} (hW61 : W_lem61 c₀) (hW51 : W_lem51) (p : ℕ) [Fact p.Prime] :
    ∃ Cp1 Cp2 : ℝ, ∀ (r h b d m : ℕ) [NeZero r] (C : ModCirc (b * h) d m), C.InG c₀ →
      ∀ (B : Set (ZMod (p ^ m.factorization p))) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ Ct : Matrix (Vec r h) (Vec r h) (ZMod p), (∀ x y, Ct x y = 0 ∨ Ct x y = 1) ∧
          IsLowRank ((C.nb + C.na + 1) ^ (p ^ m.factorization p - 1) *
            rGate p Cp1 Cp2 (b * h) C.size (C.nb + C.na) d ε ^ (p ^ m.factorization p - 1)) Ct ∧
          ((univ.filter fun q : Vec r h × Vec r h => Ct q.1 q.2 ≠
              if ((C.Lint (enc r b h q.1) (enc r b h q.2) : ℤ) : ZMod (p ^ m.factorization p)) ∈ B
              then 0 else 1).card : ℝ) ≤
            ((C.nb + C.na : ℕ) : ℝ) * ε * ((univ : Finset (Vec r h × Vec r h)).card : ℝ) := by
  obtain ⟨Cp1, Cp2, Hg⟩ := gate_mats hW61 hW51 p
  refine ⟨Cp1, Cp2, fun r h b d m _ C hC B ε hε hε1 => ?_⟩
  classical
  obtain ⟨e, he⟩ : ∃ e : Fin (C.nb + C.na) ≃ Fin C.nb ⊕ Fin C.na, e = finSumFinEquiv.symm :=
    ⟨_, rfl⟩
  choose M hM01 hMR hMerr using Hg r h b d m C hC ε hε hε1
  -- the test as a polynomial in the gate values
  obtain ⟨P, hPdeg, -, hPsupp, hPval⟩ := EpRigidity.MAcc.pp_poly_gen (p := p) (s := C.nb + C.na)
    (m.factorization p) (fun j => C.a (e j)) B
  obtain ⟨f, hf⟩ : ∃ f : (Fin (C.nb + C.na) → Fin 2) → ZMod p, f = fun g =>
      if ((∑ j, C.a (e j) * ((g j : ℕ) : ℤ) : ℤ) : ZMod (p ^ m.factorization p)) ∈ B then 0 else 1 :=
    ⟨_, rfl⟩
  have hP : ∀ g, MvPolynomial.eval (ThmM.pt01 g) P = f g := by
    intro g
    rw [hPval g, hf]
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
  -- `f(G)` is the test of `L`
  have hsumZ : ∀ x y : Vec r h, (∑ j, C.a (e j) * ((G j x y : ℕ) : ℤ)) =
      C.Lint (enc r b h x) (enc r b h y) := by
    intro x y
    rw [ModCirc.Lint, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hG]
    split_ifs <;> simp
  have hfG : ∀ x y : Vec r h, f (fun j => G j x y) =
      if ((C.Lint (enc r b h x) (enc r b h y) : ℤ) : ZMod (p ^ m.factorization p)) ∈ B
      then 0 else 1 := by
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
    · left
      rfl
    · right
      rfl
  · have hrank := isLowRank_eval (R := rGate p Cp1 Cp2 (b * h) C.size (C.nb + C.na) d ε) P
      (one_le_rGate _ _ _ _ _ _ _ _) hD (fun j => M (e j)) (fun j => hMR (e j))
    exact hrank.mono (Nat.mul_le_mul_right _ hPsupp)
  · have hsub : (univ.filter fun q : Vec r h × Vec r h =>
        MvPolynomial.eval (fun j => M (e j) q.1 q.2) P ≠
          if ((C.Lint (enc r b h q.1) (enc r b h q.2) : ℤ) : ZMod (p ^ m.factorization p)) ∈ B
          then 0 else 1) ⊆
        univ.filter fun q : Vec r h × Vec r h =>
          MvPolynomial.eval (fun j => M (e j) q.1 q.2) P ≠ f (fun j => G j q.1 q.2) := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, fun heq => hq.2 (heq.trans (hfG q.1 q.2))⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hpa

open Classical in
/-- The conclusion of `test_approx_set` for the prime `p` with constants `Cp1`, `Cp2`. -/
def TestSpecSet (c₀ p : ℕ) [Fact p.Prime] (Cp1 Cp2 : ℝ) : Prop :=
  ∀ (r h b d m : ℕ) [NeZero r] (C : ModCirc (b * h) d m), C.InG c₀ →
    ∀ (B : Set (ZMod (p ^ m.factorization p))) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ Ct : Matrix (Vec r h) (Vec r h) (ZMod p), (∀ x y, Ct x y = 0 ∨ Ct x y = 1) ∧
        IsLowRank ((C.nb + C.na + 1) ^ (p ^ m.factorization p - 1) *
          rGate p Cp1 Cp2 (b * h) C.size (C.nb + C.na) d ε ^ (p ^ m.factorization p - 1)) Ct ∧
        ((univ.filter fun q : Vec r h × Vec r h => Ct q.1 q.2 ≠
            if ((C.Lint (enc r b h q.1) (enc r b h q.2) : ℤ) : ZMod (p ^ m.factorization p)) ∈ B
            then 0 else 1).card : ℝ) ≤
          ((C.nb + C.na : ℕ) : ℝ) * ε * ((univ : Finset (Vec r h × Vec r h)).card : ℝ)

theorem test_spec_set {c₀ : ℕ} (hW61 : W_lem61 c₀) (hW51 : W_lem51) (p : ℕ) [Fact p.Prime] :
    ∃ Cp1 Cp2 : ℝ, TestSpecSet c₀ p Cp1 Cp2 :=
  test_approx_set hW61 hW51 p

/-! ### The density of `f_n` -/

theorem ipZ_sub_right {n h : ℕ} (x y z : Vec n h) : ipZ x (y - z) = ipZ x y - ipZ x z := by
  simp only [ipZ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Each fibre of `y ↦ ⟨x, y⟩` is at most as large as its kernel. -/
theorem card_fiber_le_kernel {n h : ℕ} [NeZero n] (x : Vec n h) (t : ZMod n) :
    (univ.filter fun y : Vec n h => ipZ x y = t).card ≤
      (univ.filter fun y : Vec n h => ipZ x y = 0).card := by
  by_cases hne : (univ.filter fun y : Vec n h => ipZ x y = t).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    rw [Finset.mem_filter] at hy₀
    refine Finset.card_le_card_of_injOn (fun y => y - y₀) ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [ipZ_sub_right, hy.2, hy₀.2, sub_self]⟩
    · intro y₁ _ y₂ _ h12
      exact sub_left_injective h12
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

theorem card_ipZ_zero_row {n h : ℕ} [NeZero n] (x : Vec n h) :
    Fintype.card (Vec n h) ≤ n * (univ.filter fun y : Vec n h => ipZ x y = 0).card := by
  calc Fintype.card (Vec n h) = (univ : Finset (Vec n h)).card := Finset.card_univ.symm
    _ = ∑ t : ZMod n, (univ.filter fun y : Vec n h => ipZ x y = t).card :=
        Finset.card_eq_sum_card_fiberwise (fun y _ => Finset.mem_univ (ipZ x y))
    _ ≤ ∑ _t : ZMod n, (univ.filter fun y : Vec n h => ipZ x y = 0).card :=
        Finset.sum_le_sum fun t _ => card_fiber_le_kernel x t
    _ = n * (univ.filter fun y : Vec n h => ipZ x y = 0).card := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

theorem card_filter_pair {V : Type} [Fintype V] (P : V → V → Prop) [DecidableRel P] :
    (univ.filter fun q : V × V => P q.1 q.2).card = ∑ x, (univ.filter fun y => P x y).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm

/-- **`Pr[f_n = 1] ≥ 1/n`**: `N² ≤ n #{(x, y) : ⟨x, y⟩ = 0}`. -/
theorem card_ipZ_zero {n h : ℕ} [NeZero n] :
    Fintype.card (Vec n h) * Fintype.card (Vec n h) ≤
      n * (univ.filter fun q : Vec n h × Vec n h => ipZ q.1 q.2 = 0).card := by
  rw [card_filter_pair (fun x y : Vec n h => ipZ x y = 0), Finset.mul_sum]
  calc Fintype.card (Vec n h) * Fintype.card (Vec n h)
      = ∑ _x : Vec n h, Fintype.card (Vec n h) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ ∑ x : Vec n h, n * (univ.filter fun y : Vec n h => ipZ x y = 0).card :=
        Finset.sum_le_sum fun x _ => card_ipZ_zero_row x

end EpRigidity.R1
