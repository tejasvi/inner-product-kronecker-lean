import EpRigidity.MAcc.ProdStatements
import EpRigidity.Proofs.M.Covering

/-!
# Covers for an arbitrary set of residues modulo `p^e` (Remark 3.4)

`pp_poly_gen` generalizes Lemma 3.8 (`ThmM.pp_poly`). For every `B ⊆ ℤ_{p^e}` the indicator
`[∑ a_j g_j mod p^e ∉ B]` on `{0,1}^s` is a multilinear polynomial over `𝔽_p` of degree at most
`p^e - 1` with at most `(s+1)^{p^e-1}` monomials. Let `Q_t` be the digit polynomials of Lemma 3.7, of
degree at most `p^t`, whose value is the `t`-th base-`p` digit of `N = ∑ ā_j g_j`. Then
`[N mod p^e ∉ B] = ∑_{v ∉ B} ∏_{t < e} (1 - (Q_t - v_t)^{p-1})`. The sum runs over the digit vectors
`v` of the residues outside `B`, and each product has degree at most `∑_t (p-1) p^t = p^e - 1`.
`cover_gen` is Corollary 3.11 (`ThmM.cover`) with this polynomial.
-/

open Finset MvPolynomial

namespace EpRigidity

namespace MAcc

section Poly

variable {p : ℕ} [hp : Fact p.Prime] {s : ℕ}

omit hp in
/-- `∑_{t < e} (⌊N/p^t⌋ mod p) p^t = N mod p^e`. -/
theorem digits_sum (N : ℕ) : ∀ e : ℕ, ∑ t ∈ range e, (N / p ^ t % p) * p ^ t = N % p ^ e
  | 0 => by simp [Nat.mod_one]
  | e + 1 => by
    rw [Finset.sum_range_succ, digits_sum N e, Nat.mod_pow_succ, mul_comm (p ^ e)]

open scoped Classical in
/-- **Lemma 3.8 for an arbitrary set of residues.** -/
theorem pp_poly_gen (e : ℕ) (a : Fin s → ℤ) (B : Set (ZMod (p ^ e))) :
    ∃ P : MvPolynomial (Fin s) (ZMod p),
      P.totalDegree ≤ p ^ e - 1 ∧ (∀ μ ∈ P.support, ∀ j, μ j ≤ 1) ∧
      P.support.card ≤ (s + 1) ^ (p ^ e - 1) ∧
      ∀ g : Fin s → Fin 2, eval (ThmM.pt01 g) P =
        if (((∑ j, a j * ((g j : ℕ) : ℤ) : ℤ)) : ZMod (p ^ e)) ∈ B then 0 else 1 := by
  classical
  have hP0 : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.out.pos e
  obtain ⟨abar, habar⟩ : ∃ abar : Fin s → ℕ,
      abar = fun j => (a j % ((p ^ e : ℕ) : ℤ)).toNat := ⟨_, rfl⟩
  choose Q hQd hQe using fun t => ThmM.binom_poly (p := p) abar univ (p ^ t)
  obtain ⟨G, hG⟩ : ∃ G : MvPolynomial (Fin s) (ZMod p),
      G = ∑ v ∈ univ.filter (fun v : Fin e → Fin p =>
          ((∑ t : Fin e, (v t : ℕ) * p ^ (t : ℕ) : ℕ) : ZMod (p ^ e)) ∉ B),
        ∏ t : Fin e, (1 - (Q t - C ((v t : ℕ) : ZMod p)) ^ (p - 1)) := ⟨_, rfl⟩
  have hGd : G.totalDegree ≤ p ^ e - 1 := by
    rw [hG]
    apply totalDegree_finsetSum_le
    intro v _
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← ThmM.geom_bound e, ← Fin.sum_univ_eq_sum_range (fun t => (p - 1) * p ^ t) e]
    refine Finset.sum_le_sum fun t _ => ?_
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; exact Nat.zero_le _) ?_)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    refine (totalDegree_sub _ _).trans (max_le (hQd t) ?_)
    rw [totalDegree_C]
    exact Nat.zero_le _
  obtain ⟨P, hPd, hml, hcard, hev⟩ := multilinearize G hGd
  refine ⟨P, hPd, hml, hcard, fun g => ?_⟩
  show eval (fun j => ((g j : ℕ) : ZMod p)) P = _
  rw [hev g]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ j, abar j * (g j : ℕ) := ⟨_, rfl⟩
  have hdig : ∀ t : ℕ, eval (fun j => ((g j : ℕ) : ZMod p)) (Q t) =
      ((N / p ^ t : ℕ) : ZMod p) := by
    intro t
    have := hQe t g
    rw [show (fun j => ((g j : ℕ) : ZMod p)) = ThmM.pt01 g from rfl, this, hN]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ThmM.lucas_pow _ t)
  -- the digit vector of `N`
  obtain ⟨d, hd⟩ : ∃ d : Fin e → Fin p, ∀ t, (d t : ℕ) = N / p ^ (t : ℕ) % p :=
    ⟨fun t => ⟨N / p ^ (t : ℕ) % p, Nat.mod_lt _ hp.out.pos⟩, fun t => rfl⟩
  have hind : ∀ v : Fin e → Fin p, eval (fun j => ((g j : ℕ) : ZMod p))
      (∏ t : Fin e, (1 - (Q t - C ((v t : ℕ) : ZMod p)) ^ (p - 1))) = if d = v then 1 else 0 := by
    intro v
    simp only [map_prod, map_sub, map_one, map_pow, eval_C, hdig]
    have hfac : ∀ t : Fin e, (1 - (((N / p ^ (t : ℕ) : ℕ) : ZMod p) - ((v t : ℕ) : ZMod p)) ^ (p - 1))
        = if d t = v t then 1 else 0 := by
      intro t
      rw [ThmM.fermat_bit]
      have hiff : ((N / p ^ (t : ℕ) : ℕ) : ZMod p) - ((v t : ℕ) : ZMod p) = 0 ↔ d t = v t := by
        rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (v t).isLt, Fin.ext_iff,
          hd t]
      by_cases h : d t = v t
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, sub_zero]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, sub_self]
    rw [Finset.prod_congr rfl (fun t _ => hfac t), Finset.prod_boole]
    by_cases h : d = v
    · rw [ite_eq_left (fun t _ => congrFun h t), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (funext fun t => h' t (Finset.mem_univ t))), ite_eq_right h]
  rw [hG, map_sum, Finset.sum_congr rfl (fun v _ => hind v), Finset.sum_ite_eq]
  have hval : (∑ t : Fin e, (d t : ℕ) * p ^ (t : ℕ)) = N % p ^ e := by
    simp only [hd]
    rw [Fin.sum_univ_eq_sum_range (fun t => (N / p ^ t % p) * p ^ t) e, digits_sum]
  have hcongr : ((N : ℕ) : ZMod (p ^ e)) = (((∑ j, a j * ((g j : ℕ) : ℤ) : ℤ)) : ZMod (p ^ e)) := by
    rw [hN]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 : ((abar j : ℕ) : ℤ) = a j % ((p ^ e : ℕ) : ℤ) := by
      rw [habar]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ hP0.ne')
    rw [← Int.cast_natCast (abar j), h1, ZMod.intCast_mod]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval, ZMod.natCast_mod, hcongr]
  by_cases hB : (((∑ j, a j * ((g j : ℕ) : ℤ) : ℤ)) : ZMod (p ^ e)) ∈ B
  · rw [ite_eq_right (fun h => h hB), ite_eq_left hB]
  · rw [ite_eq_left hB, ite_eq_right hB]

end Poly

open scoped Classical in
/-- **Corollary 3.11 for an arbitrary set of residues modulo `p^{v_p(m)}`**: for each `y`, the cover
`[L mod p^{v_p(m)} ∉ B]` is a Young sum in `x` with at most `(s+1)^D` pieces, each with at most
`c = (2w+1)^D` blocks. -/
theorem cover_gen {m w k s : ℕ} (a : Fin s → ℤ) (g : Fin s → SymGate k w) (p : ℕ)
    (hp : p ∈ m.primeFactors) (B : Set (ZMod (p ^ m.factorization p))) :
    ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin ((2 * w + 1) ^ Dm m))
      (φ : BVec k → (Fin s →₀ ℕ) → (Fin ((2 * w + 1) ^ Dm m) → ℕ) → ZMod p),
      𝒥.card ≤ (s + 1) ^ Dm m ∧ ∀ x y : BVec k, ThmM.youngSum 𝒥 lab (φ y) (ThmM.supp x) =
        if (((∑ j, a j * (if (g j).fires x y then (1 : ℤ) else 0) : ℤ)) :
            ZMod (p ^ m.factorization p)) ∈ B then 0 else 1 := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨P, hPd, hml, hcard, hev⟩ := pp_poly_gen (p := p) (m.factorization p) a B
  have hD := ThmM.primePow_le_Dm m p hp
  have hsupp : ∀ μ ∈ P.support, (2 * w + 1) ^ μ.support.card ≤ (2 * w + 1) ^ Dm m := by
    intro μ hμ
    refine Nat.pow_le_pow_right (by omega) ?_
    calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
      _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      _ = μ.sum (fun _ e => e) := rfl
      _ ≤ P.totalDegree := le_totalDegree hμ
      _ ≤ _ := hPd.trans hD
  have hY : ∀ μ : Fin s →₀ ℕ, ∃ (lab : Fin k → Fin ((2 * w + 1) ^ Dm m))
      (Φ : (Fin ((2 * w + 1) ^ Dm m) → ℕ) → BVec k → Prop),
      μ ∈ P.support → ∀ x y : BVec k,
        (∀ j ∈ μ.support, (g j).fires x y) ↔ Φ (ThmM.ct lab (ThmM.supp x)) y := by
    intro μ
    by_cases hμ : μ ∈ P.support
    · obtain ⟨lab, Φ, h⟩ := ThmM.young_struct g μ.support _ (hsupp μ hμ)
      exact ⟨lab, Φ, fun _ => h⟩
    · exact ⟨fun _ => ⟨0, by positivity⟩, fun _ _ => True, fun h => absurd h hμ⟩
  choose lab Φ hΦ using hY
  refine ⟨P.support, lab, fun y μ cv => P.coeff μ * (if Φ μ cv y then 1 else 0), ?_, ?_⟩
  · exact hcard.trans (Nat.pow_le_pow_right (by omega) hD)
  · intro x y
    let z : Fin s → Fin 2 := fun j => if (g j).fires x y then 1 else 0
    have hz := hev z
    rw [show ThmM.pt01 z = fun j => ((z j : ℕ) : ZMod p) from rfl,
      ThmM.eval_multilinear P hml z] at hz
    have hsum : (∑ j, a j * ((z j : ℕ) : ℤ)) =
        ∑ j, a j * (if (g j).fires x y then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z]
      split_ifs <;> simp
    rw [hsum] at hz
    rw [← hz]
    unfold ThmM.youngSum
    refine Finset.sum_congr rfl fun μ hμ => ?_
    show P.coeff μ * (if Φ μ (ThmM.ct (lab μ) (ThmM.supp x)) y then 1 else 0) =
      P.coeff μ * (if ∀ i ∈ μ.support, z i = 1 then 1 else 0)
    congr 1
    have hiff : (∀ i ∈ μ.support, z i = 1) ↔ Φ μ (ThmM.ct (lab μ) (ThmM.supp x)) y := by
      rw [← hΦ μ hμ x y]
      refine forall₂_congr fun i _ => ?_
      simp only [z]
      split_ifs with h <;> simp [h]
    by_cases h : Φ μ (ThmM.ct (lab μ) (ThmM.supp x)) y
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h'))]

end MAcc

end EpRigidity
