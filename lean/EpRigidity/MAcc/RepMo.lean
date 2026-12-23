import EpRigidity.MAcc.Rep
import EpRigidity.Proofs.V4.MoFinal

/-!
# The repetition argument for Theorem 3.40

Let `q = q₁ q₂` with `gcd(q₂, mm') = 1`, and let the residue class `t + q₁ℤ` meet both `R` and its
complement. Fix `t` inputs to `1`, repeat each of `n' = ⌊(n - t)/q₁⌋` new inputs `q₁` times, and fix
the remaining inputs to `0`. Then `|rep x| = q₁ |x| + t` (`card_supp_rep`), so
`MOD_q^R(rep x) = MOD_{q₂}^{R'}(x)` with `R' = {r : q₁ r + t ∈ R}` (`modqR_rep`); by the choice of `t`,
`R'` is a nonempty proper subset of `ℤ_{q₂}`. A `MOD_{m'}` gate
stays a `MOD_{m'}` gate, since the fixed ones only shift its accepting set (`modGate1_rep`).
Theorem 3.40 for `q₂` gives `Mo_rem_rep`. `Mo_rem_rep_exp` is the exponential form for every `R`
that is not a union of residue classes modulo `q₁`.

The condition on `R` cannot be dropped (`Mo_rem_rep_needed`). For `q = 6`, `m = 5`, `m' = 2` and
`R = {0, 2, 4}`, the circuit `[1 · g mod 5 ≠ 0]` with the single gate `g = [|x| mod 2 = 0]` computes
`MOD_6^R` for every `n`, although `3 ∤ mm' = 10`.
-/

open Finset

namespace EpRigidity

namespace MAcc

open Classical

/-- The weight of a 0/1 vector is the sum of its coordinates. -/
theorem card_supp_eq {n : ℕ} (x : BVec n) : (ThmM.supp x).card = ∑ i, (x i : ℕ) := by
  have h := ThmM.ip_eq_card x (fun _ => 1)
  have hs : ThmM.supp (fun _ : Fin n => (1 : Fin 2)) = univ := by
    ext i
    simp [ThmM.supp]
  rw [hs, Finset.inter_univ] at h
  rw [← h]
  unfold ip
  beta_reduce
  simp only [fin2_one_val, mul_one]

theorem card_supp_rep {q₁ t n' k : ℕ} (hq : 0 < q₁) (hk : q₁ * n' + t ≤ k) (x : BVec n') :
    (ThmM.supp (rep q₁ t n' k x)).card = q₁ * (ThmM.supp x).card + t := by
  rw [card_supp_eq, card_supp_eq, sum_fin_rep q₁ t n' k x (fun _ b => (b : ℕ)),
    sum_repN hq hk x (fun _ b => (b : ℕ)) (fun _ => rfl)]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, fin2_one_val, mul_one]
  rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => (ext0 x i : ℕ)) n']
  simp only [ext0_fin]

/-- A `MOD_{m'}` gate read through the repetition map is a `MOD_{m'}` gate with shifted
accepting set. -/
theorem modGate1_rep {m' q₁ t n' k : ℕ} (hq : 0 < q₁) (hk : q₁ * n' + t ≤ k) (w : Fin k → ℤ)
    (B : Set (ZMod m')) (x : BVec n') :
    modGate1 m' w B (rep q₁ t n' k x) ↔
      modGate1 m' (repW q₁ n' w)
        {β | β + ((∑ u ∈ range t, wext w (q₁ * n' + u) : ℤ) : ZMod m') ∈ B} x := by
  unfold modGate1
  rw [lin_rep hq hk w x, Int.cast_add, Set.mem_ofPred_eq]

theorem natCast_mul_add_mod {q₁ q₂ : ℕ} (N t : ℕ) :
    ((q₁ * N + t : ℕ) : ZMod (q₁ * q₂)) = ((q₁ * (N % q₂) + t : ℕ) : ZMod (q₁ * q₂)) := by
  have e : q₁ * N + t = (q₁ * (N % q₂) + t) + (q₁ * q₂) * (N / q₂) := by
    calc q₁ * N + t = q₁ * (q₂ * (N / q₂) + N % q₂) + t := by rw [Nat.div_add_mod]
      _ = (q₁ * (N % q₂) + t) + (q₁ * q₂) * (N / q₂) := by ring
  rw [ZMod.natCast_eq_natCast_iff', e, Nat.add_mul_mod_self_left]

theorem modqR_rep {q₁ q₂ t n' k : ℕ} (hq : 0 < q₁) (hk : q₁ * n' + t ≤ k)
    (R : Set (ZMod (q₁ * q₂))) (x : BVec n') :
    modqR (q₁ * q₂) R (rep q₁ t n' k x) ↔
      modqR q₂ {r : ZMod q₂ | ((q₁ * r.val + t : ℕ) : ZMod (q₁ * q₂)) ∈ R} x := by
  unfold modqR
  rw [card_supp_rep hq hk x, Set.mem_ofPred_eq, ZMod.val_natCast, ← natCast_mul_add_mod]

theorem macc_epsMo_pos {m' q c : ℕ} (hm' : 1 ≤ m') (hq : 1 ≤ q) (hc : 1 ≤ c) :
    0 < epsMo m' q c := by
  have hm'R : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  unfold epsMo
  exact div_pos (pow_pos (div_pos (by positivity) hm'R) 2)
    (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) hqR) (by positivity))
      (pow_pos hcR _))

theorem Mo_rem_rep_holds : Mo_rem_rep := by
  intro useD' q₁ q₂ m m' hq₁ hq₂ hm hm' hcop
  have hMo := Mo_thm_holds useD' q₂ m m' hq₂ hm hm' hcop
  dsimp only at hMo ⊢
  obtain ⟨n₀, hn₀⟩ := hMo
  refine ⟨n₀, fun n s t R hn ⟨i, hi⟩ ⟨j, hj⟩ hcomp => ?_⟩
  obtain ⟨a, A, w, B, hA, hf⟩ := hcomp
  have hq : 0 < q₁ := hq₁
  have hkk : q₁ * ((n - t) / q₁) + t ≤ n := by
    have := Nat.mul_div_le (n - t) q₁
    omega
  have hn'0 : n₀ ≤ (n - t) / q₁ := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega)
  have hR'ne : ({r : ZMod q₂ | ((q₁ * r.val + t : ℕ) : ZMod (q₁ * q₂)) ∈ R}).Nonempty := by
    refine ⟨(i : ZMod q₂), ?_⟩
    rw [Set.mem_ofPred_eq, ZMod.val_natCast, ← natCast_mul_add_mod]
    exact hi
  have hR'u : {r : ZMod q₂ | ((q₁ * r.val + t : ℕ) : ZMod (q₁ * q₂)) ∈ R} ≠ Set.univ := by
    intro h
    have hj' : ((j : ℕ) : ZMod q₂) ∈ {r : ZMod q₂ | ((q₁ * r.val + t : ℕ) : ZMod (q₁ * q₂)) ∈ R} := by
      rw [h]
      exact Set.mem_univ _
    rw [Set.mem_ofPred_eq, ZMod.val_natCast, ← natCast_mul_add_mod] at hj'
    exact hj hj'
  have hcomp' : ModModComputesModqR q₂ m m' ((n - t) / q₁) s
      {r : ZMod q₂ | ((q₁ * r.val + t : ℕ) : ZMod (q₁ * q₂)) ∈ R} := by
    refine ⟨a, A, fun l => repW q₁ ((n - t) / q₁) (w l),
      fun l => {β | β + ((∑ u ∈ range t, wext (w l) (q₁ * ((n - t) / q₁) + u) : ℤ) : ZMod m') ∈
        B l}, hA, fun x => ?_⟩
    have := hf (rep q₁ t ((n - t) / q₁) n x)
    rw [modqR_rep hq hkk] at this
    simpa only [modGate1_rep hq hkk] using this
  exact hn₀ ((n - t) / q₁) s _ hn'0 hR'ne hR'u hcomp'

theorem Mo_rem_rep_exp_holds : Mo_rem_rep_exp := by
  intro q₁ q₂ m m' hq₁ hq₂ hm hm' hcop
  have hrep : ∃ n₀ : ℕ, ∀ (n s t : ℕ) (R : Set (ZMod (q₁ * q₂))), q₁ * n₀ + t ≤ n →
      (∃ i : ℕ, ((q₁ * i + t : ℕ) : ZMod (q₁ * q₂)) ∈ R) →
      (∃ j : ℕ, ((q₁ * j + t : ℕ) : ZMod (q₁ * q₂)) ∉ R) →
      ModModComputesModqR (q₁ * q₂) m m' n s R →
      Real.exp (epsMo m' q₂ (m' ^ Dm m) * (((n - t) / q₁ : ℕ) : ℝ) / Dm m) ≤ (s : ℝ) + 1 :=
    Mo_rem_rep_holds false q₁ q₂ m m' hq₁ hq₂ hm hm' hcop
  obtain ⟨n₀, hn₀⟩ := hrep
  have hD : 1 ≤ Dm m := ThmM.Dm_pos m hm
  have hε₂ : 0 < epsMo m' q₂ (m' ^ Dm m) :=
    macc_epsMo_pos (by omega) (by omega) (Nat.one_le_pow _ _ (by omega))
  have hq₁R : (0 : ℝ) < q₁ := by exact_mod_cast hq₁
  have hDR : (0 : ℝ) < Dm m := by exact_mod_cast hD
  have hq₁ne : (q₁ : ℝ) ≠ 0 := hq₁R.ne'
  have hDne : (Dm m : ℝ) ≠ 0 := hDR.ne'
  have hεpos : 0 < epsMo m' q₂ (m' ^ Dm m) / (4 * (q₁ : ℝ) * (Dm m : ℝ)) :=
    div_pos hε₂ (mul_pos (mul_pos (by norm_num) hq₁R) hDR)
  refine ⟨epsMo m' q₂ (m' ^ Dm m) / (4 * (q₁ : ℝ) * (Dm m : ℝ)), hεpos,
    max (q₁ * n₀ + q₁) (8 * q₁), fun R hR n s hn hcomp => ?_⟩
  obtain ⟨a, b, hab, hne⟩ : ∃ a b : ℕ, a % q₁ = b % q₁ ∧
      ¬ (((a : ℕ) : ZMod (q₁ * q₂)) ∈ R ↔ ((b : ℕ) : ZMod (q₁ * q₂)) ∈ R) := by
    by_contra hc
    exact hR fun a b hab => by
      by_contra hn
      exact hc ⟨a, b, hab, hn⟩
  have ha : a = q₁ * (a / q₁) + a % q₁ := (Nat.div_add_mod a q₁).symm
  have hb : b = q₁ * (b / q₁) + a % q₁ := by rw [hab]; exact (Nat.div_add_mod b q₁).symm
  obtain ⟨i, j, hi, hj⟩ : ∃ i j : ℕ, ((q₁ * i + a % q₁ : ℕ) : ZMod (q₁ * q₂)) ∈ R ∧
      ((q₁ * j + a % q₁ : ℕ) : ZMod (q₁ * q₂)) ∉ R := by
    by_cases h1 : ((a : ℕ) : ZMod (q₁ * q₂)) ∈ R
    · have h2 : ((b : ℕ) : ZMod (q₁ * q₂)) ∉ R := fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩
      refine ⟨a / q₁, b / q₁, ?_, ?_⟩
      · rw [← ha]; exact h1
      · rw [← hb]; exact h2
    · have h2 : ((b : ℕ) : ZMod (q₁ * q₂)) ∈ R := by
        by_contra h2
        exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      refine ⟨b / q₁, a / q₁, ?_, ?_⟩
      · rw [← hb]; exact h2
      · rw [← ha]; exact h1
  have htq : a % q₁ < q₁ := Nat.mod_lt a (by omega)
  rw [max_le_iff] at hn
  have hn1 : q₁ * n₀ + a % q₁ ≤ n := by omega
  have hn2 : 4 * (q₁ + a % q₁) ≤ n := by omega
  have h1 := hn₀ n s (a % q₁) R hn1 ⟨i, hi⟩ ⟨j, hj⟩ hcomp
  refine le_trans (Real.exp_le_exp.mpr ?_) h1
  have h2 : n ≤ 4 * (q₁ * ((n - a % q₁) / q₁)) := by
    have e1 := Nat.div_add_mod (n - a % q₁) q₁
    have e2 := Nat.mod_lt (n - a % q₁) (show q₁ > 0 by omega)
    generalize q₁ * ((n - a % q₁) / q₁) = P at e1 ⊢
    generalize (n - a % q₁) % q₁ = r at e1 e2
    omega
  have hfl : (n : ℝ) ≤ 4 * (q₁ : ℝ) * (((n - a % q₁) / q₁ : ℕ) : ℝ) := by
    have : ((n : ℕ) : ℝ) ≤ ((4 * (q₁ * ((n - a % q₁) / q₁)) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    linarith
  calc epsMo m' q₂ (m' ^ Dm m) / (4 * (q₁ : ℝ) * (Dm m : ℝ)) * n
      ≤ epsMo m' q₂ (m' ^ Dm m) / (4 * (q₁ : ℝ) * (Dm m : ℝ)) *
          (4 * (q₁ : ℝ) * (((n - a % q₁) / q₁ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hfl hεpos.le
    _ = epsMo m' q₂ (m' ^ Dm m) * (((n - a % q₁) / q₁ : ℕ) : ℝ) / (Dm m : ℝ) := by
        field_simp

/-- **The condition on `R` is needed.** For `q = 6`, `m = 5`, `m' = 2` and `R = {0, 2, 4}`, one
gate suffices for every `n`: the top gate `[1 · g mod 5 ∈ ℤ_5 ∖ {0}]` over `g = [|x| mod 2 = 0]`. -/
theorem Mo_rem_rep_needed (n : ℕ) : ModModComputesModqR 6 5 2 n 1 {0, 2, 4} := by
  refine ⟨fun _ => 1, {0}ᶜ, fun _ _ => 1, fun _ => {0}, Or.inr rfl, fun x => ?_⟩
  have hN : (∑ i, (1 : ℤ) * ((x i : ℕ) : ℤ)) = (((ThmM.supp x).card : ℕ) : ℤ) := by
    rw [card_supp_eq, Nat.cast_sum]
    simp
  have hT : ∀ P : Prop, ((1 : ℤ) : ZMod 5) * (if P then (1 : ZMod 5) else 0) ∈
      ({0}ᶜ : Set (ZMod 5)) ↔ P := by
    intro P
    by_cases hP : P
    · rw [ite_eq_left hP, Int.cast_one, mul_one, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun _ => hP, fun _ => by decide⟩
    · rw [ite_eq_right hP, mul_zero, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hP⟩
  have hA : ∀ N : ℕ, ((N : ℤ) : ZMod 2) ∈ ({0} : Set (ZMod 2)) ↔ N % 2 = 0 := by
    intro N
    rw [Int.cast_natCast, ← ZMod.natCast_mod N 2, Set.mem_singleton_iff]
    have h2 : N % 2 < 2 := Nat.mod_lt _ (by norm_num)
    generalize N % 2 = r at h2 ⊢
    interval_cases r <;> decide
  have hB : ∀ N : ℕ, ((N : ℕ) : ZMod 6) ∈ ({0, 2, 4} : Set (ZMod 6)) ↔ N % 2 = 0 := by
    intro N
    rw [← ZMod.natCast_mod N 6, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have h6 : N % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have h2 : N % 2 = N % 6 % 2 := by omega
    rw [h2]
    generalize N % 6 = r at h6 ⊢
    interval_cases r <;> decide
  unfold modTop modGate1 modqR
  beta_reduce
  rw [Fin.sum_univ_one, hT, hN, hA, hB]

/-- Consequently the conclusion of Theorem 3.40 does not extend to `q = 6`, `m = 5`, `m' = 2` and
`R = {0, 2, 4}` (Theorem 3.40 itself does not apply, since `gcd(6, 10) = 2`): for every `ε > 0` and
every `n₀` there are `n ≥ n₀` and a circuit of size `1` with `s + 1 < exp(εn)`. -/
theorem Mo_rem_rep_needed' (ε : ℝ) (hε : 0 < ε) (n₀ : ℕ) :
    ∃ n s : ℕ, n₀ ≤ n ∧ ModModComputesModqR 6 5 2 n s {0, 2, 4} ∧
      (s : ℝ) + 1 < Real.exp (ε * n) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨n₀ + N, 1, Nat.le_add_right n₀ N, Mo_rem_rep_needed _, ?_⟩
  have hNle : (N : ℝ) ≤ ((n₀ + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n₀
  have h1 : (1 : ℝ) < ε * ((n₀ + N : ℕ) : ℝ) := by
    have h2 : ε * (1 / ε) = 1 := by field_simp
    have h3 : ε * (1 / ε) < ε * N := mul_lt_mul_of_pos_left hN hε
    nlinarith
  have h3 := Real.add_one_le_exp (ε * ((n₀ + N : ℕ) : ℝ))
  rw [Nat.cast_one]
  linarith

end MAcc

end EpRigidity
