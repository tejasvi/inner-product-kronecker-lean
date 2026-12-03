import Mathlib
import EpRigidity.Proofs.V4.RandS5c

/-!
# Walks of roots of unity under independent steps: a martingale bound

For `s : Fin n → ℤ_m` the prefix sums are `S_c(s) = ∑_{r<c} s_r`, and for complex coefficients `a`
the walk value is `φ_n(a, s) = ∑_{c≤n} a(c) ψ(S_c(s))`, where `ψ` is the standard additive character of
`ℤ_m`. Under independent steps with law `ν` (weight `∏_r ν(s_r)`) and character mean
`ρ = ∑_b ν(b) ψ(b)`, the mean of `φ_n(a, ·)` is `E_n(a) = ∑_{c≤n} a(c) ρ^c`.

Revealing the last step: with `a'(n) = a(n) + ρ a(n+1)`,
`φ_{n+1}(a, s.b) = φ_n(a', s) + a(n+1) ψ(S_n(s)) (ψ(b) − ρ)` (`wphi_snoc`). Hoeffding's lemma for a
bounded centred variable with finitely many values (`hoeffFin`) then gives
`𝔼 exp(θ Re(φ − E)) ≤ exp(2θ²V)` with `V = ∑_{1≤t≤n} |w_t|²` and `w_t = ∑_{t≤c≤n} a(c) ρ^{c−t}`
(`mgf_walk`). Chernoff's bound, applied to the coefficient vectors `a, −a, −ia, ia`, gives
`Pr[|φ − E| ≥ λ] ≤ 4 exp(−λ²/(16V))` (`tail_abs`). Finally `V ≤ ∑_c |a(c)|²/(1 − |ρ|)²`
(`Vw_le`), and for a probability vector `a`, `|E_n(a)| ≤ √(K ∑_c a(c)²) + |ρ|^K` (`Ew_le`).
-/

open Finset Real

namespace EpRigidity

namespace RDmWalk

variable {m : ℕ} [NeZero m]

/-- The prefix sum `S_c(s) = ∑_{r<c} s_r`. -/
def psum {n : ℕ} (s : Fin n → ZMod m) (c : ℕ) : ZMod m := ∑ r : Fin n with r.val < c, s r

/-- The walk value `φ_n(a, s) = ∑_{c≤n} a(c) ψ(S_c(s))`. -/
noncomputable def wphi (n : ℕ) (a : ℕ → ℂ) (s : Fin n → ZMod m) : ℂ :=
  ∑ c ∈ range (n + 1), a c * ZMod.stdAddChar (psum s c)

/-- The weight `∏_r ν(s_r)` of independent steps with law `ν`. -/
def wtI {n : ℕ} (ν : ZMod m → ℝ) (s : Fin n → ZMod m) : ℝ := ∏ r, ν (s r)

/-- `E_n(a) = ∑_{c≤n} a(c) ρ^c`. -/
noncomputable def Ew (ρ : ℂ) (n : ℕ) (a : ℕ → ℂ) : ℂ := ∑ c ∈ range (n + 1), a c * ρ ^ c

/-- `w_t = ∑_{t≤c≤n} a(c) ρ^{c−t}`. -/
noncomputable def wco (ρ : ℂ) (n : ℕ) (a : ℕ → ℂ) (t : ℕ) : ℂ := ∑ c ∈ Icc t n, a c * ρ ^ (c - t)

/-- `V_n(a) = ∑_{1≤t≤n} |w_t|²`. -/
noncomputable def Vw (ρ : ℂ) (n : ℕ) (a : ℕ → ℂ) : ℝ := ∑ t ∈ Icc 1 n, ‖wco ρ n a t‖ ^ 2

/-- `a'(n) = a(n) + ρ a(n+1)`. -/
noncomputable def aUpd (ρ : ℂ) (n : ℕ) (a : ℕ → ℂ) : ℕ → ℂ :=
  Function.update a n (a n + ρ * a (n + 1))

/-! ## The character -/

theorem psi_sum {ι : Type} (S : Finset ι) (f : ι → ZMod m) :
    (ZMod.stdAddChar (∑ i ∈ S, f i) : ℂ) = ∏ i ∈ S, ZMod.stdAddChar (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem norm_psi (b : ZMod m) : ‖(ZMod.stdAddChar b : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

/-! ## Prefix sums and the last step -/

theorem psum_snoc {n : ℕ} (s : Fin n → ZMod m) (b : ZMod m) (c : ℕ) :
    psum (Fin.snoc s b : Fin (n + 1) → ZMod m) c = psum s c + if n < c then b else 0 := by
  unfold psum
  rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]

theorem psum_of_le {n : ℕ} (s : Fin n → ZMod m) {c : ℕ} (hc : n ≤ c) : psum s c = ∑ r, s r := by
  unfold psum
  rw [sum_filter]
  exact sum_congr rfl fun r _ => if_pos (lt_of_lt_of_le r.isLt hc)

theorem wphi_snoc (ρ : ℂ) {n : ℕ} (a : ℕ → ℂ) (s : Fin n → ZMod m) (b : ZMod m) :
    wphi (n + 1) a (Fin.snoc s b : Fin (n + 1) → ZMod m) =
      wphi n (aUpd ρ n a) s + a (n + 1) * ZMod.stdAddChar (psum s n) * (ZMod.stdAddChar b - ρ) := by
  unfold wphi aUpd
  rw [sum_range_succ (n := n + 1), sum_range_succ, sum_range_succ, Function.update_self]
  have h1 : ∀ c ∈ range n, a c * ZMod.stdAddChar (psum (Fin.snoc s b : Fin (n + 1) → ZMod m) c) =
      Function.update a n (a n + ρ * a (n + 1)) c * ZMod.stdAddChar (psum s c) := by
    intro c hc
    have hc' : c < n := mem_range.mp hc
    rw [Function.update_of_ne hc'.ne, psum_snoc, if_neg (by omega), add_zero]
  rw [sum_congr rfl h1, psum_snoc, if_neg (lt_irrefl n), add_zero, psum_snoc,
    if_pos (Nat.lt_succ_self n), psum_of_le s (Nat.le_succ n), psum_of_le s le_rfl,
    AddChar.map_add_eq_mul]
  ring

theorem Ew_aUpd (ρ : ℂ) (n : ℕ) (a : ℕ → ℂ) : Ew ρ n (aUpd ρ n a) = Ew ρ (n + 1) a := by
  unfold Ew aUpd
  rw [sum_range_succ, sum_range_succ (n := n + 1), sum_range_succ, Function.update_self]
  have : ∑ c ∈ range n, Function.update a n (a n + ρ * a (n + 1)) c * ρ ^ c =
      ∑ c ∈ range n, a c * ρ ^ c :=
    sum_congr rfl fun c hc => by rw [Function.update_of_ne (by simpa using (mem_range.mp hc).ne)]
  rw [this, pow_succ]
  ring

theorem wco_aUpd (ρ : ℂ) {n t : ℕ} (a : ℕ → ℂ) (ht : t ≤ n) :
    wco ρ n (aUpd ρ n a) t = wco ρ (n + 1) a t := by
  unfold wco aUpd
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : t ≤ n + 1), sum_insert (by simp)]
  have : ∀ c ∈ Icc t n, Function.update a n (a n + ρ * a (n + 1)) c * ρ ^ (c - t) =
      a c * ρ ^ (c - t) + if c = n then ρ * a (n + 1) * ρ ^ (n - t) else 0 := by
    intro c _
    by_cases h : c = n
    · subst h; rw [Function.update_self, if_pos rfl]; ring
    · rw [Function.update_of_ne h, if_neg h, add_zero]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' (Icc t n) n, if_pos (by simp [ht]),
    show n + 1 - t = (n - t) + 1 by omega, pow_succ]
  ring

theorem Vw_succ (ρ : ℂ) (n : ℕ) (a : ℕ → ℂ) :
    Vw ρ (n + 1) a = Vw ρ n (aUpd ρ n a) + ‖a (n + 1)‖ ^ 2 := by
  unfold Vw
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1), sum_insert (by simp)]
  have hlast : wco ρ (n + 1) a (n + 1) = a (n + 1) := by
    unfold wco
    simp
  rw [hlast, add_comm]
  congr 1
  exact sum_congr rfl fun t ht => by rw [wco_aUpd ρ a (mem_Icc.mp ht).2]

theorem wtI_snoc {n : ℕ} (ν : ZMod m → ℝ) (s : Fin n → ZMod m) (b : ZMod m) :
    wtI ν (Fin.snoc s b : Fin (n + 1) → ZMod m) = wtI ν s * ν b := by
  unfold wtI
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem sum_snoc {n : ℕ} {M : Type} [AddCommMonoid M] (F : (Fin (n + 1) → ZMod m) → M) :
    ∑ s, F s = ∑ s : Fin n → ZMod m, ∑ b : ZMod m, F (Fin.snoc s b) := by
  rw [← (Fin.snocEquiv (fun _ => ZMod m)).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

theorem wtI_nonneg {n : ℕ} {ν : ZMod m → ℝ} (hν : ∀ b, 0 ≤ ν b) (s : Fin n → ZMod m) :
    0 ≤ wtI ν s := prod_nonneg fun r _ => hν (s r)

theorem sum_wtI {n : ℕ} {ν : ZMod m → ℝ} (h1 : ∑ b, ν b = 1) :
    ∑ s : Fin n → ZMod m, wtI ν s = 1 := by
  unfold wtI
  rw [← Fintype.prod_sum (fun _ : Fin n => ν), h1, prod_const_one]

/-! ## Hoeffding's lemma for finitely many values -/

/-- Hoeffding's lemma: a centred variable with values in `[−B, B]` has
`𝔼 exp(θX) ≤ exp(θ²B²/2)`. -/
theorem hoeffFin {β : Type} [Fintype β] (ν : β → ℝ) (hν : ∀ b, 0 ≤ ν b) (h1 : ∑ b, ν b = 1)
    (X : β → ℝ) (B : ℝ) (hX : ∀ b, |X b| ≤ B) (h0 : ∑ b, ν b * X b = 0) (θ : ℝ) :
    ∑ b, ν b * exp (θ * X b) ≤ exp (θ ^ 2 * B ^ 2 / 2) := by
  have hne : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  obtain ⟨b₀⟩ := hne
  rcases eq_or_lt_of_le ((abs_nonneg _).trans (hX b₀)) with hB | hB
  · have hX0 : ∀ b, X b = 0 := fun b => abs_nonpos_iff.mp (hB ▸ hX b)
    simp only [hX0, mul_zero, exp_zero, mul_one, h1]
    exact one_le_exp (by positivity)
  · have key : ∀ b, exp (θ * X b) ≤
        (B - X b) / (2 * B) * exp (-(θ * B)) + (B + X b) / (2 * B) * exp (θ * B) := by
      intro b
      have hb := abs_le.mp (hX b)
      have ha : 0 ≤ (B - X b) / (2 * B) := div_nonneg (by linarith) (by linarith)
      have hb' : 0 ≤ (B + X b) / (2 * B) := div_nonneg (by linarith) (by linarith)
      have hab : (B - X b) / (2 * B) + (B + X b) / (2 * B) = 1 := by
        field_simp; ring
      have := convexOn_exp.2 (Set.mem_univ (-(θ * B))) (Set.mem_univ (θ * B)) ha hb' hab
      simp only [smul_eq_mul] at this
      have e : (B - X b) / (2 * B) * -(θ * B) + (B + X b) / (2 * B) * (θ * B) = θ * X b := by
        field_simp; ring
      rw [e] at this
      exact this
    calc ∑ b, ν b * exp (θ * X b)
        ≤ ∑ b, ν b * ((B - X b) / (2 * B) * exp (-(θ * B)) +
            (B + X b) / (2 * B) * exp (θ * B)) :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (key b) (hν b)
      _ = (∑ b, ν b) * ((exp (-(θ * B)) + exp (θ * B)) / 2) +
            (∑ b, ν b * X b) * ((exp (θ * B) - exp (-(θ * B))) / (2 * B)) := by
          rw [sum_mul, sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun b _ => ?_
          field_simp
          ring
      _ = cosh (θ * B) := by rw [h1, h0, cosh_eq]; ring
      _ ≤ exp ((θ * B) ^ 2 / 2) := cosh_le_exp_half_sq _
      _ = exp (θ ^ 2 * B ^ 2 / 2) := by ring_nf

/-! ## The moment generating function and the tails -/

/-- The character mean `ρ = ∑_b ν(b) ψ(b)` of the step law. -/
noncomputable def rhoOf (ν : ZMod m → ℝ) : ℂ := ∑ b, (ν b : ℂ) * ZMod.stdAddChar b

theorem norm_rhoOf_le {ν : ZMod m → ℝ} (hν : ∀ b, 0 ≤ ν b) (h1 : ∑ b, ν b = 1) :
    ‖rhoOf ν‖ ≤ 1 := by
  unfold rhoOf
  calc ‖∑ b, (ν b : ℂ) * ZMod.stdAddChar b‖ ≤ ∑ b, ‖(ν b : ℂ) * ZMod.stdAddChar b‖ :=
        norm_sum_le _ _
    _ = ∑ b, ν b := by
        refine sum_congr rfl fun b _ => ?_
        rw [norm_mul, norm_psi, mul_one, Complex.norm_real, Real.norm_of_nonneg (hν b)]
    _ = 1 := h1

theorem mgf_walk {ν : ZMod m → ℝ} (hν : ∀ b, 0 ≤ ν b) (h1 : ∑ b, ν b = 1) (θ : ℝ) :
    ∀ (n : ℕ) (a : ℕ → ℂ),
      ∑ s : Fin n → ZMod m, wtI ν s * exp (θ * (wphi n a s - Ew (rhoOf ν) n a).re) ≤
        exp (2 * θ ^ 2 * Vw (rhoOf ν) n a) := by
  set ρ := rhoOf ν with hρ
  intro n
  induction n with
  | zero =>
    intro a
    simp [wtI, wphi, Ew, Vw, psum]
  | succ n ih =>
    intro a
    rw [sum_snoc]
    set a' := aUpd ρ n a with ha'
    have hpt : ∀ s : Fin n → ZMod m,
        ∑ b, wtI ν (Fin.snoc s b : Fin (n + 1) → ZMod m) *
            exp (θ * (wphi (n + 1) a (Fin.snoc s b : Fin (n + 1) → ZMod m) - Ew ρ (n + 1) a).re) ≤
          exp (2 * θ ^ 2 * ‖a (n + 1)‖ ^ 2) * (wtI ν s * exp (θ * (wphi n a' s - Ew ρ n a').re)) := by
      intro s
      set Z := a (n + 1) * ZMod.stdAddChar (psum s n) with hZ
      set X : ZMod m → ℝ := fun b => (Z * (ZMod.stdAddChar b - ρ)).re with hXdef
      set Y := (wphi n a' s - Ew ρ n a').re with hY
      have e1 : ∀ b, (wphi (n + 1) a (Fin.snoc s b : Fin (n + 1) → ZMod m) - Ew ρ (n + 1) a).re =
          Y + X b := by
        intro b
        rw [wphi_snoc ρ a s b, ← Ew_aUpd ρ n a, hY, hXdef, ← Complex.add_re]
        congr 1
        rw [hZ]
        ring
      have hX : ∀ b, |X b| ≤ 2 * ‖a (n + 1)‖ := by
        intro b
        have hρ1 : ‖ρ‖ ≤ 1 := norm_rhoOf_le hν h1
        calc |X b| ≤ ‖Z * (ZMod.stdAddChar b - ρ)‖ := Complex.abs_re_le_norm _
          _ = ‖a (n + 1)‖ * ‖(ZMod.stdAddChar b : ℂ) - ρ‖ := by
              rw [norm_mul, hZ, norm_mul, norm_psi, mul_one]
          _ ≤ ‖a (n + 1)‖ * 2 := by
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              calc ‖(ZMod.stdAddChar b : ℂ) - ρ‖ ≤ ‖(ZMod.stdAddChar b : ℂ)‖ + ‖ρ‖ :=
                    norm_sub_le _ _
                _ ≤ 2 := by rw [norm_psi]; linarith
          _ = 2 * ‖a (n + 1)‖ := by ring
      have h0 : ∑ b, ν b * X b = 0 := by
        have e2 : ∀ b, ν b * X b = ((ν b : ℂ) * (Z * (ZMod.stdAddChar b - ρ))).re := by
          intro b
          rw [Complex.re_ofReal_mul]
        rw [sum_congr rfl fun b _ => e2 b, ← Complex.re_sum]
        have e3 : ∑ b, (ν b : ℂ) * (Z * (ZMod.stdAddChar b - ρ)) =
            Z * (∑ b, (ν b : ℂ) * ZMod.stdAddChar b - (∑ b, (ν b : ℂ)) * ρ) := by
          rw [sum_mul, ← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun b _ => by ring
        have e4 : ∑ b, (ν b : ℂ) = 1 := by rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]
        have e5 : ∑ b, (ν b : ℂ) * ZMod.stdAddChar b = ρ := by rw [hρ]; rfl
        rw [e3, e4, one_mul, e5, sub_self, mul_zero, Complex.zero_re]
      have hh := hoeffFin ν hν h1 X (2 * ‖a (n + 1)‖) hX h0 θ
      calc ∑ b, wtI ν (Fin.snoc s b : Fin (n + 1) → ZMod m) *
            exp (θ * (wphi (n + 1) a (Fin.snoc s b : Fin (n + 1) → ZMod m) - Ew ρ (n + 1) a).re)
          = wtI ν s * exp (θ * Y) * ∑ b, ν b * exp (θ * X b) := by
            rw [mul_sum]
            refine sum_congr rfl fun b _ => ?_
            rw [wtI_snoc, e1, mul_add, exp_add]
            ring
        _ ≤ wtI ν s * exp (θ * Y) * exp (θ ^ 2 * (2 * ‖a (n + 1)‖) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hh (mul_nonneg (wtI_nonneg hν s) (exp_pos _).le)
        _ = exp (2 * θ ^ 2 * ‖a (n + 1)‖ ^ 2) * (wtI ν s * exp (θ * Y)) := by
            rw [show θ ^ 2 * (2 * ‖a (n + 1)‖) ^ 2 / 2 = 2 * θ ^ 2 * ‖a (n + 1)‖ ^ 2 by ring]
            ring
    calc ∑ s : Fin n → ZMod m, ∑ b, wtI ν (Fin.snoc s b : Fin (n + 1) → ZMod m) *
          exp (θ * (wphi (n + 1) a (Fin.snoc s b : Fin (n + 1) → ZMod m) - Ew ρ (n + 1) a).re)
        ≤ ∑ s : Fin n → ZMod m, exp (2 * θ ^ 2 * ‖a (n + 1)‖ ^ 2) *
            (wtI ν s * exp (θ * (wphi n a' s - Ew ρ n a').re)) := sum_le_sum fun s _ => hpt s
      _ = exp (2 * θ ^ 2 * ‖a (n + 1)‖ ^ 2) *
            ∑ s : Fin n → ZMod m, wtI ν s * exp (θ * (wphi n a' s - Ew ρ n a').re) := by
          rw [mul_sum]
      _ ≤ exp (2 * θ ^ 2 * ‖a (n + 1)‖ ^ 2) * exp (2 * θ ^ 2 * Vw ρ n a') :=
          mul_le_mul_of_nonneg_left (ih a') (exp_pos _).le
      _ = exp (2 * θ ^ 2 * Vw ρ (n + 1) a) := by
          rw [← exp_add, Vw_succ, ← ha']
          ring_nf

/-- One-sided tail: `Pr[Re(φ − E) ≥ λ] ≤ exp(−λ²/(8V̄))` for `V ≤ V̄`. -/
theorem tail_re {ν : ZMod m → ℝ} (hν : ∀ b, 0 ≤ ν b) (h1 : ∑ b, ν b = 1) (n : ℕ) (a : ℕ → ℂ)
    (lam Vb : ℝ) (hV : Vw (rhoOf ν) n a ≤ Vb) (hVb : 0 < Vb) (hlam : 0 ≤ lam) :
    ∑ s : Fin n → ZMod m with lam ≤ (wphi n a s - Ew (rhoOf ν) n a).re, wtI ν s ≤
      exp (-(lam ^ 2 / (8 * Vb))) := by
  set θ := lam / (4 * Vb) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hlam (by linarith)
  set X : (Fin n → ZMod m) → ℝ := fun s => (wphi n a s - Ew (rhoOf ν) n a).re
  have hm := mgf_walk hν h1 θ n a
  rw [sum_filter]
  calc ∑ s : Fin n → ZMod m, (if lam ≤ X s then wtI ν s else 0)
      ≤ ∑ s : Fin n → ZMod m, exp (-(θ * lam)) * (wtI ν s * exp (θ * X s)) := by
        refine sum_le_sum fun s _ => ?_
        have hw := wtI_nonneg hν s
        split_ifs with h
        · have : 1 ≤ exp (-(θ * lam)) * exp (θ * X s) := by
            rw [← exp_add]
            exact one_le_exp (by nlinarith)
          nlinarith
        · positivity
    _ = exp (-(θ * lam)) * ∑ s : Fin n → ZMod m, wtI ν s * exp (θ * X s) := by rw [mul_sum]
    _ ≤ exp (-(θ * lam)) * exp (2 * θ ^ 2 * Vw (rhoOf ν) n a) :=
        mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ ≤ exp (-(θ * lam)) * exp (2 * θ ^ 2 * Vb) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact exp_le_exp.mpr (by nlinarith [sq_nonneg θ])
    _ = exp (-(lam ^ 2 / (8 * Vb))) := by
        rw [← exp_add]
        congr 1
        rw [hθ]
        field_simp
        ring

theorem wphi_smul (n : ℕ) (u : ℂ) (a : ℕ → ℂ) (s : Fin n → ZMod m) :
    wphi n (fun c => u * a c) s = u * wphi n a s := by
  unfold wphi
  rw [mul_sum]
  exact sum_congr rfl fun c _ => by ring

theorem Ew_smul (ρ : ℂ) (n : ℕ) (u : ℂ) (a : ℕ → ℂ) :
    Ew ρ n (fun c => u * a c) = u * Ew ρ n a := by
  unfold Ew
  rw [mul_sum]
  exact sum_congr rfl fun c _ => by ring

theorem Vw_smul (ρ : ℂ) (n : ℕ) (u : ℂ) (hu : ‖u‖ = 1) (a : ℕ → ℂ) :
    Vw ρ n (fun c => u * a c) = Vw ρ n a := by
  unfold Vw
  refine sum_congr rfl fun t _ => ?_
  have : wco ρ n (fun c => u * a c) t = u * wco ρ n a t := by
    unfold wco
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by ring
  rw [this, norm_mul, hu, one_mul]

theorem sum_filter_le_four {ι : Type} (S : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (P Q₁ Q₂ Q₃ Q₄ : ι → Prop) [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
    [DecidablePred Q₃] [DecidablePred Q₄] (h : ∀ i, P i → Q₁ i ∨ Q₂ i ∨ Q₃ i ∨ Q₄ i) :
    ∑ i ∈ S with P i, w i ≤ ∑ i ∈ S with Q₁ i, w i + ∑ i ∈ S with Q₂ i, w i +
      ∑ i ∈ S with Q₃ i, w i + ∑ i ∈ S with Q₄ i, w i := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h0 := hw i
  by_cases hp : P i
  · rw [if_pos hp]
    rcases h i hp with hq | hq | hq | hq <;> simp only [hq, if_true] <;> split_ifs <;> linarith
  · rw [if_neg hp]
    split_ifs <;> linarith

/-- Two-sided tail: `Pr[|φ − E| ≥ λ] ≤ 4 exp(−λ²/(16V̄))` for `V ≤ V̄`. -/
theorem tail_abs {ν : ZMod m → ℝ} (hν : ∀ b, 0 ≤ ν b) (h1 : ∑ b, ν b = 1) (n : ℕ) (a : ℕ → ℂ)
    (lam Vb : ℝ) (hV : Vw (rhoOf ν) n a ≤ Vb) (hVb : 0 < Vb) (hlam : 0 ≤ lam) :
    ∑ s : Fin n → ZMod m with lam ≤ ‖wphi n a s - Ew (rhoOf ν) n a‖, wtI ν s ≤
      4 * exp (-(lam ^ 2 / (16 * Vb))) := by
  set l := lam / Real.sqrt 2 with hl
  have hl0 : 0 ≤ l := div_nonneg hlam (Real.sqrt_nonneg _)
  have hl2 : l ^ 2 = lam ^ 2 / 2 := by
    rw [hl, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hT : ∀ u : ℂ, ‖u‖ = 1 →
      ∑ s : Fin n → ZMod m with l ≤ (u * (wphi n a s - Ew (rhoOf ν) n a)).re, wtI ν s ≤
        exp (-(lam ^ 2 / (16 * Vb))) := by
    intro u hu
    have h := tail_re hν h1 n (fun c => u * a c) l Vb (by rw [Vw_smul _ _ u hu]; exact hV) hVb hl0
    have e : ∀ s : Fin n → ZMod m, (wphi n (fun c => u * a c) s - Ew (rhoOf ν) n (fun c => u * a c)) =
        u * (wphi n a s - Ew (rhoOf ν) n a) := fun s => by rw [wphi_smul, Ew_smul]; ring
    simp only [e] at h
    refine h.trans (le_of_eq ?_)
    rw [hl2]
    congr 1
    field_simp
    ring
  have hcov : ∀ s : Fin n → ZMod m, lam ≤ ‖wphi n a s - Ew (rhoOf ν) n a‖ →
      l ≤ ((1 : ℂ) * (wphi n a s - Ew (rhoOf ν) n a)).re ∨ l ≤ ((-1 : ℂ) * (wphi n a s - Ew (rhoOf ν) n a)).re ∨
        l ≤ ((-Complex.I) * (wphi n a s - Ew (rhoOf ν) n a)).re ∨
          l ≤ (Complex.I * (wphi n a s - Ew (rhoOf ν) n a)).re := by
    intro s hs
    set z := wphi n a s - Ew (rhoOf ν) n a
    simp only [one_mul, neg_mul, one_mul, Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, Complex.neg_im]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1', h2', h3', h4'⟩ := hcon
    have hz : lam ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
      have := Complex.sq_norm z
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg z]
    have hre : z.re ^ 2 < l ^ 2 := by nlinarith
    have him : z.im ^ 2 < l ^ 2 := by nlinarith
    rw [hl2] at hre him
    linarith
  have hnorm : ∀ u : ℂ, u = 1 ∨ u = -1 ∨ u = -Complex.I ∨ u = Complex.I → ‖u‖ = 1 := by
    rintro u (rfl | rfl | rfl | rfl) <;> simp
  calc ∑ s : Fin n → ZMod m with lam ≤ ‖wphi n a s - Ew (rhoOf ν) n a‖, wtI ν s
      ≤ _ := sum_filter_le_four univ (wtI ν) (wtI_nonneg hν) _ _ _ _ _ hcov
    _ ≤ exp (-(lam ^ 2 / (16 * Vb))) + exp (-(lam ^ 2 / (16 * Vb))) +
          exp (-(lam ^ 2 / (16 * Vb))) + exp (-(lam ^ 2 / (16 * Vb))) := by
        gcongr
        · exact hT 1 (hnorm 1 (Or.inl rfl))
        · exact hT (-1) (hnorm _ (Or.inr (Or.inl rfl)))
        · exact hT (-Complex.I) (hnorm _ (Or.inr (Or.inr (Or.inl rfl))))
        · exact hT Complex.I (hnorm _ (Or.inr (Or.inr (Or.inr rfl))))
    _ = 4 * exp (-(lam ^ 2 / (16 * Vb))) := by ring

/-! ## The variance proxy and the mean -/

theorem Vw_le (ρ : ℂ) (hρ : ‖ρ‖ < 1) (n : ℕ) (a : ℕ → ℂ) :
    Vw ρ n a ≤ (∑ c ∈ range (n + 1), ‖a c‖ ^ 2) / (1 - ‖ρ‖) ^ 2 := by
  set r := ‖ρ‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have h1r : 0 < 1 - r := by linarith
  have step1 : ∀ t ∈ Icc 1 n, ‖wco ρ n a t‖ ^ 2 ≤
      (∑ c ∈ Icc t n, ‖a c‖ ^ 2 * r ^ (c - t)) * (1 / (1 - r)) := by
    intro t _
    have hn : ‖wco ρ n a t‖ ≤ ∑ c ∈ Icc t n, ‖a c‖ * r ^ (c - t) := by
      unfold wco
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine sum_congr rfl fun c _ => ?_
      rw [norm_mul, norm_pow]
    have hcs : (∑ c ∈ Icc t n, ‖a c‖ * r ^ (c - t)) ^ 2 ≤
        (∑ c ∈ Icc t n, ‖a c‖ ^ 2 * r ^ (c - t)) * (∑ c ∈ Icc t n, r ^ (c - t)) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Icc t n)
        (fun c => ‖a c‖ * Real.sqrt (r ^ (c - t))) (fun c => Real.sqrt (r ^ (c - t)))
      have e1 : ∀ c, ‖a c‖ * Real.sqrt (r ^ (c - t)) * Real.sqrt (r ^ (c - t)) =
          ‖a c‖ * r ^ (c - t) := fun c => by
        rw [mul_assoc, Real.mul_self_sqrt (pow_nonneg hr0 _)]
      have e2 : ∀ c, (‖a c‖ * Real.sqrt (r ^ (c - t))) ^ 2 = ‖a c‖ ^ 2 * r ^ (c - t) :=
        fun c => by rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 _)]
      have e3 : ∀ c, Real.sqrt (r ^ (c - t)) ^ 2 = r ^ (c - t) :=
        fun c => Real.sq_sqrt (pow_nonneg hr0 _)
      simp only [e1, e2, e3] at this
      exact this
    have hgeo : ∑ c ∈ Icc t n, r ^ (c - t) ≤ 1 / (1 - r) :=
      RandS5.geom_injOn_le r hr0 hρ (Icc t n) (fun c => c - t) (fun c hc c' hc' h => by
        simp only [coe_Icc, Set.mem_Icc] at hc hc'
        simp only at h
        omega)
    calc ‖wco ρ n a t‖ ^ 2 ≤ (∑ c ∈ Icc t n, ‖a c‖ * r ^ (c - t)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ _ := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeo (sum_nonneg fun c _ => by positivity)
  have step2 : ∑ t ∈ Icc 1 n, ∑ c ∈ Icc t n, ‖a c‖ ^ 2 * r ^ (c - t) ≤
      (∑ c ∈ range (n + 1), ‖a c‖ ^ 2) * (1 / (1 - r)) := by
    rw [Finset.sum_comm' (t' := Icc 1 n) (s' := fun c => Icc 1 c)
      (by intro t c; simp only [mem_Icc]; omega)]
    calc ∑ c ∈ Icc 1 n, ∑ t ∈ Icc 1 c, ‖a c‖ ^ 2 * r ^ (c - t)
        = ∑ c ∈ Icc 1 n, ‖a c‖ ^ 2 * ∑ t ∈ Icc 1 c, r ^ (c - t) :=
          sum_congr rfl fun c _ => by rw [mul_sum]
      _ ≤ ∑ c ∈ Icc 1 n, ‖a c‖ ^ 2 * (1 / (1 - r)) := by
          refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact RandS5.geom_injOn_le r hr0 hρ (Icc 1 c) (fun t => c - t) (fun t ht t' ht' h => by
            simp only [coe_Icc, Set.mem_Icc] at ht ht'
            simp only at h
            omega)
      _ = (∑ c ∈ Icc 1 n, ‖a c‖ ^ 2) * (1 / (1 - r)) := by rw [sum_mul]
      _ ≤ (∑ c ∈ range (n + 1), ‖a c‖ ^ 2) * (1 / (1 - r)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply sum_le_sum_of_subset_of_nonneg
          · intro c hc
            simp only [mem_Icc] at hc
            simp only [mem_range]
            omega
          · intro c _ _
            positivity
  calc Vw ρ n a = ∑ t ∈ Icc 1 n, ‖wco ρ n a t‖ ^ 2 := rfl
    _ ≤ ∑ t ∈ Icc 1 n, (∑ c ∈ Icc t n, ‖a c‖ ^ 2 * r ^ (c - t)) * (1 / (1 - r)) :=
        sum_le_sum step1
    _ = (∑ t ∈ Icc 1 n, ∑ c ∈ Icc t n, ‖a c‖ ^ 2 * r ^ (c - t)) * (1 / (1 - r)) := by
        rw [sum_mul]
    _ ≤ (∑ c ∈ range (n + 1), ‖a c‖ ^ 2) * (1 / (1 - r)) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_right step2 (by positivity)
    _ = _ := by field_simp

theorem Ew_le (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1) (n K : ℕ) (μ : ℕ → ℝ) (hμ : ∀ c, 0 ≤ μ c)
    (h1 : ∑ c ∈ range (n + 1), μ c = 1) :
    ‖Ew ρ n (fun c => (μ c : ℂ))‖ ≤
      Real.sqrt (K * ∑ c ∈ range (n + 1), μ c ^ 2) + ‖ρ‖ ^ K := by
  set r := ‖ρ‖
  have hr0 : 0 ≤ r := norm_nonneg _
  unfold Ew
  have hS : ∑ c ∈ range (n + 1) with c < K, μ c ≤
      Real.sqrt (K * ∑ c ∈ range (n + 1), μ c ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have hcs := sq_sum_le_card_mul_sum_sq (s := (range (n + 1)).filter fun c => c < K) (f := μ)
    have hcard : (((range (n + 1)).filter fun c => c < K).card : ℝ) ≤ K := by
      have : ((range (n + 1)).filter fun c => c < K) ⊆ range K := fun c hc => by
        simp only [mem_filter] at hc
        exact mem_range.mpr hc.2
      exact_mod_cast (card_le_card this).trans (card_range K).le
    have hsub : ∑ c ∈ range (n + 1) with c < K, μ c ^ 2 ≤ ∑ c ∈ range (n + 1), μ c ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => sq_nonneg _
    calc (∑ c ∈ range (n + 1) with c < K, μ c) ^ 2
        ≤ (((range (n + 1)).filter fun c => c < K).card : ℝ) *
            ∑ c ∈ range (n + 1) with c < K, μ c ^ 2 := hcs
      _ ≤ K * ∑ c ∈ range (n + 1), μ c ^ 2 :=
          mul_le_mul hcard hsub (sum_nonneg fun c _ => sq_nonneg _) (Nat.cast_nonneg _)
  calc ‖∑ c ∈ range (n + 1), (μ c : ℂ) * ρ ^ c‖ ≤ ∑ c ∈ range (n + 1), μ c * r ^ c := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun c _ => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hμ c)]
    _ = ∑ c ∈ range (n + 1) with c < K, μ c * r ^ c +
          ∑ c ∈ range (n + 1) with ¬ c < K, μ c * r ^ c :=
        (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ ∑ c ∈ range (n + 1) with c < K, μ c + ∑ c ∈ range (n + 1) with ¬ c < K, μ c * r ^ K := by
        refine add_le_add (sum_le_sum fun c _ => ?_) (sum_le_sum fun c hc => ?_)
        · exact mul_le_of_le_one_right (hμ c) (pow_le_one₀ hr0 hρ)
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hr0 hρ (not_lt.mp (mem_filter.mp hc).2)) (hμ c)
    _ ≤ Real.sqrt (K * ∑ c ∈ range (n + 1), μ c ^ 2) + r ^ K := by
        gcongr
        rw [← sum_mul]
        have : ∑ c ∈ range (n + 1) with ¬ c < K, μ c ≤ 1 := by
          rw [← h1]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hμ c
        exact mul_le_of_le_one_left (pow_nonneg hr0 K) this

end RDmWalk

end EpRigidity
