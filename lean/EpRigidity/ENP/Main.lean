import EpRigidity.ENP.Bounds
import EpRigidity.ENP.StepBound

/-!
# Paper I §6.7, Theorem 6.14: the assembly

* `stepBound_mono`: the step bound is monotone in `S, N, P, X`.
* `steps_le`: for a large `n`, every description admissible for `(S, S!, (ν+1)!)` is guessed and
  checked within `stepBound c₃ S ν 2^{ℓ₂} (2^{ν/2} ν^{c₂}) n` steps.
* `enp_thm_holds`: **Theorem 6.14** relative to the named premises.
-/

open Filter

namespace EpRigidity.ENP

theorem stepBound_mono (c : ℕ) {S S' N N' P P' X X' : ℝ} (n : ℕ)
    (hS : 0 ≤ S) (hSS : S ≤ S') (hN : 0 ≤ N) (hNN : N ≤ N') (hP : 0 ≤ P) (hPP : P ≤ P')
    (hX : 0 ≤ X) (hXX : X ≤ X') :
    stepBound c S N P X n ≤ stepBound c S' N' P' X' n := by
  have hS' : 0 ≤ S' := le_trans hS hSS
  have hN' : 0 ≤ N' := le_trans hN hNN
  have hP' : 0 ≤ P' := le_trans hP hPP
  have hX' : 0 ≤ X' := le_trans hX hXX
  unfold stepBound
  gcongr

theorem len_real_le (len s S ν : ℕ)
    (h : len ≤ (S * S + 2) + s * ((S * S + 2) + ((ν + 1) * (ν + 1) + 2) + ν * ((ν + 1) * (ν + 1) + 2)))
    (hs : s ≤ S) :
    (len : ℝ) ≤ ((S : ℝ) ^ 2 + 2) + S * (((S : ℝ) ^ 2 + 2) + (((ν : ℝ) + 1) ^ 2 + 2) +
      (ν : ℝ) * (((ν : ℝ) + 1) ^ 2 + 2)) := by
  have h1 : (len : ℝ) ≤ (((S * S + 2) + s * ((S * S + 2) + ((ν + 1) * (ν + 1) + 2) +
      ν * ((ν + 1) * (ν + 1) + 2)) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h1
  have hsS : (s : ℝ) ≤ S := by exact_mod_cast hs
  have hQ : (0 : ℝ) ≤ ((S : ℝ) * S + 2) + (((ν : ℝ) + 1) * ((ν : ℝ) + 1) + 2) +
      (ν : ℝ) * (((ν : ℝ) + 1) * ((ν : ℝ) + 1) + 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hsS hQ]

theorem jmax_real_le (j ν c S : ℕ) (h : j ≤ S * S + 2) :
    ((4 * j + ν + c : ℕ) : ℝ) ≤ 4 * ((S : ℝ) ^ 2 + 2) + ν + c := by
  have h1 : (j : ℝ) ≤ ((S * S + 2 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h1 ⊢
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The pointwise step bound. -/
theorem steps_le (E : ENPData) {c₂ c₃ : ℕ} (hsp : enp_sumprod_bound E c₂)
    (hchk : enp_check_bound E c₃) (ε : ℚ) (n : ℕ)
    (hν3 : 3 ≤ (E.φ n).ν) (hℓ2 : 2 ≤ (E.φ n).ℓ₁)
    (hbig : ((E.φ n).ν + 1) * ((E.φ n).ν + 1).factorial ≤ (E.φ n).ℓ₁ ^ (E.φ n).ℓ₁)
    (D : Desc (E.φ n).ν) (hD : D.Adm (E.gS ε n) (E.gBj ε n) (E.gBw n)) :
    E.admSteps n D + E.chkSteps n D ≤
      stepBound c₃ (E.gS ε n) (E.φ n).ν ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ)
        ((2 : ℝ) ^ (((E.φ n).ν : ℝ) / 2) * ((E.φ n).ν : ℝ) ^ c₂) n := by
  obtain ⟨-, hchk1, hadm1⟩ := hchk ε n D hD
  set S := E.gS ε n with hSdef
  obtain ⟨hs, _hj0, hj0b, hjb, hgb⟩ := hD
  have hℓν : (E.φ n).ℓ₁ ≤ (E.φ n).ν := Nat.le_add_right _ _
  have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ (((E.φ n).ν : ℝ) / 2) * ((E.φ n).ν : ℝ) ^ c₂ := by positivity
  -- the Sum-Product steps
  have hBa : ∀ t, (D.g t).Bdd (((E.φ n).ν : ℤ) ^ (E.φ n).ν) := fun t =>
    (hgb t).mono (by unfold ENPData.gBw; exact_mod_cast factorial_succ_le_pow hν3)
  have hspa : ∀ gs : List (IGate (E.φ n).ν), gs.length ≤ 4 → (∀ g ∈ gs, ∃ t, g = D.g t) →
      E.spSteps _ gs ≤ (2 : ℝ) ^ (((E.φ n).ν : ℝ) / 2) * ((E.φ n).ν : ℝ) ^ c₂ := by
    intro gs hl hgs
    exact (hsp _ (by omega) gs hl fun g hg => by obtain ⟨t, rfl⟩ := hgs g hg; exact hBa t).2
  have hBw0 : (0 : ℤ) ≤ (((E.φ n).ν + 1).factorial : ℤ) := by positivity
  have hBb : ∀ i η o, (Desc.litGate (E.φ n) D i η o).Bdd (((E.φ n).ℓ₁ : ℤ) ^ (E.φ n).ℓ₁) :=
    fun i η o => (litGate_bdd (E.φ n) D hBw0 hgb i η o).mono (by exact_mod_cast hbig)
  have hspb : ∀ η o₁ o₂ o₃, E.spSteps _ [Desc.litGate (E.φ n) D 0 η o₁,
      Desc.litGate (E.φ n) D 1 η o₂, Desc.litGate (E.φ n) D 2 η o₃] ≤
      (2 : ℝ) ^ (((E.φ n).ν : ℝ) / 2) * ((E.φ n).ν : ℝ) ^ c₂ := by
    intro η o₁ o₂ o₃
    have h := (hsp _ hℓ2 [Desc.litGate (E.φ n) D 0 η o₁, Desc.litGate (E.φ n) D 1 η o₂,
        Desc.litGate (E.φ n) D 2 η o₃] (by simp) fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact hBb _ _ _).2
    refine le_trans h ?_
    have hle : ((E.φ n).ℓ₁ : ℝ) ≤ (E.φ n).ν := by exact_mod_cast hℓν
    have h1 : (2 : ℝ) ^ (((E.φ n).ℓ₁ : ℝ) / 2) ≤ (2 : ℝ) ^ (((E.φ n).ν : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h2 : ((E.φ n).ℓ₁ : ℝ) ^ c₂ ≤ ((E.φ n).ν : ℝ) ^ c₂ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle c₂
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  set X : ℝ := (2 : ℝ) ^ (((E.φ n).ν : ℝ) / 2) * ((E.φ n).ν : ℝ) ^ c₂ with hXdef
  have mem2 : ∀ t₁ t₂, ∀ g ∈ [D.g t₁, D.g t₂], ∃ t, g = D.g t := by
    intro t₁ t₂ g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact ⟨_, rfl⟩
  have mem3 : ∀ t₁ t₂ t₃, ∀ g ∈ [D.g t₁, D.g t₂, D.g t₃], ∃ t, g = D.g t := by
    intro t₁ t₂ t₃ g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have mem4 : ∀ t₁ t₂ t₃ t₄, ∀ g ∈ [D.g t₁, D.g t₂, D.g t₃, D.g t₄], ∃ t, g = D.g t := by
    intro t₁ t₂ t₃ t₄ g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hA2 : (∑ t₁, ∑ t₂, E.spSteps _ [D.g t₁, D.g t₂]) ≤ (D.s : ℝ) ^ 2 * X := by
    have h1 : ∀ t₁, (∑ t₂, E.spSteps _ [D.g t₁, D.g t₂]) ≤ (D.s : ℝ) * X := fun t₁ => by
      simpa using sum_le_card_mul _ _ fun t₂ => hspa _ (by simp) (mem2 t₁ t₂)
    calc _ ≤ (D.s : ℝ) * ((D.s : ℝ) * X) := by simpa using sum_le_card_mul _ _ h1
      _ = (D.s : ℝ) ^ 2 * X := by ring
  have hA3 : (∑ t₁, ∑ t₂, ∑ t₃, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃]) ≤ (D.s : ℝ) ^ 3 * X := by
    have h1 : ∀ t₁ t₂, (∑ t₃, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃]) ≤ (D.s : ℝ) * X :=
      fun t₁ t₂ => by simpa using sum_le_card_mul _ _ fun t₃ => hspa _ (by simp) (mem3 t₁ t₂ t₃)
    have h2 : ∀ t₁, (∑ t₂, ∑ t₃, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃]) ≤
        (D.s : ℝ) * ((D.s : ℝ) * X) := fun t₁ => by simpa using sum_le_card_mul _ _ (h1 t₁)
    calc _ ≤ (D.s : ℝ) * ((D.s : ℝ) * ((D.s : ℝ) * X)) := by simpa using sum_le_card_mul _ _ h2
      _ = (D.s : ℝ) ^ 3 * X := by ring
  have hA4 : (∑ t₁, ∑ t₂, ∑ t₃, ∑ t₄, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃, D.g t₄]) ≤
      (D.s : ℝ) ^ 4 * X := by
    have h1 : ∀ t₁ t₂ t₃, (∑ t₄, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃, D.g t₄]) ≤
        (D.s : ℝ) * X := fun t₁ t₂ t₃ => by
      simpa using sum_le_card_mul _ _ fun t₄ => hspa _ (by simp) (mem4 t₁ t₂ t₃ t₄)
    have h2 : ∀ t₁ t₂, (∑ t₃, ∑ t₄, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃, D.g t₄]) ≤
        (D.s : ℝ) * ((D.s : ℝ) * X) := fun t₁ t₂ => by
      simpa using sum_le_card_mul _ _ (h1 t₁ t₂)
    have h3 : ∀ t₁, (∑ t₂, ∑ t₃, ∑ t₄, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃, D.g t₄]) ≤
        (D.s : ℝ) * ((D.s : ℝ) * ((D.s : ℝ) * X)) := fun t₁ => by
      simpa using sum_le_card_mul _ _ (h2 t₁)
    calc _ ≤ (D.s : ℝ) * ((D.s : ℝ) * ((D.s : ℝ) * ((D.s : ℝ) * X))) := by
          simpa using sum_le_card_mul _ _ h3
      _ = (D.s : ℝ) ^ 4 * X := by ring
  have hB3 : (∑ η, ∑ o₁, ∑ o₂, ∑ o₃, E.spSteps _ [Desc.litGate (E.φ n) D 0 η o₁,
      Desc.litGate (E.φ n) D 1 η o₂, Desc.litGate (E.φ n) D 2 η o₃]) ≤
      ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) * ((D.s : ℝ) + 1) ^ 3 * X := by
    have h1 : ∀ η o₁ o₂, (∑ o₃, E.spSteps _ [Desc.litGate (E.φ n) D 0 η o₁,
        Desc.litGate (E.φ n) D 1 η o₂, Desc.litGate (E.φ n) D 2 η o₃]) ≤ ((D.s : ℝ) + 1) * X :=
      fun η o₁ o₂ => by simpa using sum_le_card_mul _ _ fun o₃ => hspb η o₁ o₂ o₃
    have h2 : ∀ η o₁, (∑ o₂, ∑ o₃, E.spSteps _ [Desc.litGate (E.φ n) D 0 η o₁,
        Desc.litGate (E.φ n) D 1 η o₂, Desc.litGate (E.φ n) D 2 η o₃]) ≤
        ((D.s : ℝ) + 1) * (((D.s : ℝ) + 1) * X) :=
      fun η o₁ => by simpa using sum_le_card_mul _ _ (h1 η o₁)
    have h3 : ∀ η, (∑ o₁, ∑ o₂, ∑ o₃, E.spSteps _ [Desc.litGate (E.φ n) D 0 η o₁,
        Desc.litGate (E.φ n) D 1 η o₂, Desc.litGate (E.φ n) D 2 η o₃]) ≤
        ((D.s : ℝ) + 1) * (((D.s : ℝ) + 1) * (((D.s : ℝ) + 1) * X)) :=
      fun η => by simpa using sum_le_card_mul _ _ (h2 η)
    calc _ ≤ ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) *
          (((D.s : ℝ) + 1) * (((D.s : ℝ) + 1) * (((D.s : ℝ) + 1) * X))) := by
          simpa using sum_le_card_mul _ _ h3
      _ = ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) * ((D.s : ℝ) + 1) ^ 3 * X := by ring
  -- the counts and bit lengths
  have hsS : (D.s : ℝ) ≤ S := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ D.s := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hjmax : D.jmax ≤ S * S + 2 :=
    Desc.jmax_le D (ilen_le_of_abs_le_factorial hj0b) fun t => ilen_le_of_abs_le_factorial (hjb t)
  have hlen : D.len ≤ (S * S + 2) + D.s * ((S * S + 2) +
      (((E.φ n).ν + 1) * ((E.φ n).ν + 1) + 2) + (E.φ n).ν * (((E.φ n).ν + 1) * ((E.φ n).ν + 1) + 2)) :=
    Desc.len_le D (ilen_le_of_abs_le_factorial hj0b) (fun t => ilen_le_of_abs_le_factorial (hjb t))
      fun t => ⟨ilen_le_of_abs_le_factorial (hgb t).2,
        fun i => ilen_le_of_abs_le_factorial ((hgb t).1 i)⟩
  set N : ℝ := ((E.φ n).ν : ℝ) with hNdef
  set Lb : ℝ := ((S : ℝ) ^ 2 + 2) + S * (((S : ℝ) ^ 2 + 2) + ((N + 1) ^ 2 + 2) +
    N * ((N + 1) ^ 2 + 2)) with hLbdef
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hlenR : (D.len : ℝ) ≤ Lb := len_real_le _ _ _ _ hlen hs
  -- (i) the Sum-Products of test (a)
  have e1 : (∑ t₁, ∑ t₂, E.spSteps _ [D.g t₁, D.g t₂]) +
      (∑ t₁, ∑ t₂, ∑ t₃, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃]) +
      (∑ t₁, ∑ t₂, ∑ t₃, ∑ t₄, E.spSteps _ [D.g t₁, D.g t₂, D.g t₃, D.g t₄]) ≤
      ((S : ℝ) ^ 2 + (S : ℝ) ^ 3 + (S : ℝ) ^ 4) * X := by
    have p2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hsS 2) hX0
    have p3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hsS 3) hX0
    have p4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hsS 4) hX0
    nlinarith
  -- (ii) the Sum-Products of test (b)
  have e2 : (∑ η, ∑ o₁, ∑ o₂, ∑ o₃, E.spSteps _ [Desc.litGate (E.φ n) D 0 η o₁,
      Desc.litGate (E.φ n) D 1 η o₂, Desc.litGate (E.φ n) D 2 η o₃]) ≤
      ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) * ((S : ℝ) + 1) ^ 3 * X := by
    refine le_trans hB3 ?_
    have h1 : ((D.s : ℝ) + 1) ^ 3 ≤ ((S : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 := mul_le_mul_of_nonneg_left h1 hP0
    exact mul_le_mul_of_nonneg_right h2 hX0
  -- (iii) the arithmetic
  have e3 : (c₃ : ℝ) * ((D.termsA + Desc.termsB (E.φ n) D : ℕ) : ℝ) *
      (((4 * D.jmax + (E.φ n).ν + c₃ : ℕ) : ℝ) ^ 2 + ((n : ℝ) + 2) ^ c₃) ≤
      (c₃ : ℝ) * (((S : ℝ) ^ 2 + (S : ℝ) ^ 3 + (S : ℝ) ^ 4) +
        ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) * ((S : ℝ) + 1) ^ 3) *
        ((4 * ((S : ℝ) ^ 2 + 2) + N + c₃) ^ 2 + ((n : ℝ) + 2) ^ c₃) := by
    have hT : ((D.termsA + Desc.termsB (E.φ n) D : ℕ) : ℝ) ≤
        ((S : ℝ) ^ 2 + (S : ℝ) ^ 3 + (S : ℝ) ^ 4) + ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) * ((S : ℝ) + 1) ^ 3 := by
      simp only [Desc.termsA, Desc.termsB]
      push_cast
      have p2 := pow_le_pow_left₀ hs0 hsS 2
      have p3 := pow_le_pow_left₀ hs0 hsS 3
      have p4 := pow_le_pow_left₀ hs0 hsS 4
      have p5 : ((D.s : ℝ) + 1) ^ 3 ≤ ((S : ℝ) + 1) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have p6 := mul_le_mul_of_nonneg_left p5 (show (0 : ℝ) ≤ 2 ^ (E.φ n).ℓ₂ by positivity)
      linarith
    have hB : ((4 * D.jmax + (E.φ n).ν + c₃ : ℕ) : ℝ) ≤ 4 * ((S : ℝ) ^ 2 + 2) + N + c₃ :=
      jmax_real_le _ _ _ _ hjmax
    have hB2 : ((4 * D.jmax + (E.φ n).ν + c₃ : ℕ) : ℝ) ^ 2 + ((n : ℝ) + 2) ^ c₃ ≤
        (4 * ((S : ℝ) ^ 2 + 2) + N + c₃) ^ 2 + ((n : ℝ) + 2) ^ c₃ :=
      add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2) le_rfl
    have hc0 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hT hc0
    calc (c₃ : ℝ) * ((D.termsA + Desc.termsB (E.φ n) D : ℕ) : ℝ) *
          (((4 * D.jmax + (E.φ n).ν + c₃ : ℕ) : ℝ) ^ 2 + ((n : ℝ) + 2) ^ c₃)
        ≤ (c₃ : ℝ) * (((S : ℝ) ^ 2 + (S : ℝ) ^ 3 + (S : ℝ) ^ 4) +
          ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) * ((S : ℝ) + 1) ^ 3) *
          (((4 * D.jmax + (E.φ n).ν + c₃ : ℕ) : ℝ) ^ 2 + ((n : ℝ) + 2) ^ c₃) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hB2 (by positivity)
  -- (v) the description length
  have e5 : ((n : ℝ) + D.len + 2) ^ 2 ≤ ((n : ℝ) + Lb + 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hc0 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have hcp : (0 : ℝ) ≤ (c₃ : ℝ) * ((n : ℝ) + 2) ^ c₃ := by positivity
  have e5' := mul_le_mul_of_nonneg_left e5 hcp
  have e12 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hc0
  have hfin : stepBound c₃ S (E.φ n).ν ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) X n =
      (c₃ : ℝ) * (((S : ℝ) ^ 2 + (S : ℝ) ^ 3 + (S : ℝ) ^ 4) * X +
        ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) * ((S : ℝ) + 1) ^ 3 * X) +
        (c₃ : ℝ) * (((S : ℝ) ^ 2 + (S : ℝ) ^ 3 + (S : ℝ) ^ 4) +
          ((2 ^ (E.φ n).ℓ₂ : ℕ) : ℝ) * ((S : ℝ) + 1) ^ 3) *
          ((4 * ((S : ℝ) ^ 2 + 2) + N + c₃) ^ 2 + ((n : ℝ) + 2) ^ c₃) +
        2 * c₃ * ((n : ℝ) + 2) ^ c₃ * ((n : ℝ) + Lb + 2) ^ 2 := by
    simp only [stepBound, hLbdef, hNdef]
  rw [hfin]
  linarith [e12, e3, e5', hchk1, hadm1]

/-- **Theorem 6.14** (Paper I, §6.7), relative to the named premises. -/
theorem enp_thm_holds : enp_thm := by
  intro E hbsv hinp hsp hchk hhier wit hwit L hL ε hε
  obtain ⟨cA, cB, hbsv⟩ := hbsv
  set c₁ := cA + cB with hc₁
  obtain ⟨hmono, C, hmC⟩ := hinp
  obtain ⟨c₂, hsp⟩ := hsp
  obtain ⟨c₃, hchk⟩ := hchk
  -- a rational `ε'` with `max ε 0 < ε' < 1/8`
  obtain ⟨ε', hε'1, hε'2⟩ := exists_rat_btwn (show max ε 0 < (1 / 8 : ℝ) from max_lt hε (by norm_num))
  have hε'0 : (0 : ℝ) < ε' := lt_of_le_of_lt (le_max_right _ _) hε'1
  have hεε' : ε < ε' := lt_of_le_of_lt (le_max_left _ _) hε'1
  have hε'pos : (0 : ℚ) < ε' := by exact_mod_cast hε'0
  have hε'lt : ε' < (1 / 8 : ℚ) := by
    have h : ((ε' : ℚ) : ℝ) < ((1 / 8 : ℚ) : ℝ) := by push_cast; exact hε'2
    exact_mod_cast h
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  -- for large `m`, an exact SUM∘THR circuit with at most `2^{ε' m}` gates computes `L`
  have hev2 : ∀ᶠ m : ℕ in atTop, ∃ s : ℕ, (s : ℝ) ≤ (2 : ℝ) ^ ((ε' : ℝ) * m) ∧
      ExactSumThr m s (L m) := by
    have hpos : (0 : ℝ) < (ε' : ℝ) - ε := sub_pos.mpr hεε'
    have hlarge : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ ((ε' : ℝ) - ε) * m := by
      obtain ⟨M, hM⟩ := exists_nat_ge (1 / ((ε' : ℝ) - ε))
      refine eventually_atTop.mpr ⟨M, fun m hm => ?_⟩
      have h1 : 1 / ((ε' : ℝ) - ε) ≤ m := le_trans hM (by exact_mod_cast hm)
      rw [div_le_iff₀ hpos] at h1
      linarith
    filter_upwards [hnot, hlarge] with m hm hl
    push Not at hm
    obtain ⟨s, hs, hcirc⟩ := hm
    have h2 : (2 : ℝ) ^ (ε * m) ≤ (2 : ℝ) ^ ((ε' : ℝ) * m) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_right hεε'.le (Nat.cast_nonneg m))
    by_cases hex : ExactSumThr m s (L m)
    · exact ⟨s, le_trans hs h2, hex⟩
    · refine ⟨2 * s, ?_, sumEthr_to_exactSumThr (hcirc hex)⟩
      have h3 : (2 : ℝ) * (2 : ℝ) ^ (ε * m) ≤ (2 : ℝ) ^ ((ε' : ℝ) * m) := by
        have h4 : (2 : ℝ) * (2 : ℝ) ^ (ε * m) = (2 : ℝ) ^ (1 + ε * m) := by
          rw [Real.rpow_add two_pos, Real.rpow_one]
        rw [h4]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      push_cast
      linarith
  have hev3 : ∀ᶠ n in atTop, ∃ s : ℕ, (s : ℝ) ≤ (2 : ℝ) ^ ((ε' : ℝ) * E.m n) ∧
      ExactSumThr (E.m n) s (L (E.m n)) :=
    hmono.tendsto_atTop.eventually hev2
  -- the facts about a large `n`
  have hbig : ∀ᶠ n in atTop, ((E.φ n).ν + 1) * ((E.φ n).ν + 1).factorial ≤
      (E.φ n).ℓ₁ ^ (E.φ n).ℓ₁ :=
    eventually_succ_mul_factorial_le cA cB (ℓ₁ := fun n => (E.φ n).ℓ₁) (ν := fun n => (E.φ n).ν)
      (hbsv.mono fun n h => h.1) (hbsv.mono fun n h => by
        show (E.φ n).ℓ₁ + (E.φ n).ℓ₂ ≤ (E.φ n).ℓ₁ + (cB * Nat.log 2 n + cB)
        exact Nat.add_le_add_left h.2.1 _)
  have htime := QPE.eventually_le (qpe_stepBound hε'0.le (by linarith) c₁ c₂ c₃ C)
    (show 1 / 2 + 4 * (ε' : ℝ) < 1 - (1 / 4 - 2 * (ε' : ℝ)) by linarith)
  apply hhier ε' hε'pos hε'lt
  filter_upwards [hbsv, hL, hev3, hbig, htime, eventually_ge_atTop 3]
    with n hb hLn hcn hbg htm hn3
  obtain ⟨hℓ₁, hℓ₂, hsat⟩ := hb
  have hν3 : 3 ≤ (E.φ n).ν := by
    show 3 ≤ (E.φ n).ℓ₁ + (E.φ n).ℓ₂
    omega
  have hℓ2 : 2 ≤ (E.φ n).ℓ₁ := by omega
  -- the time bound for every admissible description
  have hT : ∀ D : Desc (E.φ n).ν, D.Adm (E.gS ε' n) (E.gBj ε' n) (E.gBw n) →
      E.admSteps n D + E.chkSteps n D ≤ (2 : ℝ) ^ ((1 - (1 / 4 - 2 * (ε' : ℝ))) * n) := by
    intro D hD
    have h1 := steps_le E hsp hchk ε' n hν3 hℓ2 hbg D hD
    refine le_trans h1 (le_trans ?_ htm)
    have hlogn : Nat.log 2 n ≤ Lg n := by
      unfold Lg; exact le_trans (Nat.log_mono_right (Nat.le_add_right n 2)) (Nat.le_succ _)
    -- `S ≤ Sb`, `ν ≤ Nb`, `2^{ℓ₂} ≤ Pb`, `X ≤ Xb`
    have hSb : ((E.gS ε' n : ℕ) : ℝ) ≤ Sb ε' C n := by
      unfold ENPData.gS Sb
      push_cast
      have h1 : (⌊(2 : ℝ) ^ ((ε' : ℝ) * E.m n)⌋₊ : ℝ) ≤ (2 : ℝ) ^ ((ε' : ℝ) * E.m n) :=
        Nat.floor_le (by positivity)
      have h2 : (2 : ℝ) ^ ((ε' : ℝ) * E.m n) ≤ (2 : ℝ) ^ ((ε' : ℝ) * ((n : ℝ) + C * Lg n)) := by
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        apply mul_le_mul_of_nonneg_left _ hε'0.le
        have := hmC n
        unfold Lg
        exact_mod_cast this
      linarith
    have hcB : cB * Nat.log 2 n ≤ c₁ * Lg n := Nat.mul_le_mul (by omega) hlogn
    have hNb : (E.φ n).ν ≤ Nb c₁ n := by
      show (E.φ n).ℓ₁ + (E.φ n).ℓ₂ ≤ n + 2 * c₁ + c₁ * Lg n
      omega
    have hPb : 2 ^ (E.φ n).ℓ₂ ≤ Pb c₁ n := by
      unfold Pb
      apply Nat.pow_le_pow_right (by norm_num)
      omega
    have hNbR : ((E.φ n).ν : ℝ) ≤ (Nb c₁ n : ℝ) := by exact_mod_cast hNb
    have hXb : (2 : ℝ) ^ (((E.φ n).ν : ℝ) / 2) * ((E.φ n).ν : ℝ) ^ c₂ ≤ Xb c₁ c₂ n := by
      unfold Xb
      have h1 : (2 : ℝ) ^ (((E.φ n).ν : ℝ) / 2) ≤ (2 : ℝ) ^ ((Nb c₁ n : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have h2 : ((E.φ n).ν : ℝ) ^ c₂ ≤ (Nb c₁ n : ℝ) ^ c₂ :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hNbR c₂
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact stepBound_mono c₃ n (Nat.cast_nonneg _) hSb (Nat.cast_nonneg _) hNbR
      (Nat.cast_nonneg _) (by exact_mod_cast hPb) (by positivity) hXb
  -- the Sum-Product outputs are exact on the gates of an admissible description
  have hOa : ∀ D : Desc (E.φ n).ν, (∀ t, (D.g t).Bdd (E.gBw n)) →
      D.testA (E.spOut (E.φ n).ν) = D.testA sumProd := by
    intro D hgb
    refine testA_congr D _ (((E.φ n).ν : ℤ) ^ (E.φ n).ν) (fun gs hl hb => (hsp _ (by omega) gs hl hb).1)
      fun t => (hgb t).mono ?_
    show ((((E.φ n).ν + 1).factorial : ℕ) : ℤ) ≤ ((E.φ n).ν : ℤ) ^ (E.φ n).ν
    exact_mod_cast factorial_succ_le_pow hν3
  have hOb : ∀ D : Desc (E.φ n).ν, (∀ t, (D.g t).Bdd (E.gBw n)) →
      Desc.testB (E.φ n) D (E.spOut (E.φ n).ℓ₁) = Desc.testB (E.φ n) D sumProd := by
    intro D hgb
    have hBw0 : (0 : ℤ) ≤ E.gBw n := by unfold ENPData.gBw; positivity
    refine testB_congr (E.φ n) D _ (((E.φ n).ℓ₁ : ℤ) ^ (E.φ n).ℓ₁)
      (fun gs hl hb => (hsp _ hℓ2 gs hl hb).1) fun i η o =>
        (litGate_bdd (E.φ n) D hBw0 hgb i η o).mono ?_
    show ((E.φ n).ν + 1 : ℤ) * ((((E.φ n).ν + 1).factorial : ℕ) : ℤ) ≤
      ((E.φ n).ℓ₁ : ℤ) ^ (E.φ n).ℓ₁
    exact_mod_cast hbg
  constructor
  · -- `1^n ∈ L₀`: the description of the witness passes
    intro hL₀
    have hsatn : (E.φ n).Sat (wit n) := hwit n (hsat.mpr hL₀)
    obtain ⟨s, hs, hcirc⟩ := hcn
    have hres := exactSumThr_restrict (E.pl n) hcirc
    have hfun : (fun z => L (E.m n) ((E.pl n).place z)) = wit n := funext hLn
    rw [hfun] at hres
    obtain ⟨D, hDs, hj0, hj0b, hjb, hgb, hJ⟩ := desc_of_exactSumThr hres
    have hsS : s + 1 ≤ E.gS ε' n := by
      unfold ENPData.gS
      have : s ≤ ⌊(2 : ℝ) ^ ((ε' : ℝ) * E.m n)⌋₊ := Nat.le_floor hs
      omega
    have hfac : ((s + 1).factorial : ℤ) ≤ E.gBj ε' n := by
      unfold ENPData.gBj
      exact_mod_cast Nat.factorial_le hsS
    have hAdm : D.Adm (E.gS ε' n) (E.gBj ε' n) (E.gBw n) :=
      ⟨hDs ▸ hsS, hj0, le_trans hj0b hfac, fun t => le_trans (hjb t) hfac, fun t => hgb t⟩
    obtain ⟨hta, htb⟩ := tests_of_wit (E.φ n) D (wit n) hsatn hj0 hJ
    refine ⟨D, hAdm, hT D hAdm, ?_⟩
    rw [(hchk ε' n D hAdm).1, hOa D hgb, hOb D hgb]
    exact ⟨hta, htb⟩
  · -- a passing admissible description gives a satisfying assignment
    rintro ⟨D, hAdm, -, hacc⟩
    rw [(hchk ε' n D hAdm).1] at hacc
    obtain ⟨-, hj0, -, -, hgb⟩ := hAdm
    rw [hOa D hgb, hOb D hgb] at hacc
    exact hsat.mp (sat_of_tests (E.φ n) D hj0 hacc.1 hacc.2)


/-- The hypotheses of `enp_thm` on `wit` and `L` can be met for all data with `m` strictly
increasing: take `wit n` a satisfying assignment when one exists (`false` otherwise), and let `L`
read the placed label. -/
theorem exists_wit_lang (E : ENPData) (hm : StrictMono E.m) :
    ∃ wit : (n : ℕ) → BVec (E.φ n).ν → Bool,
      (∀ n, (∃ Y, (E.φ n).Sat Y) → (E.φ n).Sat (wit n)) ∧
      ∃ L : (m : ℕ) → BVec m → Bool, ∀ n z, L (E.m n) ((E.pl n).place z) = wit n z := by
  classical
  let wit : (n : ℕ) → BVec (E.φ n).ν → Bool := fun n =>
    if h : ∃ Y, (E.φ n).Sat Y then h.choose else fun _ => false
  refine ⟨wit, fun n h => ?_, ?_⟩
  · simp only [wit, dite_eq_left h]
    exact h.choose_spec
  · let L : (m : ℕ) → BVec m → Bool := fun m x =>
      if h : ∃ n, E.m n = m then
        wit h.choose (fun j => x (Fin.cast h.choose_spec ((E.pl h.choose).pos j)))
      else false
    refine ⟨L, fun n z => ?_⟩
    have h : ∃ k, E.m k = E.m n := ⟨n, rfl⟩
    have key : ∀ (k : ℕ) (e : E.m k = E.m n),
        wit k (fun j => (E.pl n).place z (Fin.cast e ((E.pl k).pos j))) = wit n z := by
      intro k e
      obtain rfl : k = n := hm.injective e
      congr 1
      funext j
      simp only [Fin.cast_eq_self]
      exact Placement.place_pos _ z j
    simp only [L, dite_eq_left h]
    exact key h.choose h.choose_spec

end EpRigidity.ENP
