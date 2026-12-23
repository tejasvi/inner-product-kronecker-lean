import Mathlib

/-!
# Theorem 3.44: the least period (the opening paragraph of the proof) and Step 3 (the shift, pigeonhole)

* `PerZ R d` — `R ⊆ ℤ_q` is invariant under translation by `d`; `exists_min_period` — the least period
  `q* ∣ q` of `R` (`q` itself is a period).
* `mem_iff_mem_image` — for a period `q*` of `R`, `t ∈ R` if and only if `t mod q* ∈ R* := R mod q*`, so
  `MOD_q^R = MOD_{q*}^{R*}`; `perZ_lift` — a period `δ` of `R*` is a period of `R`, so `R*` has no period
  `δ < q*` dividing `q*`.
* `exists_shift` — if `ω ≢ 0 (mod q*)` and `R*` is not invariant under `δ = gcd(ω, q*)`, there is `η₀` such
  that `R' = {τ : ωτ + η₀ ∈ R*}` is nonempty and proper (`ωτ` takes the value `δ` by Bézout).
* `exists_class` — pigeonhole: `ℓ` values in the `q* − 1` nonzero classes of `ℤ_{q*}` put at least
  `ℓ/(q* − 1)` of them in one class.
-/

open Finset

namespace EpRigidity
namespace MoCyc

/-- `R ⊆ ℤ_q` is invariant under translation by `d`. -/
def PerZ {q : ℕ} (R : Set (ZMod q)) (d : ℕ) : Prop := ∀ t : ZMod q, t ∈ R ↔ t + (d : ZMod q) ∈ R

theorem PerZ.add_mul {q : ℕ} {R : Set (ZMod q)} {d : ℕ} (h : PerZ R d) (t : ZMod q) (k : ℕ) :
    t ∈ R ↔ t + ((k * d : ℕ) : ZMod q) ∈ R := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, h (t + ((k * d : ℕ) : ZMod q))]
    have e : t + ((k * d : ℕ) : ZMod q) + (d : ZMod q) = t + (((k + 1) * d : ℕ) : ZMod q) := by
      push_cast
      ring
    rw [e]

/-- The least period `q* ∣ q` of `R`. -/
theorem exists_min_period {q : ℕ} (hq : 0 < q) (R : Set (ZMod q)) :
    ∃ qs, qs ∣ q ∧ 0 < qs ∧ PerZ R qs ∧ ∀ d, d ∣ q → 0 < d → PerZ R d → qs ≤ d := by
  classical
  have hex : ∃ d, d ∣ q ∧ 0 < d ∧ PerZ R d := ⟨q, dvd_refl q, hq, fun t => by simp⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2,
    fun d hd hd0 hper => Nat.find_min' hex ⟨hd, hd0, hper⟩⟩

theorem mem_iff_of_cast_eq {q qs : ℕ} (hq : 0 < q) (hdvd : qs ∣ q) {R : Set (ZMod q)}
    (hper : PerZ R qs) {t t' : ZMod q} (h : (ZMod.cast t : ZMod qs) = ZMod.cast t') :
    t ∈ R ↔ t' ∈ R := by
  have : NeZero q := ⟨by omega⟩
  have hD : (ZMod.cast (t' - t) : ZMod qs) = 0 := by
    rw [ZMod.cast_sub hdvd, h, sub_self]
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hD
  obtain ⟨k, hk⟩ := hD
  have ht' : t' = t + ((k * qs : ℕ) : ZMod q) := by
    have e : (((t' - t).val : ℕ) : ZMod q) = t' - t := ZMod.natCast_zmod_val _
    rw [hk, mul_comm] at e
    rw [e]
    ring
  rw [ht']
  exact hper.add_mul t k

/-- For a period `q*` of `R`: `t ∈ R ↔ (t mod q*) ∈ R mod q*`. -/
theorem mem_iff_mem_image {q qs : ℕ} (hq : 0 < q) (hdvd : qs ∣ q) {R : Set (ZMod q)}
    (hper : PerZ R qs) (t : ZMod q) :
    t ∈ R ↔ (ZMod.cast t : ZMod qs) ∈ (fun x : ZMod q => (ZMod.cast x : ZMod qs)) '' R := by
  constructor
  · intro ht
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t', ht', heq⟩
    exact (mem_iff_of_cast_eq hq hdvd hper heq).mp ht'

/-- A period of `R mod q*` is a period of `R`. -/
theorem perZ_lift {q qs : ℕ} (hq : 0 < q) (hdvd : qs ∣ q) {R : Set (ZMod q)} (hper : PerZ R qs)
    {δ : ℕ} (hδ : PerZ ((fun x : ZMod q => (ZMod.cast x : ZMod qs)) '' R) δ) : PerZ R δ := by
  intro t
  rw [mem_iff_mem_image hq hdvd hper t, mem_iff_mem_image hq hdvd hper (t + δ)]
  refine (hδ _).trans ?_
  rw [ZMod.cast_add hdvd, ZMod.cast_natCast hdvd]

/-- **The shift of Step 3.** -/
theorem exists_shift {qs : ℕ} (hqs : 0 < qs) (Rs : Set (ZMod qs)) (ω : ZMod qs)
    (hnp : ¬ PerZ Rs (Nat.gcd ω.val qs)) :
    ∃ η₀ : ZMod qs, {τ | ω * τ + η₀ ∈ Rs}.Nonempty ∧ {τ | ω * τ + η₀ ∈ Rs} ≠ Set.univ := by
  have : NeZero qs := ⟨by omega⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ZMod qs, ω * τ₀ = (Nat.gcd ω.val qs : ZMod qs) := by
    refine ⟨((Nat.gcdA ω.val qs : ℤ) : ZMod qs), ?_⟩
    have h := congrArg (fun x : ℤ => (x : ZMod qs)) (Nat.gcd_eq_gcd_ab ω.val qs)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val] at h
    exact h.symm
  obtain ⟨η, hη⟩ := not_forall.mp hnp
  refine ⟨η, ?_, ?_⟩ <;> by_cases h0 : η ∈ Rs
  · exact ⟨0, by simpa using h0⟩
  · have h1 : η + (Nat.gcd ω.val qs : ZMod qs) ∈ Rs := by
      by_contra h1
      exact hη ⟨fun h => absurd h h0, fun h => absurd h h1⟩
    refine ⟨τ₀, ?_⟩
    show ω * τ₀ + η ∈ Rs
    rw [hτ₀, add_comm]
    exact h1
  · have h1 : η + (Nat.gcd ω.val qs : ZMod qs) ∉ Rs := fun h1 => hη ⟨fun _ => h1, fun _ => h0⟩
    intro hU
    have hm : τ₀ ∈ {τ | ω * τ + η ∈ Rs} := hU ▸ Set.mem_univ τ₀
    have hm' : ω * τ₀ + η ∈ Rs := hm
    rw [hτ₀, add_comm] at hm'
    exact h1 hm'
  · intro hU
    have hm : (0 : ZMod qs) ∈ {τ | ω * τ + η ∈ Rs} := hU ▸ Set.mem_univ 0
    have hm' : ω * 0 + η ∈ Rs := hm
    rw [mul_zero, zero_add] at hm'
    exact h0 hm'

/-- **Pigeonhole (Step 3).** -/
theorem exists_class {qs ℓ : ℕ} (hqs : 2 ≤ qs) (f : Fin ℓ → ZMod qs) (hf : ∀ ρ, f ρ ≠ 0) :
    ∃ ω : ZMod qs, ω ≠ 0 ∧
      (ℓ : ℝ) ≤ ((qs : ℝ) - 1) * ((Finset.univ.filter fun ρ => f ρ = ω).card : ℝ) := by
  classical
  have : NeZero qs := ⟨by omega⟩
  have : Fact (1 < qs) := ⟨by omega⟩
  set t : Finset (ZMod qs) := Finset.univ.filter fun x => x ≠ 0 with ht
  have htcard : t.card = qs - 1 := by
    rw [ht, Finset.filter_ne' Finset.univ (0 : ZMod qs), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have htne : t.Nonempty := ⟨1, by simp [ht]⟩
  have hb : t.card • ((ℓ : ℝ) / ((qs : ℝ) - 1)) ≤ ((Finset.univ : Finset (Fin ℓ)).card : ℝ) := by
    rw [htcard, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hq1 : (2 : ℝ) ≤ qs := by exact_mod_cast hqs
    have hne : (qs : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < (qs : ℝ) - 1).ne'
    rw [Nat.cast_sub (by omega : 1 ≤ qs), Nat.cast_one]
    have e : ((qs : ℝ) - 1) * ((ℓ : ℝ) / ((qs : ℝ) - 1)) = ℓ := by field_simp
    rw [e]
  obtain ⟨ω, hω, hle⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (f := f)
    (fun ρ _ => by simpa [ht] using hf ρ) htne hb
  refine ⟨ω, by simpa [ht] using hω, ?_⟩
  have hq1 : (0 : ℝ) < (qs : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < qs by omega))
  rw [div_le_iff₀ hq1] at hle
  calc (ℓ : ℝ) ≤ ((Finset.univ.filter fun ρ => f ρ = ω).card : ℝ) * ((qs : ℝ) - 1) := hle
    _ = ((qs : ℝ) - 1) * ((Finset.univ.filter fun ρ => f ρ = ω).card : ℝ) := mul_comm _ _

end MoCyc
end EpRigidity
