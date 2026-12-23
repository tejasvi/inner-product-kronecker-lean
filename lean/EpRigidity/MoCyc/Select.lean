import EpRigidity.MoCyc.Restrict

/-!
# Theorem 3.44, Step 2: many signed sets of visible weight

For a modulus `q* ≥ 2` with `3 ∤ q*` and the form `bil` of a `MOD_6 ∘ MOD_3` circuit, if `(2j+1)² ≤ n` for every
`j < k`, there are signed sets `v_0, …, v_{k−1}` on `[n]` with pairwise disjoint supports, at most `k²`
coordinates in their supports, `wt(v_ρ) ≢ 0 (mod q*)` and `bil(v_ρ, v_σ) = 0` for `ρ ≠ σ`
(`exists_signed_sets`). Each new set is a dependency of the vectors `b_i = (bil(e_i, v_σ))_{σ < k}`,
`i` outside the supports chosen so far, given by Lemma 3.45 (`visible_dependency`).

The paper bounds the support of the `ρ`-th set by `2ρ − 1`; the invariant kept here is the total number of
coordinates in the first `k` supports, at most `k²`, which is all that the counting uses (each new support has
at most `2k + 1` coordinates and `k² + 2k + 1 = (k + 1)²`).
-/

open Finset

namespace EpRigidity
namespace MoCyc

/-- **Step 2 of the proof of Theorem 3.44.** -/
theorem exists_signed_sets {n s : ℕ} (qs : ℕ) (hq : 2 ≤ qs) (h3 : ¬ 3 ∣ qs) (a : Fin s → ℤ)
    (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod 3)) :
    ∀ k : ℕ, (∀ j < k, (2 * j + 1) ^ 2 ≤ n) →
      ∃ v : Fin k → Fin n → ZMod 3,
        (∀ ρ σ, ρ ≠ σ → ∀ i, v ρ i = 0 ∨ v σ i = 0) ∧
        (Finset.univ.filter fun i => ∃ ρ, v ρ i ≠ 0).card ≤ k * k ∧
        (∀ ρ, ¬ (qs : ℤ) ∣ wt3 (v ρ)) ∧
        (∀ ρ σ, ρ ≠ σ → bil a w B (v ρ) (v σ) = 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun ρ => ρ.elim0, fun ρ => ρ.elim0, by simp, fun ρ => ρ.elim0, fun ρ => ρ.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨v, hdisj, hcard, hwt, horth⟩ := ih fun j hj => hk j (by omega)
    set Uk := Finset.univ.filter fun i => ∃ ρ, v ρ i ≠ 0 with hUk
    have hU : k * (k + 2) + 1 ≤ (Finset.univ \ Uk).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have h1 := hk k (by omega)
      have h2 : (2 * k + 1) ^ 2 = 4 * (k * k) + 4 * k + 1 := by ring
      have h3 : k * (k + 2) = k * k + 2 * k := by ring
      omega
    obtain ⟨c, hcU, hcs, hcsupp, hcw⟩ := visible_dependency qs k hq h3 (Finset.univ \ Uk)
      (fun i σ => bil a w B (Pi.single i 1) (v σ)) hU
    have hc0 : ∀ i ∈ Uk, c i = 0 := fun i hi => hcU i fun h => (Finset.mem_sdiff.mp h).2 hi
    have hcorth : ∀ σ, bil a w B c (v σ) = 0 := by
      intro σ
      rw [bil_sum_left]
      have := congrFun hcs σ
      simpa [Finset.sum_apply] using this
    have key : ∀ i (σ' : Fin k), c i = 0 ∨ v σ' i = 0 := fun i σ' => by
      by_cases hv : v σ' i = 0
      · exact Or.inr hv
      · exact Or.inl (hc0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ', hv⟩))
    refine ⟨Fin.snoc (α := fun _ => Fin n → ZMod 3) v c, ?_, ?_, ?_, ?_⟩
    · intro ρ σ hρσ i
      induction ρ using Fin.lastCases with
      | last =>
        induction σ using Fin.lastCases with
        | last => exact absurd rfl hρσ
        | cast σ' => simpa using key i σ'
      | cast ρ' =>
        induction σ using Fin.lastCases with
        | last => simpa using (key i ρ').symm
        | cast σ' =>
          simp only [Fin.snoc_castSucc]
          exact hdisj ρ' σ' (fun h => hρσ (by rw [h])) i
    · have hsub : (Finset.univ.filter fun i =>
          ∃ ρ, Fin.snoc (α := fun _ => Fin n → ZMod 3) v c ρ i ≠ 0) ⊆
          Uk ∪ Finset.univ.filter fun i => c i ≠ 0 := by
        intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨-, ρ, hρ⟩ := hi
        rw [Finset.mem_union]
        induction ρ using Fin.lastCases with
        | last =>
          right
          simpa using hρ
        | cast ρ' =>
          left
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ρ', by simpa using hρ⟩
      have h2 := Finset.card_union_le Uk (Finset.univ.filter fun i => c i ≠ 0)
      calc _ ≤ (Uk ∪ Finset.univ.filter fun i => c i ≠ 0).card := Finset.card_le_card hsub
        _ ≤ k * k + (2 * k + 1) := by omega
        _ = (k + 1) * (k + 1) := by ring
    · intro ρ
      induction ρ using Fin.lastCases with
      | last => simpa using hcw
      | cast ρ' => simpa using hwt ρ'
    · intro ρ σ hρσ
      induction ρ using Fin.lastCases with
      | last =>
        induction σ using Fin.lastCases with
        | last => exact absurd rfl hρσ
        | cast σ' => simpa using hcorth σ'
      | cast ρ' =>
        induction σ using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [bil_comm]
          exact hcorth ρ'
        | cast σ' =>
          simp only [Fin.snoc_castSucc]
          exact horth ρ' σ' (fun h => hρσ (by rw [h]))

end MoCyc
end EpRigidity
