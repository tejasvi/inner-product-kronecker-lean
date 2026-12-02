import EpRigidity.Proofs.M.Basic

/-!
# Theorem M: a small hitting set of usable pairs (replaces Lemma 3.22)

If every piece `J ∈ I` is "hit" (transparent) by at least a `θ`-fraction of the usable pairs `𝒰`,
then greedily chosen `t` pairs leave at most `|I| (1 − θ)^t` pieces unhit (averaging).  With
`|I| (1 − θ)^{m₀} < 1` and `m₀ ≤ |𝒰|` this gives a set `O ⊆ 𝒰` of exactly `m₀` pairs hitting every
piece.  (The paper orders `𝒰` randomly so that every window of `m₀` consecutive pairs hits every
piece; the node argument only uses one such window, see the proof notes.)
-/

open Finset

namespace EpRigidity

namespace ThmM

theorem exists_heavy {α ι : Type*} (𝒰 : Finset α) (h𝒰 : 𝒰.Nonempty) (R : Finset ι)
    (tr : ι → α → Prop) [∀ J, DecidablePred (tr J)] (θ : ℝ)
    (hT : ∀ J ∈ R, θ * 𝒰.card ≤ (𝒰.filter (tr J)).card) :
    ∃ π ∈ 𝒰, θ * R.card ≤ (R.filter fun J => tr J π).card := by
  classical
  by_contra hcon
  push_neg at hcon
  have h1 : ∑ π ∈ 𝒰, ((R.filter fun J => tr J π).card : ℝ) < ∑ _π ∈ 𝒰, θ * R.card :=
    Finset.sum_lt_sum_of_nonempty h𝒰 hcon
  have h2 : ∑ π ∈ 𝒰, ((R.filter fun J => tr J π).card : ℝ) =
      ∑ J ∈ R, ((𝒰.filter (tr J)).card : ℝ) := by
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  have h3 : ∑ J ∈ R, θ * (𝒰.card : ℝ) ≤ ∑ J ∈ R, ((𝒰.filter (tr J)).card : ℝ) :=
    Finset.sum_le_sum hT
  rw [h2] at h1
  simp only [Finset.sum_const, nsmul_eq_mul] at h1 h3
  have : (R.card : ℝ) * (θ * 𝒰.card) = (𝒰.card : ℝ) * (θ * R.card) := by ring
  linarith

theorem greedy_hitting {α ι : Type*} [DecidableEq α] (𝒰 : Finset α) (h𝒰 : 𝒰.Nonempty)
    (I : Finset ι) (tr : ι → α → Prop) [∀ J, DecidablePred (tr J)] (θ : ℝ) (hθ1 : θ ≤ 1)
    (hT : ∀ J ∈ I, θ * 𝒰.card ≤ (𝒰.filter (tr J)).card) :
    ∀ t : ℕ, ∃ O ⊆ 𝒰, O.card ≤ t ∧
      ((I.filter fun J => ∀ π ∈ O, ¬ tr J π).card : ℝ) ≤ I.card * (1 - θ) ^ t := by
  intro t
  induction t with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨O, hO, hOc, hR⟩ := ih
    set R := I.filter fun J => ∀ π ∈ O, ¬ tr J π with hRdef
    have hRT : ∀ J ∈ R, θ * 𝒰.card ≤ (𝒰.filter (tr J)).card :=
      fun J hJ => hT J (Finset.mem_filter.mp hJ).1
    obtain ⟨π, hπ, hheavy⟩ := exists_heavy 𝒰 h𝒰 R tr θ hRT
    refine ⟨insert π O, Finset.insert_subset hπ hO, (Finset.card_insert_le _ _).trans
      (by omega), ?_⟩
    have hsub : (I.filter fun J => ∀ π' ∈ insert π O, ¬ tr J π') =
        R.filter fun J => ¬ tr J π := by
      ext J
      simp only [hRdef, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
      tauto
    rw [hsub]
    have hsplit := Finset.card_filter_add_card_filter_not (s := R) (fun J => tr J π)
    have hR' : ((R.filter fun J => ¬ tr J π).card : ℝ) = R.card - (R.filter fun J => tr J π).card := by
      rw [← hsplit]
      push_cast
      ring
    rw [hR', pow_succ]
    have h0 : (0 : ℝ) ≤ 1 - θ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hR h0]

/-- **Hitting set.**  Under `|I| (1 − θ)^{m₀} < 1` and `m₀ ≤ |𝒰|`, some `m₀` usable pairs hit every
piece. -/
theorem hitting_set {α ι : Type*} [DecidableEq α] (𝒰 : Finset α) (h𝒰 : 𝒰.Nonempty) (I : Finset ι)
    (tr : ι → α → Prop) [∀ J, DecidablePred (tr J)] (θ : ℝ) (hθ1 : θ ≤ 1)
    (hT : ∀ J ∈ I, θ * 𝒰.card ≤ (𝒰.filter (tr J)).card) (m₀ : ℕ) (hm₀ : m₀ ≤ 𝒰.card)
    (hsmall : (I.card : ℝ) * (1 - θ) ^ m₀ < 1) :
    ∃ O ⊆ 𝒰, O.card = m₀ ∧ ∀ J ∈ I, ∃ π ∈ O, tr J π := by
  classical
  obtain ⟨O, hO, hOc, hR⟩ := greedy_hitting 𝒰 h𝒰 I tr θ hθ1 hT m₀
  have hR0 : (I.filter fun J => ∀ π ∈ O, ¬ tr J π).card = 0 := by
    have : ((I.filter fun J => ∀ π ∈ O, ¬ tr J π).card : ℝ) < 1 := lt_of_le_of_lt hR hsmall
    exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
  obtain ⟨O', hOO', hO'𝒰, hO'c⟩ := Finset.exists_subsuperset_card_eq hO hOc hm₀
  refine ⟨O', hO'𝒰, hO'c, fun J hJ => ?_⟩
  by_contra hcon
  push_neg at hcon
  have : J ∈ I.filter fun J => ∀ π ∈ O, ¬ tr J π :=
    Finset.mem_filter.mpr ⟨hJ, fun π hπ => hcon π (hOO' hπ)⟩
  rw [Finset.card_eq_zero] at hR0
  rw [hR0] at this
  exact Finset.notMem_empty _ this

end ThmM

end EpRigidity
