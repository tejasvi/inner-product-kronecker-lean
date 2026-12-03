import EpRigidity.Proofs.V4.RandBasic

/-!
# Prefix laws of off gates (Lemma 7.42)

A fresh row with uniform `U ∈ (0,1)` has `u(i) ≤ (kU)^{−α} − γ` exactly when `U ≤ φ(V_i)`, with
`φ(v) = G((kv)^{−α} + γ)` and `G(t) = t^{−1/α}/k`. The map `φ` is increasing, `φ(v) ≤ v`, and it is
`1`-Lipschitz by the convexity of `G` (`Ginv_shift`). If exactly `c` columns are in the prefix, then
`U ∈ (φ(U^{(c+1)}), φ(U^{(c)})]`, so `ν(c) ≤ φ(U^{(c)}) − φ(U^{(c+1)}) ≤ U^{(c)} − U^{(c+1)}`.
Consecutive order statistics bound a spacing, which gives the bound under column-typicality.

* `rank_lt_of_lt`, `exists_rank`: the rank `#{i ∈ C : V_j ≤ V_i}` is a bijection of `C` onto
  `{1, …, |C|}` for injective values.
* `tp_lem_s5pl_holds`: Lemma 7.42.
-/

open Finset MeasureTheory Set

namespace EpRigidity

namespace RandS5pl

open RandBasic TP Classical

variable {k : ℕ}

/-- `φ(v) = G((kv)^{−α} + γ)`. -/
noncomputable def phiC (α : ℝ) (k : ℕ) (γ v : ℝ) : ℝ := Ginv α k (rpW α k v + γ)

theorem cond_iff {α γ v U : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hγ : 0 ≤ γ) (hv : 0 < v)
    (hU : 0 < U) : rpW α k v ≤ rpW α k U - γ ↔ U ≤ phiC α k γ v := by
  rw [le_sub_iff_add_le]
  exact le_rpW_iff hα hk hU (by have := rpW_pos (α := α) hk hv; linarith)

theorem phiC_lt {α γ a b : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hγ : 0 ≤ γ) (ha : 0 < a)
    (hab : a < b) : phiC α k γ a < phiC α k γ b := by
  unfold phiC
  have hb : 0 < b := ha.trans hab
  exact Ginv_lt_Ginv hα hk (by have := rpW_pos (α := α) hk hb; linarith)
    (by have := rpW_lt_rpW hα hk ha hab; linarith)

theorem phiC_le_phiC {α γ a b : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hγ : 0 ≤ γ) (ha : 0 < a)
    (hab : a ≤ b) : phiC α k γ a ≤ phiC α k γ b := by
  rcases hab.lt_or_eq with h | h
  · exact (phiC_lt hα hk hγ ha h).le
  · rw [h]

theorem phiC_sub_le {α γ a b : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hγ : 0 ≤ γ) (ha : 0 < a)
    (hab : a ≤ b) : phiC α k γ b - phiC α k γ a ≤ b - a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hAB : rpW α k b ≤ rpW α k a := by
    rcases hab.lt_or_eq with h | h
    · exact (rpW_lt_rpW hα hk ha h).le
    · rw [h]
  have := Ginv_shift hα hk (rpW_pos (α := α) hk hb) hAB hγ
  rw [Ginv_rpW hα hk hb, Ginv_rpW hα hk ha] at this
  unfold phiC
  linarith

theorem phiC_le {α γ v : ℝ} (hα : 0 < α) (hk : 1 ≤ k) (hγ : 0 ≤ γ) (hv : 0 < v) :
    phiC α k γ v ≤ v := by
  unfold phiC
  have := Ginv_le_Ginv (k := k) hα hk (rpW_pos (α := α) hk hv)
    (le_add_of_nonneg_right hγ : rpW α k v ≤ rpW α k v + γ)
  rwa [Ginv_rpW hα hk hv] at this

/-! ## Ranks -/

theorem rank_lt_of_lt {C : Finset (Fin k)} {V : Fin k → ℝ} {i j : Fin k} (hi : i ∈ C)
    (hij : V i < V j) :
    (C.filter fun l => V j ≤ V l).card < (C.filter fun l => V i ≤ V l).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun l hl => ?_) |>.mpr ⟨i, ?_, ?_⟩
  · simp only [mem_filter] at hl ⊢
    exact ⟨hl.1, hij.le.trans hl.2⟩
  · simp only [mem_filter]
    exact ⟨hi, le_rfl⟩
  · simp only [mem_filter, not_and, not_le]
    exact fun _ => hij

theorem rank_succ {C : Finset (Fin k)} {V : Fin k → ℝ} (hinj : Set.InjOn V C) {j : Fin k}
    (hj : j ∈ C) :
    (C.filter fun i => V j < V i).card + 1 = (C.filter fun i => V j ≤ V i).card := by
  have : C.filter (fun i => V j ≤ V i) = insert j (C.filter fun i => V j < V i) := by
    ext i
    simp only [mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hi, hle⟩
      rcases hle.lt_or_eq with h | h
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl (hinj hi hj h.symm)
    · rintro (rfl | ⟨hi, h⟩)
      · exact ⟨hj, le_rfl⟩
      · exact ⟨hi, h.le⟩
  rw [this, card_insert_of_notMem (by simp)]

theorem exists_rank {C : Finset (Fin k)} {V : Fin k → ℝ} (hinj : Set.InjOn V C) {c : ℕ}
    (hc1 : 1 ≤ c) (hc : c ≤ C.card) : ∃ j ∈ C, (C.filter fun i => V j ≤ V i).card = c := by
  have hsurj := Finset.surjOn_of_injOn_of_card_le (s := C) (t := Icc 1 C.card)
    (fun j => (C.filter fun i => V j ≤ V i).card)
    (by
      intro j hj
      simp only [coe_Icc, Set.mem_Icc]
      refine ⟨Finset.card_pos.mpr ⟨j, by simp [Finset.mem_coe.mp hj]⟩, card_filter_le _ _⟩)
    (by
      intro j hj j' hj' h
      by_contra hne
      have hV : V j ≠ V j' := fun h' => hne (hinj hj hj' h')
      rcases lt_or_gt_of_ne hV with hlt | hlt
      · have := rank_lt_of_lt (Finset.mem_coe.mp hj) hlt
        simp only at h
        omega
      · have := rank_lt_of_lt (Finset.mem_coe.mp hj') hlt
        simp only at h
        omega)
    (by simp)
  obtain ⟨j, hj, hjc⟩ := hsurj (by simp only [coe_Icc, Set.mem_Icc]; exact ⟨hc1, hc⟩)
  exact ⟨j, hj, hjc⟩

/-! ## Lemma 7.42 -/

theorem tp_lem_s5pl_holds : tp_lem_s5pl := by
  intro α C₁ k C V γ hα hk hγ hV hinj
  set ν : ℕ → ℝ := fun c => nuPref α (fun i => rpW α k (V i)) C γ c with hν
  have hfilt : ∀ U, 0 < U → (C.filter fun i => rpW α k (V i) ≤ rpW α k U - γ) =
      C.filter fun i => U ≤ phiC α k γ (V i) := by
    intro U hU
    exact filter_congr fun i hi => cond_iff hα hk hγ (hV i hi).1 hU
  have hmono : ∀ i ∈ C, ∀ i' ∈ C, V i ≤ V i' → phiC α k γ (V i) ≤ phiC α k γ (V i') :=
    fun i hi _ _ h => phiC_le_phiC hα hk hγ (hV i hi).1 h
  -- the prefix count `c` forces `U ≤ φ(V_j)` for the value of rank `c`
  have hup : ∀ (c : ℕ) (j : Fin k), j ∈ C → (C.filter fun i => V j ≤ V i).card = c → ∀ U,
      (C.filter fun i => U ≤ phiC α k γ (V i)).card = c → U ≤ phiC α k γ (V j) := by
    intro c j hj hc U hU
    by_contra hlt
    have hsub : C.filter (fun i => U ≤ phiC α k γ (V i)) ⊆ C.filter (fun i => V j < V i) := by
      intro i hi
      simp only [mem_filter] at hi ⊢
      refine ⟨hi.1, lt_of_not_ge fun hle => hlt ?_⟩
      exact hi.2.trans (hmono i hi.1 j hj hle)
    have h1 := Finset.card_le_card hsub
    have h2 := rank_succ hinj hj
    omega
  -- and `φ(V_{j'}) < U` for the value of rank `c + 1`
  have hlow : ∀ (c : ℕ) (j' : Fin k), j' ∈ C → (C.filter fun i => V j' ≤ V i).card = c + 1 →
      ∀ U, (C.filter fun i => U ≤ phiC α k γ (V i)).card = c → phiC α k γ (V j') < U := by
    intro c j' hj' hc U hU
    by_contra hle
    have hsub : C.filter (fun i => V j' ≤ V i) ⊆ C.filter (fun i => U ≤ phiC α k γ (V i)) := by
      intro i hi
      simp only [mem_filter] at hi ⊢
      exact ⟨hi.1, (le_of_not_gt hle).trans (hmono j' hj' i hi.1 hi.2)⟩
    have := Finset.card_le_card hsub
    omega
  have hset : ∀ c, ν c = unif01.real {U : ℝ |
      (C.filter fun i => rpW α k (V i) ≤ rpW α k U - γ).card = c} := fun c => rfl
  -- part one
  have part1 : ∀ (c : ℕ) (j : Fin k), 1 ≤ c → j ∈ C → (C.filter fun i => V j ≤ V i).card = c →
      (∀ j' ∈ C, (C.filter fun i => V j' ≤ V i).card = c + 1 → ν c ≤ V j - V j') ∧
      (c = C.card → ν c ≤ V j) := by
    intro c j hc1 hj hcj
    refine ⟨fun j' hj' hcj' => ?_, fun _ => ?_⟩
    · have hlt : V j' < V j := by
        by_contra hle
        have := rank_lt_of_lt hj (lt_of_le_of_ne (le_of_not_gt hle) fun h => by
          rw [h] at hcj; omega)
        omega
      have hab : phiC α k γ (V j') ≤ phiC α k γ (V j) := hmono j' hj' j hj hlt.le
      rw [hset]
      refine (unif01_real_le hab fun U hU hU01 => ?_).trans
        (phiC_sub_le hα hk hγ (hV j' hj').1 hlt.le)
      simp only [Set.mem_setOf_eq] at hU
      rw [hfilt U hU01.1] at hU
      exact ⟨hlow c j' hj' hcj' U hU, hup c j hj hcj U hU⟩
    · rw [hset]
      have h0 : (0 : ℝ) ≤ phiC α k γ (V j) := (Ginv_pos hk
        (by have := rpW_pos (α := α) hk (hV j hj).1; linarith)).le
      refine (unif01_real_le h0 fun U hU hU01 => ?_).trans
        (by have := phiC_le hα hk hγ (hV j hj).1; linarith)
      simp only [Set.mem_setOf_eq] at hU
      rw [hfilt U hU01.1] at hU
      exact ⟨hU01.1, hup c j hj hcj U hU⟩
  refine ⟨part1, fun hsp c hc1 => ?_⟩
  show ν c ≤ _
  set s : ℝ := tpC0 C₁ * Real.log C.card / C.card with hs
  -- consecutive ranks leave a gap
  have hgap : ∀ (c : ℕ) (j j' : Fin k), j ∈ C → j' ∈ C →
      (C.filter fun i => V j ≤ V i).card = c → (C.filter fun i => V j' ≤ V i).card = c + 1 →
      V j - V j' ≤ s := by
    intro c j j' hj hj' hcj hcj'
    have hlt : V j' < V j := by
      by_contra hle
      have := rank_lt_of_lt hj (lt_of_le_of_ne (le_of_not_gt hle) fun h => by
        rw [h] at hcj; omega)
      omega
    refine hsp (V j') (V j) (hV j' hj').1.le hlt (hV j hj).2.le fun i hi hiV => ?_
    have h1 := rank_lt_of_lt hi hiV.2
    have h2 := rank_lt_of_lt hj' hiV.1
    omega
  have hmin : ∀ j, j ∈ C → (C.filter fun i => V j ≤ V i).card = C.card → V j ≤ s := by
    intro j hj hcj
    have := hsp 0 (V j) le_rfl (hV j hj).1 (hV j hj).2.le fun i hi hiV => by
      have h1 := rank_lt_of_lt hi hiV.2
      have h2 := card_filter_le C (fun l => V i ≤ V l)
      omega
    linarith
  by_cases hcC : c ≤ C.card
  · obtain ⟨j, hj, hcj⟩ := exists_rank hinj hc1 hcC
    by_cases hlast : c = C.card
    · exact ((part1 c j hc1 hj hcj).2 hlast).trans (hmin j hj (hcj.trans hlast))
    · obtain ⟨j', hj', hcj'⟩ := exists_rank hinj (by omega : 1 ≤ c + 1) (by omega)
      exact ((part1 c j hc1 hj hcj).1 j' hj' hcj').trans (hgap c j j' hj hj' hcj hcj')
  · have hν0 : ν c = 0 := by
      rw [hset]
      have : {U : ℝ | (C.filter fun i => rpW α k (V i) ≤ rpW α k U - γ).card = c} = ∅ := by
        ext U
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have := card_filter_le C (fun i => rpW α k (V i) ≤ rpW α k U - γ)
        omega
      rw [this]
      simp
    rw [hν0]
    by_cases hne : C.Nonempty
    · obtain ⟨j, hj, hcj⟩ := exists_rank hinj (Finset.card_pos.mpr hne) le_rfl
      exact (hV j hj).1.le.trans (hmin j hj hcj)
    · have hC : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have := hsp 0 1 le_rfl one_pos le_rfl (fun i hi => by simp [hC] at hi)
      linarith

end RandS5pl

end EpRigidity
