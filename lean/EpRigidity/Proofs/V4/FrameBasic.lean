import EpRigidity.Statements.S7Frame
import EpRigidity.Proofs.V3.DTSwap
import EpRigidity.Proofs.M.Covering

/-!
# Linear covers, moves, levels and cells (Lemmas 7.2, 7.7, Definitions 7.6, 7.8)

* `tp_lem_linear_holds`: for square-free `m`, `∑ a_j g_j ≡ 0 (mod m)` iff the reduction of the sum
  vanishes modulo every prime factor of `m` (Chinese remainder theorem).
* `tp_def_moves_holds`: an applicable move `ω = (I, J)` is reversed by `(J, I)`, and
  `⟨x^ω, y⟩ + ∑_{j∈J} y_j = ⟨x, y⟩ + ∑_{i∈I} y_i`; so descending moves lower the level by `h`
  and ascending moves raise it by `h`.
* `tp_lem_level_holds`: a function vanishing on `L_r` vanishes after a descending move from
  `L_{r+h}` or an ascending move from `L_{r−h}`.
* `tp_def_jumps_holds`: a key `cellKey Δ d` is determined by the number of points of `Δ` above `d`
  and by whether `d ∈ Δ`, which gives at most `2|Δ| + 1` keys; the moves inside `G` are ordered
  pairs of distinct `h`-subsets of `G`, so `2|Δ_G(w)| + 1 ≤ 3|G|^{2h}`; and the jump `T_{w,d}` on
  moves inside `G` depends on `d` only through the set of points of `Δ_G(w)` above `d`.
-/

open Finset

namespace EpRigidity

namespace FrameBasic

open TP Classical

variable {k : ℕ}

/-! ## Lemma 7.2 -/

theorem tp_lem_linear_holds : tp_lem_linear := by
  intro m hm X N g a z
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact not_squarefree_zero hm
  rw [Int.modEq_zero_iff_dvd, ThmM.int_dvd_iff_primePow m hm0]
  refine forall₂_congr fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hf1 : m.factorization p = 1 := by
    have h1 := hm.natFactorization_le_one p
    have h2 : 0 < m.factorization p :=
      hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [hf1, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-! ## Definition 7.6 -/

theorem moveApply_mem_I {I J : Finset (Fin k)} (x : BVec k) {i : Fin k} (hi : i ∈ I) :
    moveApply I J x i = 1 := by
  simp [moveApply, hi]

theorem moveApply_mem_J {I J : Finset (Fin k)} (hIJ : Disjoint I J) (x : BVec k) {j : Fin k}
    (hj : j ∈ J) : moveApply I J x j = 0 := by
  have : j ∉ I := fun h => Finset.disjoint_left.mp hIJ h hj
  simp [moveApply, hj, this]

theorem moveApply_other {I J : Finset (Fin k)} (x : BVec k) {l : Fin k} (hI : l ∉ I) (hJ : l ∉ J) :
    moveApply I J x l = x l := by
  simp [moveApply, hI, hJ]

/-- `⟨x^ω, y⟩ + ∑_{j∈J} y_j = ⟨x, y⟩ + ∑_{i∈I} y_i` for an applicable move. -/
theorem ip_moveApply {I J : Finset (Fin k)} (hIJ : Disjoint I J) {x : BVec k}
    (hx : Applicable I J x) (y : BVec k) :
    ip (moveApply I J x) y + ∑ j ∈ J, (y j : ℕ) = ip x y + ∑ i ∈ I, (y i : ℕ) := by
  have h : ∀ l, ((moveApply I J x l : ℕ) * (y l : ℕ)) + (if l ∈ J then (y l : ℕ) else 0) =
      (x l : ℕ) * (y l : ℕ) + (if l ∈ I then (y l : ℕ) else 0) := by
    intro l
    by_cases hlI : l ∈ I
    · have hlJ : l ∉ J := fun h => Finset.disjoint_left.mp hIJ hlI h
      simp [moveApply_mem_I x hlI, hx.1 l hlI, hlI, hlJ]
    · by_cases hlJ : l ∈ J
      · simp [moveApply_mem_J hIJ x hlJ, hx.2 l hlJ, hlI, hlJ]
      · simp [moveApply_other x hlI hlJ, hlI, hlJ]
  have := Finset.sum_congr rfl fun l (_ : l ∈ (Finset.univ : Finset (Fin k))) => h l
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.univ_inter] at this
  simpa [ip] using this

theorem tp_def_moves_holds : tp_def_moves := by
  intro k h I J x y hmove hx
  obtain ⟨hI, hJ, hIJ⟩ := hmove
  refine ⟨⟨⟨fun j hj => moveApply_mem_J hIJ x hj, fun i hi => moveApply_mem_I x hi⟩, ?_⟩, ?_, ?_⟩
  · funext l
    by_cases hlJ : l ∈ J
    · rw [moveApply_mem_I _ hlJ, hx.2 l hlJ]
    · by_cases hlI : l ∈ I
      · rw [moveApply_mem_J hIJ.symm _ hlI, hx.1 l hlI]
      · rw [moveApply_other _ hlJ hlI, moveApply_other _ hlI hlJ]
  · intro hd
    have e := ip_moveApply hIJ hx y
    have s1 : ∑ j ∈ J, (y j : ℕ) = h := by
      rw [Finset.sum_congr rfl fun j hj => by rw [hd.2.2 j hj], ← hJ]
      simp
    have s2 : ∑ i ∈ I, (y i : ℕ) = 0 := Finset.sum_eq_zero fun i hi => by rw [hd.2.1 i hi]; rfl
    omega
  · intro ha
    have e := ip_moveApply hIJ hx y
    have s1 : ∑ i ∈ I, (y i : ℕ) = h := by
      rw [Finset.sum_congr rfl fun i hi => by rw [ha.2.1 i hi], ← hI]
      simp
    have s2 : ∑ j ∈ J, (y j : ℕ) = 0 := Finset.sum_eq_zero fun j hj => by rw [ha.2.2 j hj]; rfl
    omega

/-! ## Lemma 7.7 -/

theorem tp_lem_level_holds : tp_lem_level := by
  intro q p k F r h _ _ hF
  refine ⟨fun x y hxy I J hmove hd => hF _ _ ?_, fun x y hxy I J hmove ha => hF _ _ ?_⟩
  · have e := ((tp_def_moves_holds k h I J x y hmove hd.1).2.1 hd)
    unfold OnLevel at hxy ⊢
    have e' : ((ip (moveApply I J x) y : ℕ) : ZMod q) + (h : ZMod q) = r + h := by
      rw [← hxy, ← Nat.cast_add, e]
    exact add_right_cancel e'
  · have e := ((tp_def_moves_holds k h I J x y hmove ha.1).2.2 ha)
    unfold OnLevel at hxy ⊢
    rw [e, Nat.cast_add, hxy, sub_add_cancel]

/-! ## Definition 7.8 -/

/-- Two reals with the same number of points of `Δ` above them have the same set of such points. -/
theorem filter_eq_of_card_eq (Δ : Finset ℝ) {d d' : ℝ}
    (h : (Δ.filter fun δ => d ≤ δ).card = (Δ.filter fun δ => d' ≤ δ).card) :
    (Δ.filter fun δ => d ≤ δ) = Δ.filter fun δ => d' ≤ δ := by
  rcases le_total d d' with hdd | hdd
  · have hsub : (Δ.filter fun δ => d' ≤ δ) ⊆ Δ.filter fun δ => d ≤ δ := by
      intro δ hδ
      simp only [Finset.mem_filter] at hδ ⊢
      exact ⟨hδ.1, hdd.trans hδ.2⟩
    exact (Finset.eq_of_subset_of_card_le hsub h.le).symm
  · have hsub : (Δ.filter fun δ => d ≤ δ) ⊆ Δ.filter fun δ => d' ≤ δ := by
      intro δ hδ
      simp only [Finset.mem_filter] at hδ ⊢
      exact ⟨hδ.1, hdd.trans hδ.2⟩
    exact Finset.eq_of_subset_of_card_le hsub h.ge

theorem ncard_range_cellKey_le (Δ : Finset ℝ) :
    (Set.range (cellKey Δ)).ncard ≤ 2 * Δ.card + 1 := by
  set t : Finset (ℕ × Bool) := ((range (Δ.card + 1)) ×ˢ (univ : Finset Bool)).erase (0, true)
  have ht : t.card = 2 * Δ.card + 1 := by
    have hmem : ((0 : ℕ), true) ∈ (range (Δ.card + 1)) ×ˢ (univ : Finset Bool) := by simp
    rw [Finset.card_erase_of_mem hmem, Finset.card_product, Finset.card_range]
    simp only [Finset.card_univ, Fintype.card_bool]
    omega
  have key : (Set.range (cellKey Δ)).ncard ≤ (t : Set (ℕ × Bool)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun κ => (κ.1.card, κ.2)) ?_ ?_ (Finset.finite_toSet t)
    · rintro _ ⟨d, rfl⟩
      simp only [cellKey, Finset.coe_erase, Set.mem_sdiff, Finset.coe_product, Set.mem_prod,
        Finset.coe_range, Set.mem_Iio, Finset.coe_univ, Set.mem_univ, and_true,
        Set.mem_singleton_iff, Prod.mk.injEq, t]
      refine ⟨Nat.lt_succ_of_le (Finset.card_filter_le _ _), fun h0 => ?_⟩
      have hd : d ∈ Δ := of_decide_eq_true h0.2
      have : d ∈ Δ.filter fun δ => d ≤ δ := Finset.mem_filter.mpr ⟨hd, le_refl d⟩
      exact (Finset.card_pos.mpr ⟨d, this⟩).ne' h0.1
    · rintro _ ⟨d, rfl⟩ _ ⟨d', rfl⟩ h
      simp only [cellKey, Prod.mk.injEq] at h ⊢
      exact ⟨filter_eq_of_card_eq Δ h.1, h.2⟩
  rw [Set.ncard_coe_finset, ht] at key
  exact key

/-- The set of cells is finite, so the bound also holds for its `ℕ∞`-valued cardinality. -/
theorem encard_range_cellKey_le (Δ : Finset ℝ) :
    (Set.range (cellKey Δ)).encard ≤ 2 * Δ.card + 1 := by
  have hfin : (Set.range (cellKey Δ)).Finite := by
    refine Set.Finite.subset (Δ.powerset ×ˢ (univ : Finset Bool)).finite_toSet ?_
    rintro _ ⟨d, rfl⟩
    simp only [cellKey, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset,
      Finset.coe_univ, Set.mem_univ, and_true]
    exact Finset.filter_subset _ _
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast ncard_range_cellKey_le Δ

theorem card_deltaSet_le (G : Finset (Fin k)) (w : Fin k → ℝ) (h : ℕ) (hG : 2 ≤ G.card)
    (hh : 1 ≤ h) : 2 * (deltaSet G w h).card + 1 ≤ 3 * G.card ^ (2 * h) := by
  set P := (((univ : Finset (Finset (Fin k))) ×ˢ (univ : Finset (Finset (Fin k)))).filter
    fun ω => IsMove h ω.1 ω.2 ∧ ω.1 ∪ ω.2 ⊆ G) with hP
  have hsub : P ⊆ (G.powersetCard h).offDiag := by
    intro ω hω
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hω
    obtain ⟨⟨hI, hJ, hIJ⟩, hG'⟩ := hω
    simp only [Finset.mem_offDiag, Finset.mem_powersetCard]
    refine ⟨⟨fun i hi => hG' (Finset.mem_union_left _ hi), hI⟩,
      ⟨fun j hj => hG' (Finset.mem_union_right _ hj), hJ⟩, fun heq => ?_⟩
    obtain ⟨i, hi⟩ : ω.1.Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.disjoint_left.mp hIJ hi (heq ▸ hi)
  have h1 : (deltaSet G w h).card ≤ P.card + 1 := by
    unfold deltaSet
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)
  have h2 := Finset.card_le_card hsub
  rw [Finset.offDiag_card, Finset.card_powersetCard] at h2
  set C := G.card.choose h
  have hC : C ≤ G.card ^ h := Nat.choose_le_pow _ _
  have hCC : C * C ≤ G.card ^ (2 * h) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul hC hC
  have hg1 : 1 ≤ G.card ^ (2 * h) := Nat.one_le_pow _ _ (by omega)
  rcases Nat.eq_zero_or_pos C with h0 | hpos
  · have hP0 : P.card ≤ 0 := by
      have h3 := h2
      rw [h0] at h3
      exact h3
    omega
  · have hle : C ≤ C * C := Nat.le_mul_of_pos_left C hpos
    have : C * C - C + C = C * C := Nat.sub_add_cancel hle
    omega

theorem tp_def_jumps_holds : tp_def_jumps := by
  intro k h G w hG hh
  refine ⟨encard_range_cellKey_le _, card_deltaSet_le G w h hG hh, ?_⟩
  intro d d' hdd I J hmove hIJG
  have hf : ((deltaSet G w h).filter fun δ => d ≤ δ) = (deltaSet G w h).filter fun δ => d' ≤ δ :=
    congrArg Prod.fst hdd
  have hmem : ∀ δ ∈ deltaSet G w h, (d ≤ δ ↔ d' ≤ δ) := by
    intro δ hδ
    have := congrArg (fun S => δ ∈ S) hf
    simp only [Finset.mem_filter, eq_iff_iff] at this
    exact ⟨fun h1 => (this.mp ⟨hδ, h1⟩).2, fun h1 => (this.mpr ⟨hδ, h1⟩).2⟩
  have h0 : (0 : ℝ) ∈ deltaSet G w h := Finset.mem_insert_self _ _
  have hδ : delta w I J ∈ deltaSet G w h := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(I, J), ?_, rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hmove, hIJG⟩
  unfold jumpT
  rw [if_congr (hmem _ hδ) rfl rfl, if_congr (hmem _ h0) rfl rfl]

/-! ## Lemma 7.38 and Theorem 7.63 -/

theorem fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

theorem IPq_iff_cast {q : ℕ} (x y : BVec k) : IPq q x y ↔ ((ip x y : ℕ) : ZMod q) = 0 := by
  unfold IPq
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- At level `1` (and `q ≥ 3`), `IP_q` is false, and the swap `x^{ij}` is at level `0` exactly
when `y_i = 0` and `y_j = 1`. -/
theorem level_one_swap {q : ℕ} (hq : 3 ≤ q) {x y : BVec k} (h1 : OnLevel q 1 x y) {i j : Fin k}
    (hi : x i = 0) (hj : x j = 1) :
    ¬ IPq q x y ∧ (IPq q (bswap x i j) y ↔ (y i = 0 ∧ y j = 1)) := by
  have hne : ∀ n : ℕ, 0 < n → n < q → ((n : ℕ) : ZMod q) ≠ 0 := by
    intro n hn hnq h
    have := Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n q).mp h)
    omega
  have hne1 : (1 : ZMod q) ≠ 0 := by exact_mod_cast hne 1 one_pos (by omega)
  have hne2 : (2 : ZMod q) ≠ 0 := by exact_mod_cast hne 2 two_pos (by omega)
  unfold OnLevel at h1
  have hip := DT.ip_bswap (y := y) hi hj
  have hc : ((ip (bswap x i j) y : ℕ) : ZMod q) + ((y j : ℕ) : ZMod q) =
      1 + ((y i : ℕ) : ZMod q) := by
    rw [← h1, ← Nat.cast_add, ← Nat.cast_add, hip]
  refine ⟨fun h => hne1 (h1 ▸ (IPq_iff_cast x y).mp h), ?_⟩
  rw [IPq_iff_cast]
  rcases fin2_cases (y i) with hyi | hyi <;> rcases fin2_cases (y j) with hyj | hyj <;>
    rw [hyi, hyj] at hc <;>
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] at hc
  · rw [hc]
    simp [hyj, hne1]
  · have : ((ip (bswap x i j) y : ℕ) : ZMod q) = 0 := by
      have := congrArg (· - 1) hc
      simpa using this
    simp [this, hyi, hyj]
  · rw [hc, one_add_one_eq_two]
    exact iff_of_false hne2 fun h => absurd (hyi.symm.trans h.1) (by decide)
  · have : ((ip (bswap x i j) y : ℕ) : ZMod q) = 1 := by
      have := congrArg (· - 1) hc
      simpa using this
    simp [this, hyi, hne1]

theorem tp_lem_m2_holds : tp_lem_m2 := by
  intro q k N hq S a g x y h1 hagree i i' hi hi'
  obtain ⟨hn, hsw⟩ := level_one_swap hq h1 hi hi'
  have e1 : ∀ (P P' : Prop) [Decidable P] [Decidable P'], ∀ b c : Fin 2, ¬ P →
      (P' ↔ (b = 0 ∧ c = 1)) →
      (if P' then (1 : ZMod 2) else 0) - (if P then 1 else 0) = (1 + zb b) * zb c := by
    intro P P' _ _ b c hP hP'
    rw [if_neg hP]
    fin_cases b <;> fin_cases c <;> simp_all [zb] <;> decide
  have e2 : ∀ (P P' : Prop) [Decidable P] [Decidable P'], ∀ b c : Fin 2, P →
      (P' ↔ ¬ (b = 0 ∧ c = 1)) →
      (if P' then (1 : ZMod 2) else 0) - (if P then 1 else 0) = (1 + zb b) * zb c := by
    intro P P' _ _ b c hP hP'
    rw [if_pos hP]
    fin_cases b <;> fin_cases c <;> simp_all [zb] <;> decide
  rcases hagree with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
  · exact e1 _ _ _ _ (fun h => hn (hx.mp h)) ((hx' i i' hi hi').trans hsw)
  · exact e2 _ _ _ _ (hx.mpr hn) ((hx' i i' hi hi').trans (not_congr hsw))

theorem nc_thm_M2_holds : nc_thm_M2 := by
  intro q k N g α x y hC hsw
  refine ⟨fun hq h1 i j hi hj => ?_, fun hq h0 i j hi hj => ?_⟩
  · obtain ⟨hn, hs⟩ := level_one_swap hq h1 hi hj
    have key : ∀ u v α : ZMod 2, ∀ b c : Fin 2, ¬ v = α → (u = α ↔ (b = 0 ∧ c = 1)) →
        u - v = (1 + zb b) * zb c := by decide
    exact key _ _ α _ _ (fun h => hn (hC.mp h)) ((hsw i j hi hj).trans hs)
  · have hIP : IPq q x y := (IPq_iff_cast x y).mpr h0
    have hs := DT.IPq_bswap_iff hq hi hj hIP
    have key : ∀ u v α : ZMod 2, ∀ b c : Fin 2, v = α → (u = α ↔ b = c) →
        u - v = zb b + zb c := by decide
    exact key _ _ α _ _ (hC.mpr hIP) ((hsw i j hi hj).trans hs)

end FrameBasic

end EpRigidity
