import EpRigidity.Proofs.V3.LemTest
import EpRigidity.Proofs.V3.SmallOrder
import EpRigidity.Proofs.V3.FeedbackFacts

/-!
# Theorem 5.4 (nondegenerate Kronecker products in unbounded depth)

* `large_order_contra`: F §3.4 for `⊕ⱼ ⊗ᵢ M_{φⱼᵢ}` over an algebraically closed field: time expansion
  (F Lemma 3.3), transposition and the adjoined identity (`texMap_budget`), the row quotient
  (F Lemma 3.2), the count of blocks that keep rank, Lemma 5.3, and the budget comparison.
* `V3_nondeg_holds`: normalization of the factors, the small orders (`smallOrder`), and base change to
  the algebraic closure for the large orders.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity

section Large

variable {kk : Type} [Field kk] [IsAlgClosed kk]

set_option maxHeartbeats 1000000 in
/-- **F §3.4, large orders.** -/
theorem large_order_contra (F : ListFamily kk) (hL32 : BB_F_L32 F) {N₀ : ℕ}
    (hlt : ∀ (m : ℕ) (φ : Fin m → kk), (∀ i, φ i ≠ 0 ∧ φ i ≠ 1) → N₀ ≤ 2 ^ m →
      ∀ Q : Matrix (BVec m) (BVec m) kk, (1 - (2 : ℝ) ^ (-100 : ℤ)) * 2 ^ m ≤ (Q.rank : ℝ) →
        (1.8 : ℝ) * 2 ^ m ≤ F.Vminus (3 / Real.sqrt m)
          (Q * Matrix.fromCols (1 : Matrix (BVec m) (BVec m) kk) (kronProd fun i => matM kk (φ i))))
    (hL33 : BB_F_L33) {J k : ℕ} (hJ : 1 ≤ J) (hk : 1 ≤ k) (hkN : N₀ ≤ 2 ^ k)
    (hkb : (1 + (⌈Real.sqrt k / 8⌉₊ : ℝ) * 2 ^ (⌈Real.sqrt k / 8⌉₊ - 1) +
      (2 : ℝ) ^ (Real.sqrt k / 8)) ^ (Num.Lm k / triSemi (Num.Lm k)) < 1.79)
    (φ : Fin J → Fin k → kk) (hφ : ∀ j i, φ j i ≠ 0 ∧ φ j i ≠ 1) {s ρB ρZ : ℕ}
    (hs : (s : ℝ) ≤ (2 : ℝ) ^ (-100 : ℤ) * (⌈Real.sqrt k / 8⌉₊ * (J * 2 ^ k)) / 400)
    (hρB : (ρB : ℝ) ≤ (2 : ℝ) ^ (-100 : ℤ) * (J * 2 ^ k) / 400)
    (hρZ : (ρZ : ℝ) ≤ (J * 2 ^ k) * (2 : ℝ) ^ (Real.sqrt k / 8))
    (hT : Matrix.blockDiagonal (fun j => kronProd fun i => matM kk (φ j i)) ∈
      matZariskiClosure (budgetSet (K := kk) (ι := BVec k × Fin J) s ρB ρZ)) : False := by
  classical
  set ε : ℝ := (2 : ℝ) ^ (-100 : ℤ) with hεdef
  have hε0 : 0 < ε := by positivity
  set N : ℝ := 2 ^ k with hNdef
  have hN0 : 0 < N := by positivity
  set d := ⌈Real.sqrt k / 8⌉₊ with hd
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [hd] at h0
    have := Nat.ceil_eq_zero.mp h0
    have : 0 < Real.sqrt k / 8 := by positivity
    linarith)
  set t₀ := d * 2 ^ (d - 1) with ht₀
  -- time expansion, transposition, identity columns
  have hTex := texMap_budget d t₀ (fun M hM => hL33 kk s _ M hM d hd1) hT
  set W : Fin J → Matrix (BVec k) (BVec k) kk := fun j => kronProd fun i => matM kk (φ j i)
  have hW : ∀ j, (W j)ᵀ = W j := fun j => (II_3_gram_holds kk k (φ j) (hφ j)).1
  have hblk := texMap_blockDiag W hW d
  set r := s + d * ρB with hr
  set t := d * Fintype.card (BVec k × Fin J) * (1 + t₀) + d * ρZ with ht
  have hmem : (Matrix.blockDiagonal' fun i : Fin d × Fin J =>
      Matrix.fromCols (1 : Matrix (BVec k) (BVec k) kk) (W i.2)) ∈
      matZariskiClosure (RankSparse r t) := by
    rw [hblk]
    have := mapsTo_matZariskiClosure (isPolyMap_id.submatrix (texRowEquiv (J := J) (k := k) d)
      (texColEquiv d)) _ hTex
    refine matZariskiClosure_mono ?_ this
    rintro _ ⟨X, hX, rfl⟩
    exact RankSparse.submatrix hX _ _
  -- sizes
  have hcardS : Fintype.card (Σ _ : Fin d × Fin J, BVec k) = d * J * 2 ^ k := by
    rw [Fintype.card_sigma]; simp [card_BVec, Finset.card_univ]
  have hdk : Real.sqrt k / 8 ≤ d := Nat.le_ceil _
  have hhd : (d : ℝ) * (J * N) = (Fintype.card (Σ _ : Fin d × Fin J, BVec k) : ℝ) := by
    rw [hcardS]; push_cast; ring
  have hrle : (r : ℝ) ≤ ε * (d * (J * N)) / 200 := by
    have h1 : (d : ℝ) * ρB ≤ d * (ε * (J * N) / 400) := by
      exact mul_le_mul_of_nonneg_left hρB (by positivity)
    rw [hr]; push_cast
    nlinarith
  have hrlt : r < Fintype.card (Σ _ : Fin d × Fin J, BVec k) := by
    have hpos : (0 : ℝ) < d * (J * N) := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      positivity
    have : ε * (d * (J * N)) / 200 < d * (J * N) := by
      have : ε < 1 := by rw [hεdef]; norm_num
      nlinarith
    have := lt_of_le_of_lt hrle this
    rw [hhd] at this
    exact_mod_cast this
  -- the row quotient
  obtain ⟨Q, hQsum, hQV⟩ := hL32 k hk (Fin d × Fin J) (fun _ => BVec k) (fun _ => BVec k ⊕ BVec k)
    (fun i => Matrix.fromCols (1 : Matrix (BVec k) (BVec k) kk) (W i.2)) r t hrlt hmem
  -- count the blocks that keep rank
  have hqle : ∀ i, (Q i).rank ≤ 2 ^ k := fun i => by
    have := Matrix.rank_le_card_width (Q i); rwa [card_BVec] at this
  have hsum' : ∑ i, (2 ^ k - (Q i).rank) ≤ r := by
    have := hQsum; simp only [card_BVec] at this; exact this
  have hbad := card_bad_mul_le (2 ^ k) (fun i => (Q i).rank) hqle ε r hsum'
  set bad := Finset.univ.filter fun i : Fin d × Fin J => ((Q i).rank : ℝ) < (1 - ε) * (2 ^ k : ℕ)
  have hbad' : (bad.card : ℝ) ≤ d * J / 200 := by
    have h1 : (bad.card : ℝ) * (ε * N) ≤ ε * (d * (J * N)) / 200 := by
      have := le_trans hbad hrle; push_cast at this ⊢; linarith
    have hεN : 0 < ε * N := by positivity
    rw [show ε * (d * (J * N)) / 200 = (d * J / 200) * (ε * N) by ring] at h1
    exact le_of_mul_le_mul_right h1 hεN
  -- lower bound for the list values
  have hgood : ∀ i, i ∉ bad → (1.8 : ℝ) * N ≤
      F.Vminus (3 / Real.sqrt k) (Q i * Matrix.fromCols (1 : Matrix (BVec k) (BVec k) kk) (W i.2)) := by
    intro i hi
    have hrank : (1 - ε) * 2 ^ k ≤ ((Q i).rank : ℝ) := by
      by_contra h
      apply hi
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      push_cast
      linarith
    exact hlt k (φ i.2) (hφ i.2) hkN (Q i) hrank
  have hlower : (1.8 : ℝ) * N * ((d * J : ℕ) - bad.card) ≤
      ∑ i, F.Vminus (3 / Real.sqrt k) (Q i * Matrix.fromCols (1 : Matrix (BVec k) (BVec k) kk) (W i.2)) := by
    rw [← Finset.sum_compl_add_sum bad]
    have h1 : (1.8 : ℝ) * N * (badᶜ.card : ℝ) ≤
        ∑ i ∈ badᶜ, F.Vminus (3 / Real.sqrt k) (Q i * Matrix.fromCols (1 : Matrix (BVec k) (BVec k) kk) (W i.2)) := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => hgood i (Finset.mem_compl.mp hi)
    have h2 : 0 ≤ ∑ i ∈ bad, F.Vminus (3 / Real.sqrt k) (Q i * Matrix.fromCols (1 : Matrix (BVec k) (BVec k) kk) (W i.2)) :=
      Finset.sum_nonneg fun i _ => (F.triL _).nonneg _
    have h3 : (badᶜ.card : ℝ) = (d * J : ℕ) - bad.card := by
      rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_sub (by
          have := Finset.card_le_univ bad
          rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this)]
    rw [h3] at h1
    linarith
  -- upper bound from the row quotient
  have hLm : (3 / Real.sqrt k : ℝ) = Num.Lm k := rfl
  have hp0 : 0 ≤ Num.Lm k / triSemi (Num.Lm k) :=
    div_nonneg (Num.Lm_pos hk).le (Num.triSemi_pos (Num.Lm_pos hk).le).le
  have hratio : (t : ℝ) / (d * J * 2 ^ k : ℕ) ≤ 1 + (d : ℝ) * 2 ^ (d - 1) + 2 ^ (Real.sqrt k / 8) := by
    have hpos : (0 : ℝ) < (d * J * 2 ^ k : ℕ) := by
      have : 1 ≤ d * J * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    rw [div_le_iff₀ hpos, ht]
    rw [Fintype.card_prod, card_BVec, Fintype.card_fin]
    push_cast
    have : (d : ℝ) * ρZ ≤ d * ((J * 2 ^ k) * 2 ^ (Real.sqrt k / 8)) :=
      mul_le_mul_of_nonneg_left hρZ (by positivity)
    rw [ht₀]; push_cast
    nlinarith
  have hupper : ∑ i, F.Vminus (3 / Real.sqrt k) (Q i * Matrix.fromCols (1 : Matrix (BVec k) (BVec k) kk) (W i.2)) <
      1.79 * (d * (J * N)) := by
    refine lt_of_le_of_lt hQV ?_
    rw [hcardS, hLm]
    have hbase : 0 ≤ (t : ℝ) / (d * J * 2 ^ k : ℕ) := by positivity
    have := Real.rpow_le_rpow hbase hratio hp0
    have hlt' := lt_of_le_of_lt this hkb
    have hpos : (0 : ℝ) < (d * J * 2 ^ k : ℕ) := by
      have : 1 ≤ d * J * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    calc ((d * J * 2 ^ k : ℕ) : ℝ) * ((t : ℝ) / (d * J * 2 ^ k : ℕ)) ^
          (Num.Lm k / triSemi (Num.Lm k)) < (d * J * 2 ^ k : ℕ) * 1.79 :=
          mul_lt_mul_of_pos_left hlt' hpos
      _ = 1.79 * (d * (J * N)) := by push_cast; ring
  -- the contradiction
  have hdJ : (1 : ℝ) ≤ d * J := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith
  have : (1.8 : ℝ) * N * ((d * J : ℕ) - bad.card) < 1.79 * (d * (J * N)) :=
    lt_of_le_of_lt hlower hupper
  push_cast at this
  nlinarith

end Large

section Main

theorem matM_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (φ : K) :
    (matM K φ).map f = matM L (f φ) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [matM]

theorem blockDiag_kron_map {K L : Type*} [Field K] [Field L] (f : K →+* L) {J k : ℕ}
    (φ : Fin J → Fin k → K) :
    (Matrix.blockDiagonal fun j => kronProd fun i => matM K (φ j i)).map f =
      Matrix.blockDiagonal fun j => kronProd fun i => matM L (f (φ j i)) := by
  rw [Matrix.blockDiagonal_map _ _ (map_zero f)]
  congr 1
  funext j
  rw [kronProd_map]
  congr 1
  funext i
  exact matM_map f _

set_option maxHeartbeats 1000000 in
/-- **Theorem 5.4 holds.** -/
theorem V3_nondeg_holds : V3_nondeg := by
  classical
  intro hLP hL33
  obtain ⟨N₀, hN₀⟩ := V3_lemTest_holds
  obtain ⟨m₂, hm₂⟩ := Num.budget_eventually
  set m₀ : ℕ := max N₀ (max m₂ 1) with hm₀
  have hm₀1 : 1 ≤ m₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  set ε : ℝ := (2 : ℝ) ^ (-100 : ℤ) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 12 := by rw [hεdef]; norm_num
  set β₀ : ℝ := ε / 400 with hβ₀
  have hβ0 : 0 < β₀ := by positivity
  have hβ12 : β₀ < 1 / 12 := by rw [hβ₀]; linarith
  set η₀ : ℝ := min 1 ((1 / 12 - β₀) / (2 : ℝ) ^ (Real.sqrt m₀ / 8)) with hη₀
  have hη0 : 0 < η₀ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hsm₀ : 0 < Real.sqrt m₀ := Real.sqrt_pos.mpr (by exact_mod_cast hm₀1)
  set c₀ : ℝ := min (ε / 3200) (1 / (12 * Real.sqrt m₀)) with hc₀
  have hc0 : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨c₀, β₀, η₀, hc0, hβ0, hη0, fun K _ J k hJ hk A hA => ?_⟩
  set h : ℝ := J * 2 ^ k with hh
  have hh0 : 0 < h := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  -- the robust clause
  have hrob : ∀ s : ℕ, Matrix.blockDiagonal (fun j => kronProd (A j)) ∈ matZariskiClosure
      (robustSet K (BVec k × Fin J) s (β₀ * h) (η₀ * h * (2 : ℝ) ^ (Real.sqrt k / 8))) →
      c₀ * h * Real.sqrt k ≤ s := by
    intro s hT
    by_contra hlt
    push Not at hlt
    -- normalize the factors
    obtain ⟨u, w, hu, hw, hTn⟩ := blockDiag_normal A hA
    set φ' : Fin J → Fin k → K := fun j i => phiOf (A j i) with hφ'def
    have hφ' : ∀ j i, φ' j i ≠ 0 ∧ φ' j i ≠ 1 := fun j i => nondeg_phi (A j i) (hA j i)
    set T' := Matrix.blockDiagonal fun j => kronProd fun i => matM K (φ' j i) with hT'def
    have hT'eq : T' = Matrix.diagonal (fun p => (u p)⁻¹) *
        Matrix.blockDiagonal (fun j => kronProd (A j)) * Matrix.diagonal (fun p => (w p)⁻¹) := by
      rw [hTn]
      simp only [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have h1 : (fun p => (u p)⁻¹ * u p) = fun _ => (1 : K) := funext fun p => inv_mul_cancel₀ (hu p)
      have h2 : (fun p => w p * (w p)⁻¹) = fun _ => (1 : K) := funext fun p => mul_inv_cancel₀ (hw p)
      rw [h1, h2, Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_one]
    have hT' : T' ∈ matZariskiClosure
        (robustSet K (BVec k × Fin J) s (β₀ * h) (η₀ * h * (2 : ℝ) ^ (Real.sqrt k / 8))) := by
      rw [hT'eq]; exact diagonal_mul_mem_closure hT _ _
    set ρB := ⌊β₀ * h⌋₊ with hρBdef
    set ρZ := ⌊η₀ * h * (2 : ℝ) ^ (Real.sqrt k / 8)⌋₊ with hρZdef
    have hρB : (ρB : ℝ) ≤ β₀ * h := Nat.floor_le (by positivity)
    have hρZ : (ρZ : ℝ) ≤ η₀ * h * (2 : ℝ) ^ (Real.sqrt k / 8) := Nat.floor_le (by positivity)
    have hη1 : η₀ ≤ 1 := min_le_left _ _
    by_cases hkm : k < m₀
    · -- small orders
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hT'b : T' ∈ matZariskiClosure (budgetSet (K := K) (ι := BVec (k' + 1) × Fin J) s ρB ρZ) :=
        matZariskiClosure_mono robustSet_subset_budgetSet hT'
      refine smallOrder φ' (fun j i => (hφ' j i).2) ?_ hT'b
      have hsk : Real.sqrt (k' + 1 : ℕ) ≤ Real.sqrt m₀ :=
        Real.sqrt_le_sqrt (by exact_mod_cast hkm.le)
      have hs12 : (s : ℝ) < h / 12 := by
        have h1 : c₀ ≤ 1 / (12 * Real.sqrt m₀) := min_le_right _ _
        have h2 : c₀ * h * Real.sqrt (k' + 1 : ℕ) ≤ 1 / (12 * Real.sqrt m₀) * h * Real.sqrt m₀ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hh0.le) hsk (Real.sqrt_nonneg _)
            (by positivity)
        have h3 : 1 / (12 * Real.sqrt m₀) * h * Real.sqrt m₀ = h / 12 := by
          field_simp
        push_cast at hlt h2
        linarith
      have hZ12 : (ρZ : ℝ) ≤ (1 / 12 - β₀) * h := by
        have h1 : η₀ ≤ (1 / 12 - β₀) / (2 : ℝ) ^ (Real.sqrt m₀ / 8) := min_le_right _ _
        have h2 : (2 : ℝ) ^ (Real.sqrt (k' + 1 : ℕ) / 8) ≤ (2 : ℝ) ^ (Real.sqrt m₀ / 8) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h3 : η₀ * (2 : ℝ) ^ (Real.sqrt (k' + 1 : ℕ) / 8) ≤ 1 / 12 - β₀ := by
          calc η₀ * (2 : ℝ) ^ (Real.sqrt (k' + 1 : ℕ) / 8)
              ≤ (1 / 12 - β₀) / (2 : ℝ) ^ (Real.sqrt m₀ / 8) * (2 : ℝ) ^ (Real.sqrt m₀ / 8) :=
                mul_le_mul h1 h2 (by positivity) (by
                  have : 0 ≤ 1 / 12 - β₀ := by linarith
                  positivity)
            _ = 1 / 12 - β₀ := by field_simp
        have : η₀ * h * (2 : ℝ) ^ (Real.sqrt (k' + 1 : ℕ) / 8) ≤ (1 / 12 - β₀) * h := by
          nlinarith
        exact le_trans hρZ this
      have hfinal : (2 * (s + ρB + ρZ) : ℝ) < 2 ^ k' * J := by
        have e0 : h = 2 * (2 ^ k' * J) := by rw [hh]; push_cast; ring
        have hsum : (s : ℝ) + (ρB + ρZ) < h / 12 + (β₀ * h + (1 / 12 - β₀) * h) :=
          add_lt_add_of_lt_of_le hs12 (add_le_add hρB hZ12)
        have e2 : h / 12 + (β₀ * h + (1 / 12 - β₀) * h) = h / 6 := by ring
        rw [e2] at hsum
        have hX : (0 : ℝ) < 2 ^ k' * J := by
          have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
          positivity
        calc (2 * (s + ρB + ρZ) : ℝ) = 2 * ((s : ℝ) + (ρB + ρZ)) := by ring
          _ < 2 * (h / 6) := by linarith
          _ = (2 / 3) * (2 ^ k' * J) := by rw [e0]; ring
          _ < 2 ^ k' * J := by linarith
      exact_mod_cast hfinal
    · -- large orders: pass to the algebraic closure
      push Not at hkm
      set kk := AlgebraicClosure K
      have hT'' := map_mem_closure_robustSet (L := kk) hT'
      rw [hT'def, blockDiag_kron_map] at hT''
      have hT''b := matZariskiClosure_mono robustSet_subset_budgetSet hT''
      obtain ⟨F, hR, hP, hL32⟩ := hLP kk
      have hlt' := hN₀ kk F hR hP
      have hkN : N₀ ≤ 2 ^ k := by
        have h1 : N₀ ≤ k := le_trans (le_max_left _ _) hkm
        exact le_trans h1 (Nat.lt_two_pow_self).le
      have hkb := hm₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hkm)
      have hd : Real.sqrt k / 8 ≤ (⌈Real.sqrt k / 8⌉₊ : ℝ) := Nat.le_ceil _
      refine large_order_contra F hL32 hlt' hL33 hJ hk hkN hkb
        (fun j i => algebraMap K kk (φ' j i)) (fun j i => ⟨?_, ?_⟩) ?_ ?_ ?_ hT''b
      · exact (map_ne_zero _).mpr (hφ' j i).1
      · intro h1
        apply (hφ' j i).2
        have : algebraMap K kk (φ' j i) = algebraMap K kk 1 := by rw [h1, map_one]
        exact (algebraMap K kk).injective this
      · -- `s ≤ ε d h / 400`
        have h1 : c₀ ≤ ε / 3200 := min_le_left _ _
        have h2 : (s : ℝ) < ε / 3200 * h * Real.sqrt k := by
          calc (s : ℝ) < c₀ * h * Real.sqrt k := hlt
            _ ≤ ε / 3200 * h * Real.sqrt k :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hh0.le) (Real.sqrt_nonneg _)
        have h3 : ε / 3200 * h * Real.sqrt k ≤ ε * (⌈Real.sqrt k / 8⌉₊ * (J * 2 ^ k)) / 400 := by
          rw [← hh]
          have : ε / 3200 * h * Real.sqrt k = ε * (Real.sqrt k / 8 * h) / 400 := by ring
          rw [this]
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hh0.le) hε0.le
        linarith
      · have : β₀ * h = ε * (J * 2 ^ k) / 400 := by rw [hβ₀, hh]; ring
        rw [← this]; exact hρB
      · rw [← hh]
        have : η₀ * h * (2 : ℝ) ^ (Real.sqrt k / 8) ≤ h * (2 : ℝ) ^ (Real.sqrt k / 8) := by
          have : 0 < (2 : ℝ) ^ (Real.sqrt k / 8) := by positivity
          nlinarith
        linarith
  refine ⟨fun s hT => hrob s hT, fun s hs => hrob s ?_⟩
  -- a circuit gives a system with zero corrections
  obtain ⟨C, hwf, hsz, hC⟩ := hs
  refine subset_matZariskiClosure _ ⟨Matrix.blockDiagonal fun j => kronProd (A j), 0, 0, by simp,
    ?_, by simp [Matrix.rank_zero]; positivity, ?_⟩
  · rw [← hC]; exact C.matrix_mem_CsSet hwf hsz
  · have : nnz (0 : Matrix (BVec k × Fin J) (BVec k × Fin J) K) = 0 := by
      rw [nnz_eq_card]; simp
    rw [this]; push_cast; positivity

end Main

end EpRigidity
