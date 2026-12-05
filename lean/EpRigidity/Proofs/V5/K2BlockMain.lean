import EpRigidity.Proofs.V5.K2BlockWindow
import EpRigidity.Proofs.V5.K2BlockContra

/-!
# Block sums of `2 × 2` cores

`unb_prop_K2block_holds`: let `B` be, up to a common reordering of rows and columns,
`(⊕_{c < r} B_c) ⊕ diag(a)` with `r ≥ 1` cores `B_c` of size `2 × 2` with nonzero entries and nonzero
determinant and `a_z ≠ 0`. If `k ≥ 2451 q²`, `2k/q ≥ K₀` and `B^{⊗k}` lies in the closure of
`C_s(q^k)`, then `s ≥ (2^{−100}·0.72/1600)·√(2/q)·q^k·√k`.

Proof. Put `p = 2r/q`, `j₀ = kp` and `J* = ⌊j₀ + √k⌋`. Restrict `B^{⊗k}` to the points whose block
type has level in the window `|j − j₀| ≤ √k` (restriction preserves closures of `C_s`). By the batch
decomposition the restriction is a direct sum of blocks `α_σ ⊗_l B_{c(l)}`, of total size
`h ≥ (3/4) q^k` by Chebyshev's inequality, and all levels lie in `[0.98 J*, J*]` because
`j₀ ≥ 2k/q ≥ 99√k`. Rescale the blocks to `⊗_l M_{φ_l}`, pass to the algebraic closure, and apply
the budget comparison at the height `3/√J*`: it gives `s > ε d h/200` with `ε = 2^{−100}` and
`d = ⌈√J*/8⌉ ≥ √(2k/q)/8`, which is the bound.
-/

open Matrix

namespace EpRigidity

namespace K2Block

section Window

variable {r q₀ : ℕ}

/-- The window of levels `|lev σ − kp| ≤ √k`. -/
def inWin (k : ℕ) (p : ℝ) (σ : Fin k → Fin r ⊕ Fin q₀) : Prop :=
  |(lev σ : ℝ) - k * p| ≤ Real.sqrt k

noncomputable instance instDecidablePredInWin (k : ℕ) (p : ℝ) :
    DecidablePred (inWin (r := r) (q₀ := q₀) k p) :=
  fun _ => Classical.dec _

/-- The points of the window number at least `(3/4) q^k`. -/
theorem card_window {k : ℕ} (p : ℝ) (hp : p * (2 * r + q₀) = 2 * r) (hk : 1 ≤ k) :
    (3 / 4 : ℝ) * (2 * r + q₀) ^ k ≤
      Fintype.card (Σ σ : {σ // inWin (r := r) (q₀ := q₀) k p σ}, BVec (lev σ.1)) := by
  rw [card_points]
  refine le_trans (window_mass p hp hk) (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
  exact if_congr Iff.rfl rfl rfl

end Window

/-- **The window arithmetic.** For `k ≥ 2451 q²`, `r ≥ 1`, `p = 2r/q` and `J = ⌊kp + √k⌋`:
`2k/q ≤ kp ≤ J`, and every level `j` with `|j − kp| ≤ √k` lies in `[0.98 J, J]`. -/
theorem window_facts {q r k : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) (hk : 2451 * q ^ 2 ≤ k) {p : ℝ}
    (hp : p = 2 * r / q) {J : ℕ} (hJ : J = ⌊(k : ℝ) * p + Real.sqrt k⌋₊) :
    2 * (k : ℝ) / q ≤ k * p ∧ k * p ≤ J ∧
      ∀ j : ℕ, |(j : ℝ) - k * p| ≤ Real.sqrt k → (0.98 : ℝ) * J ≤ j ∧ j ≤ J := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hkR : (2451 : ℝ) * q ^ 2 ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by nlinarith
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set t := Real.sqrt k with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : t * t = k := Real.mul_self_sqrt (by linarith)
  have ht1 : 1 ≤ t := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hkp : (k : ℝ) * p = 2 * r * k / q := by rw [hp]; ring
  have hA : 2 * (k : ℝ) / q ≤ k * p := by
    rw [hkp]
    apply div_le_div_of_nonneg_right _ hqpos.le
    nlinarith
  have htq : 49.5 * (q : ℝ) ≤ t := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hB : 99 * t ≤ k * p := by
    refine le_trans ?_ hA
    rw [le_div_iff₀ hqpos]
    nlinarith
  have hfl : (J : ℝ) ≤ k * p + t := by
    rw [hJ]; exact Nat.floor_le (by nlinarith)
  have hfl2 : k * p + t < (J : ℝ) + 1 := by
    rw [hJ]; exact Nat.lt_floor_add_one _
  refine ⟨hA, by linarith, fun j hj => ⟨?_, ?_⟩⟩
  · have := (abs_le.mp hj).1
    nlinarith
  · have := (abs_le.mp hj).2
    have hle : (j : ℝ) ≤ k * p + t := by linarith
    rw [hJ]
    exact Nat.le_floor hle

theorem matM_map' {K L : Type*} [Field K] [Field L] (f : K →+* L) (φ : K) :
    (matM K φ).map f = matM L (f φ) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [matM]

end K2Block

open K2Block in
set_option maxHeartbeats 1000000 in
/-- **The proposition on block sums of `2 × 2` cores holds.** -/
theorem unb_prop_K2block_holds : unb_prop_K2block := by
  intro hLP hL33
  obtain ⟨K₁, hK₁⟩ := lemTest_common
  obtain ⟨m₂, hm₂⟩ := Num.budget_eventually
  refine ⟨((max K₁ (max m₂ 1) : ℕ) : ℝ), fun K _ q B hq hB k s hk hK₀ hmem => ?_⟩
  obtain ⟨r, core, a, e, hr1, hrq, hcore, ha, rfl⟩ := hB
  by_contra hlt
  push Not at hlt
  -- the numbers
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq₀R : ((q - 2 * r : ℕ) : ℝ) = q - 2 * r := by rw [Nat.cast_sub hrq]; push_cast; ring
  have hqR : (2 * r + (q - 2 * r : ℕ) : ℝ) = q := by rw [hq₀R]; ring
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 2 * r / q := ⟨_, rfl⟩
  have hp : p * (2 * r + (q - 2 * r : ℕ)) = 2 * r := by rw [hqR, hpdef]; field_simp
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hk
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌊(k : ℝ) * p + Real.sqrt k⌋₊ := ⟨_, rfl⟩
  obtain ⟨hA, hJ0, hW⟩ := window_facts hr1 hq hk hpdef hJdef
  have hJK : max K₁ (max m₂ 1) ≤ J := by
    have : ((max K₁ (max m₂ 1) : ℕ) : ℝ) ≤ J := by linarith
    exact_mod_cast this
  have hJ1 : 1 ≤ J := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hJK
  -- the window
  have hcard := card_window (r := r) (q₀ := q - 2 * r) p hp hk1
  rw [hqR] at hcard
  -- restriction to the window and the batch decomposition
  have h1 : (kronProdQ (fun _ : Fin k => Matrix.reindex e e (coreSum core a))).submatrix
      (embQ e (P := inWin k p)) (embQ e (P := inWin k p)) ∈
      matZariskiClosure (CsSet K s (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ},
        BVec (lev σ.1)) (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ}, BVec (lev σ.1))) :=
    closure_submatrix hmem _ (embQ_injective e _)
  rw [kron_embQ core a e (inWin k p)] at h1
  -- normalization of the blocks
  obtain ⟨u, w, hu, hw, hTn⟩ := blockDiag'_normal
    (fun σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ} => lev σ.1)
    (fun σ => factors core a σ.1) (fun σ l => factors_nondeg hcore a σ.1 l)
    (fun σ => alpha core a σ.1) (fun σ => alpha_ne_zero core ha σ.1)
  have hT' : Matrix.blockDiagonal'
      (fun σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ} =>
        kronProd fun l => matM K (phiOf (factors core a σ.1 l))) ∈
      matZariskiClosure (CsSet K s (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ},
        BVec (lev σ.1)) (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ}, BVec (lev σ.1))) := by
    have heq : Matrix.blockDiagonal'
        (fun σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ} =>
          kronProd fun l => matM K (phiOf (factors core a σ.1 l))) =
        Matrix.diagonal (fun x => (u x)⁻¹) *
          Matrix.blockDiagonal' (fun σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ} =>
            alpha core a σ.1 • kronProd (factors core a σ.1)) *
          Matrix.diagonal (fun x => (w x)⁻¹) := by
      rw [hTn]
      simp only [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have e1 : (fun x => (u x)⁻¹ * u x) = fun _ => (1 : K) :=
        funext fun x => inv_mul_cancel₀ (hu x)
      have e2 : (fun x => w x * (w x)⁻¹) = fun _ => (1 : K) :=
        funext fun x => mul_inv_cancel₀ (hw x)
      rw [e1, e2, Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_one]
    rw [heq]
    exact closure_diag_mul h1 _ _
  -- base change to the algebraic closure
  set kk := AlgebraicClosure K
  have hT'' := closure_map (L := kk) hT'
  rw [Matrix.blockDiagonal'_map _ _ (map_zero _)] at hT''
  have hmapeq : (fun σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ} =>
      (kronProd fun l => matM K (phiOf (factors core a σ.1 l))).map (algebraMap K kk)) =
      fun σ => kronProd fun l => matM kk (algebraMap K kk (phiOf (factors core a σ.1 l))) := by
    funext σ
    rw [kronProd_map]
    congr 1
    funext l
    exact matM_map' _ _
  rw [hmapeq] at hT''
  obtain ⟨F, hR, hPF, hL32⟩ := hLP kk
  -- the window is not empty
  have hne : Nonempty {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ} := by
    have h0 : 0 < Fintype.card (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ},
        BVec (lev σ.1)) := by
      have : (0 : ℝ) < Fintype.card (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ},
          BVec (lev σ.1)) := by
        have : (0 : ℝ) < (q : ℝ) ^ k := by positivity
        linarith
      exact_mod_cast this
    obtain ⟨⟨σ, _⟩⟩ := Fintype.card_pos_iff.mp h0
    exact ⟨σ⟩
  -- the size bound
  have hsb : (s : ℝ) ≤ (2 : ℝ) ^ (-100 : ℤ) * ((⌈Real.sqrt J / 8⌉₊ : ℝ) *
      Fintype.card (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ}, BVec (lev σ.1))) / 200 := by
    have hd : Real.sqrt J / 8 ≤ (⌈Real.sqrt J / 8⌉₊ : ℝ) := Nat.le_ceil _
    have hJR : 2 * (k : ℝ) / q ≤ J := le_trans hA hJ0
    have hsq : Real.sqrt (2 / q) * Real.sqrt k ≤ 8 * (⌈Real.sqrt J / 8⌉₊ : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have h2 : Real.sqrt (2 / q * k) ≤ Real.sqrt J :=
        Real.sqrt_le_sqrt (by rw [div_mul_eq_mul_div]; exact hJR)
      linarith
    have hhq : 0.72 * (q : ℝ) ^ k ≤ Fintype.card
        (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ}, BVec (lev σ.1)) := by
      have : (0 : ℝ) ≤ (q : ℝ) ^ k := by positivity
      linarith
    have hεeq : cK2block q = (2 : ℝ) ^ (-100 : ℤ) * 0.72 / 1600 * Real.sqrt (2 / q) := by
      unfold cK2block; norm_num
    have hc : cK2block q * (q : ℝ) ^ k * Real.sqrt k ≤ (2 : ℝ) ^ (-100 : ℤ) *
        ((⌈Real.sqrt J / 8⌉₊ : ℝ) * Fintype.card
          (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ}, BVec (lev σ.1))) / 200 := by
      rw [hεeq]
      calc (2 : ℝ) ^ (-100 : ℤ) * 0.72 / 1600 * Real.sqrt (2 / q) * (q : ℝ) ^ k * Real.sqrt k
          = (2 : ℝ) ^ (-100 : ℤ) / 1600 * (Real.sqrt (2 / q) * Real.sqrt k) *
              (0.72 * (q : ℝ) ^ k) := by ring
        _ ≤ (2 : ℝ) ^ (-100 : ℤ) / 1600 * (8 * (⌈Real.sqrt J / 8⌉₊ : ℝ)) *
              Fintype.card (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ},
                BVec (lev σ.1)) := by gcongr
        _ = (2 : ℝ) ^ (-100 : ℤ) * ((⌈Real.sqrt J / 8⌉₊ : ℝ) * Fintype.card
              (Σ σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ}, BVec (lev σ.1))) / 200 := by
            ring
    linarith
  -- the budget comparison
  refine block_contra F hL32 hL33 hJ1
    (fun j φ hφ h1 h2 Q hQ => hK₁ kk F hR hPF J j (le_trans (le_max_left _ _) hJK) h1 h2 φ hφ Q hQ)
    (hm₂ J (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hJK))
    (fun σ : {σ // inWin (r := r) (q₀ := q - 2 * r) k p σ} => lev σ.1) (fun σ => hW (lev σ.1) σ.2)
    (fun σ l => algebraMap K kk (phiOf (factors core a σ.1 l))) (fun σ l => ⟨?_, ?_⟩) hsb hT''
  · exact (map_ne_zero _).mpr (nondeg_phi _ (factors_nondeg hcore a σ.1 l)).1
  · intro h
    apply (nondeg_phi _ (factors_nondeg hcore a σ.1 l)).2
    have : algebraMap K kk (phiOf (factors core a σ.1 l)) = algebraMap K kk 1 := by
      rw [h, map_one]
    exact (algebraMap K kk).injective this

end EpRigidity
