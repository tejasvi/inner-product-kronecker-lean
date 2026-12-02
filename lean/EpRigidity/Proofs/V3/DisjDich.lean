import EpRigidity.Proofs.V3.Nondeg
import EpRigidity.Proofs.PaperIIProofs
import EpRigidity.Proofs.Disj
import EpRigidity.Proofs.V3.CircuitOps

/-!
# Theorems 5.5 and 5.7

* `unb_disj_bound`: with `c₀` from Theorem 5.4, every disjointness-type matrix needs
  `(c₀/2) N √(log N)` gates: over `K̄`, `M_φ^{⊗k} = Λ₁ P R_k Λ₂ R_k` for any `φ ∉ {0,1}`, so
  `C(M_φ^{⊗k}) ≤ 2 C(R_k) ≤ 2 C(M)`.
* `V3_disj_holds`, `V3_dich_holds`.
-/

open Matrix

namespace EpRigidity

theorem rank_two_iff_det_ne_zero {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    A.rank = 2 ↔ A.det ≠ 0 := by
  constructor
  · intro hr hdet
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hr' : Module.finrank K (LinearMap.range A.mulVecLin) = 2 := hr
    rw [hr', Module.finrank_fin_fun] at h
    have hker : Module.finrank K (LinearMap.ker A.mulVecLin) = 0 := by omega
    have : v ∈ LinearMap.ker A.mulVecLin := by simpa [Matrix.mulVecLin_apply] using hv
    rw [Submodule.finrank_eq_zero.mp hker] at this
    exact hv0 ((Submodule.mem_bot K).mp this)
  · intro hdet
    have := Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet))
    simpa using this

theorem det_eq_zero_of_rank_le_one {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (h : A.rank ≤ 1) : A.det = 0 :=
  det_eq_zero_of_rank_lt (by simp; omega)

/-- The `J = 1` case of the circuit clause of Theorem 5.4, for a Kronecker power. -/
theorem nondeg_kronPow_bound {c₀ β₀ η₀ : ℝ}
    (hnd : ∀ (K : Type) [Field K] (J k : ℕ), 1 ≤ J → 1 ≤ k →
      ∀ A : Fin J → Fin k → Matrix (Fin 2) (Fin 2) K, (∀ j i, Nondeg2 (A j i)) →
      (∀ s : ℕ,
        Matrix.blockDiagonal (fun j => kronProd (A j)) ∈ matZariskiClosure
          {X | ∃ M B Z : Matrix (BVec k × Fin J) (BVec k × Fin J) K,
            X = M + B + Z ∧ M ∈ CsSet K s (BVec k × Fin J) (BVec k × Fin J) ∧
            (B.rank : ℝ) ≤ β₀ * (J * 2 ^ k) ∧
            (nnz Z : ℝ) ≤ η₀ * (J * 2 ^ k) * (2 : ℝ) ^ (Real.sqrt k / 8)} →
        c₀ * (J * 2 ^ k) * Real.sqrt k ≤ s) ∧
      (∀ s : ℕ, HasBinCircuit K (Matrix.blockDiagonal fun j => kronProd (A j)) s →
        c₀ * (J * 2 ^ k) * Real.sqrt k ≤ s))
    (K : Type) [Field K] {k : ℕ} (hk : 1 ≤ k) (B : Fin k → Matrix (Fin 2) (Fin 2) K)
    (hB : ∀ i, Nondeg2 (B i)) {s : ℕ} (hs : HasBinCircuit K (kronProd B) s) :
    c₀ * 2 ^ k * Real.sqrt k ≤ s := by
  classical
  have hblk : HasBinCircuit K (Matrix.blockDiagonal fun _ : Fin 1 => kronProd B) s := by
    have := hs.reindex (fun p : BVec k × Fin 1 => p.1) (Equiv.prodUnique (BVec k) (Fin 1))
    convert this using 1
    ext ⟨x, j⟩ ⟨y, j'⟩
    have hj : j = j' := Subsingleton.elim _ _
    subst hj
    simp [Matrix.blockDiagonal_apply]
  have := (hnd K 1 k le_rfl hk (fun _ => B) (fun _ => hB)).2 s hblk
  simpa using this

/-- **Disjointness-type matrices**, with the constant `c₀/2`. -/
theorem unb_disj_bound (hLP : ListPricesHyp) (hL33 : BB_F_L33) : ∃ c₀ : ℝ, 0 < c₀ ∧
    (∀ (K : Type) [Field K] (k : ℕ), 1 ≤ k → ∀ B : Fin k → Matrix (Fin 2) (Fin 2) K,
      (∀ i, Nondeg2 (B i)) → ∀ s, HasBinCircuit K (kronProd B) s → c₀ * 2 ^ k * Real.sqrt k ≤ s) ∧
    (∀ (K : Type) [Field K] (k : ℕ) (M : Matrix (BVec k) (BVec k) K), IsDisjType K k M →
      ∀ s : ℕ, HasBinCircuit K M s → c₀ / 2 * 2 ^ k * Real.sqrt k ≤ s) := by
  classical
  obtain ⟨c₀, β₀, η₀, hc₀, -, -, hnd⟩ := V3_nondeg_holds hLP hL33
  refine ⟨c₀, hc₀, fun K _ k hk B hB s hs => nondeg_kronPow_bound hnd K hk B hB hs,
    fun K _ k M hM s hs => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  set kk := AlgebraicClosure K
  have hR : HasBinCircuit kk (disjMat kk k) s := by
    have := (disj_le_of_IsDisjType hM hs).map (algebraMap K kk)
    rwa [disjMat_map] at this
  obtain ⟨φ, hφ⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset kk)
  have hφ0 : φ ≠ 0 := fun h => hφ (by simp [h])
  have hφ1 : φ ≠ 1 := fun h => hφ (by simp [h])
  have hM2 := matM_le_two_disj φ hφ0 hR
  have := nondeg_kronPow_bound hnd kk hk (fun _ => matM kk φ) (fun _ => matM_nondeg φ hφ0 hφ1) hM2
  push_cast at this
  linarith

/-- **Theorem 5.5 holds.** -/
theorem V3_disj_holds : V3_disj := fun hLP hL33 => by
  obtain ⟨c₀, hc₀, -, hdisj⟩ := unb_disj_bound hLP hL33
  exact ⟨c₀ / 2, by positivity, hdisj⟩

/-- **Theorem 5.7 holds.** -/
theorem V3_dich_holds : V3_dich := by
  refine ⟨fun K _ A k hA => ?_, fun K _ A k hr _ => ?_, fun hLP hL33 => ?_⟩
  · rcases hA with h1 | hmono
    · exact (kronPow_singular A (det_eq_zero_of_rank_le_one A h1) k).mono (Nat.sub_le _ _)
    · exact (kronPow_monomial A hmono k).mono (Nat.zero_le _)
  · exact hasBinCircuit_yates _
  · obtain ⟨c₀, hc₀, hnd, hdisj⟩ := unb_disj_bound hLP hL33
    refine ⟨c₀ / 2, by positivity, hdisj, fun K _ A hr hm k s hs => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    rcases nondeg_or_oneZero A ((rank_two_iff_det_ne_zero A).mp hr) hm with hnd2 | hoz
    · have := hnd K k hk (fun _ => A) (fun _ => hnd2) s hs
      have h2 : (0 : ℝ) ≤ c₀ * 2 ^ k * Real.sqrt k := by positivity
      linarith
    · exact hdisj K k (kronPow A k) (Or.inr (Or.inr (Or.inr ⟨fun _ => A, fun _ => hoz, rfl⟩))) s hs

end EpRigidity
