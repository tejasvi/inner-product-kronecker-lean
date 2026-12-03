import EpRigidity.Proofs.KronCircuits
import EpRigidity.Statements.S5Extra

/-!
# Yates's algorithm with coefficients `±1`

Let `A` be a `2 × 2` matrix one of whose rows (`ρ`) has entries `±1` and whose other row is a unit
vector `e_γ` (this holds for `Z₁`, `μ₁ = Z₁^{−1}`, `Z₁ᵀ` and `R₁`). The `t`-th stage
`1 ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ 1` is computed with `2^{k−1}` gates `A_{ρ0} u + A_{ρ1} v` (one for each output
`x` with `x_t = ρ`); the other outputs copy an input. Composing the `k` stages gives a circuit for
`A^{⊗k}` with `k 2^{k−1}` gates, all of whose scalars (in gates and outputs) are `±1`. This applies
to `Z_k`, `Z_k^{−1} = μ₁^{⊗k}`, `Z_kᵀ = (Z₁ᵀ)^{⊗k}` and `R_k`.
-/

open Matrix Finset

namespace EpRigidity
namespace BC

section General

variable {R : Type*} [CommRing R]

/-- All gate scalars are `±1`, and every output is `±1` times a source. -/
def PM1 {ι o : Type*} (C : BinCircuit R ι o) : Prop :=
  (∀ g ∈ C.gates, (g.a = 1 ∨ g.a = -1) ∧ (g.b = 1 ∨ g.b = -1)) ∧
    ∀ r, ∃ c s, C.out r = some (c, s) ∧ (c = 1 ∨ c = -1)

theorem pm1_mul {a b : R} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem compSrc_fst_pm1 {ι ι' : Type*} (oB : ι' → Option (R × Src ι))
    (hB : ∀ r, ∃ c s, oB r = some (c, s) ∧ (c = 1 ∨ c = -1)) (nB : ℕ) (i₀ : ι) (s : Src ι') :
    (compSrc oB nB i₀ s).1 = 1 ∨ (compSrc oB nB i₀ s).1 = -1 := by
  cases s with
  | inp j =>
    obtain ⟨c, s', hcs, hc⟩ := hB j
    simp only [compSrc, hcs]
    exact hc
  | gate t => left; rfl

theorem compCirc_pm1 {ι ι' o : Type*} [DecidableEq ι] [DecidableEq ι'] (A : BinCircuit R ι' o)
    (B : BinCircuit R ι ι') (i₀ : ι) (hA : PM1 A) (hB : PM1 B) : PM1 (compCirc A B i₀) := by
  constructor
  · intro g hg
    simp only [compCirc, List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨g', hg', rfl⟩
    · exact hB.1 g hg
    · exact ⟨pm1_mul (hA.1 g' hg').1 (compSrc_fst_pm1 B.out hB.2 _ _ _),
        pm1_mul (hA.1 g' hg').2 (compSrc_fst_pm1 B.out hB.2 _ _ _)⟩
  · intro r
    obtain ⟨c, s, hcs, hc⟩ := hA.2 r
    refine ⟨c * (compSrc B.out B.gates.length i₀ s).1, (compSrc B.out B.gates.length i₀ s).2,
      ?_, pm1_mul hc (compSrc_fst_pm1 B.out hB.2 _ _ _)⟩
    simp only [compCirc, hcs]

end General

section Stage

variable {R : Type*} [CommRing R] {k : ℕ}

theorem card_coord_eq (t : Fin k) (b : Fin 2) :
    Fintype.card {x : BVec k // x t = b} = 2 ^ (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := t.pos; omega⟩
  rw [Nat.add_sub_cancel]
  let e : {x : BVec (n + 1) // x t = b} ≃ (Fin n → Fin 2) :=
    { toFun := fun x j => x.1 (t.succAbove j)
      invFun := fun y => ⟨Fin.insertNth t b y, Fin.insertNth_apply_same _ _ _⟩
      left_inv := fun x => by
        apply Subtype.ext
        have h := Fin.insertNth_self_removeNth t x.1
        rw [x.2] at h
        exact h
      right_inv := fun y => by
        funext j
        simp }
  rw [Fintype.card_congr e]
  simp

/-- One stage of Yates's algorithm, for a `2 × 2` matrix `A` with gate row `ρ` and copy column
`γ` (the other row of `A` is `e_γ`). -/
noncomputable def stageCirc (A : Matrix (Fin 2) (Fin 2) R) (ρ γ : Fin 2) (t : Fin k) :
    BinCircuit R (BVec k) (BVec k) where
  gates := List.ofFn fun j : Fin (Fintype.card {x : BVec k // x t = ρ}) =>
    ⟨A ρ 0, .inp (Function.update ((Fintype.equivFin {x : BVec k // x t = ρ}).symm j).1 t 0),
      A ρ 1, .inp (Function.update ((Fintype.equivFin {x : BVec k // x t = ρ}).symm j).1 t 1)⟩
  out x := if h : x t = ρ then some (1, .gate (Fintype.equivFin {x : BVec k // x t = ρ} ⟨x, h⟩))
    else some (1, .inp (Function.update x t γ))

theorem stageCirc_size (A : Matrix (Fin 2) (Fin 2) R) (ρ γ : Fin 2) (t : Fin k) :
    (stageCirc A ρ γ t).size = 2 ^ (k - 1) := by
  simp [stageCirc, BinCircuit.size, card_coord_eq]

theorem stageCirc_WF (A : Matrix (Fin 2) (Fin 2) R) (ρ γ : Fin 2) (t : Fin k) :
    (stageCirc A ρ γ t).WF := by
  constructor
  · intro j hj
    simp [stageCirc, Src.Valid]
  · intro r c s h
    simp only [stageCirc] at h
    split_ifs at h with hr
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [Src.Valid, stageCirc]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      trivial

theorem stageCirc_pm1 (A : Matrix (Fin 2) (Fin 2) R) (ρ γ : Fin 2) (t : Fin k)
    (hg : ∀ b, A ρ b = 1 ∨ A ρ b = -1) : PM1 (stageCirc A ρ γ t) := by
  constructor
  · intro g hg'
    simp only [stageCirc, List.mem_ofFn] at hg'
    obtain ⟨j, rfl⟩ := hg'
    exact ⟨hg 0, hg 1⟩
  · intro x
    by_cases h : x t = ρ
    · exact ⟨1, .gate (Fintype.equivFin {x : BVec k // x t = ρ} ⟨x, h⟩), by simp [stageCirc, h],
        Or.inl rfl⟩
    · exact ⟨1, .inp (Function.update x t γ), by simp [stageCirc, h], Or.inl rfl⟩

theorem stageCirc_matrix (A : Matrix (Fin 2) (Fin 2) R) (ρ γ : Fin 2) (t : Fin k)
    (hc : ∀ a b, a ≠ ρ → A a b = if b = γ then 1 else 0) :
    (stageCirc A ρ γ t).matrix = stage (fun _ => A) t := by
  classical
  have hwf := stageCirc_WF A ρ γ t
  ext x y
  rw [stage_eq]
  simp only [Matrix.of_apply]
  by_cases h : x t = ρ
  · have hout : (stageCirc A ρ γ t).out x =
        some (1, .gate (Fintype.equivFin {x : BVec k // x t = ρ} ⟨x, h⟩)) := by
      simp [stageCirc, h]
    have hlen : ((Fintype.equivFin {x : BVec k // x t = ρ} ⟨x, h⟩ : Fin _) : ℕ) <
        (stageCirc A ρ γ t).gates.length := by
      simp [stageCirc]
    have hform := srcForm_gate_wf (stageCirc A ρ γ t).gates hwf.1 _ hlen
    have hgate : (stageCirc A ρ γ t).gates[((Fintype.equivFin {x : BVec k // x t = ρ} ⟨x, h⟩ :
        Fin _) : ℕ)]'hlen = ⟨A ρ 0, .inp (Function.update x t 0), A ρ 1,
          .inp (Function.update x t 1)⟩ := by
      simp [stageCirc]
    simp only [BinCircuit.matrix, Matrix.of_apply, hout, one_mul]
    rw [show evalGates [] (stageCirc A ρ γ t).gates = forms (stageCirc A ρ γ t).gates from rfl,
      hform, hgate]
    simp only [gateForm, srcForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, h]
    have hne : Function.update x t 0 ≠ Function.update x t 1 := by
      intro e; have := congrFun e t; simp at this
    by_cases h0 : y = Function.update x t 0
    · have h1 : y ≠ Function.update x t 1 := by rw [h0]; exact hne
      simp [h0, hne]
    · by_cases h1 : y = Function.update x t 1
      · simp [h1, hne.symm]
      · simp [h0, h1]
  · have hout : (stageCirc A ρ γ t).out x = some (1, .inp (Function.update x t γ)) := by
      simp [stageCirc, h]
    simp only [BinCircuit.matrix, Matrix.of_apply, hout, one_mul, srcForm, Pi.single_apply]
    rw [hc _ 0 h, hc _ 1 h]
    rcases Fin.exists_fin_two.mp ⟨γ, rfl⟩ with rfl | rfl
    · by_cases hy : y = Function.update x t 0
      · have : y ≠ Function.update x t 1 := by
          rw [hy]; intro e; have := congrFun e t; simp at this
        simp [hy]
      · simp [hy]
    · by_cases hy : y = Function.update x t 1
      · have : y ≠ Function.update x t 0 := by
          rw [hy]; intro e; have := congrFun e t; simp at this
        simp [hy]
      · simp [hy]

end Stage

section Compose

variable {R : Type*} [CommRing R] {k : ℕ}

/-- The identity circuit (no gates, each output reads its input). -/
def idCirc : BinCircuit R (BVec k) (BVec k) := ⟨[], fun x => some (1, .inp x)⟩

theorem idCirc_WF : (idCirc : BinCircuit R (BVec k) (BVec k)).WF := by
  constructor
  · intro j hj
    simp [idCirc] at hj
  · intro r c s h
    simp only [idCirc, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    trivial

theorem idCirc_matrix : (idCirc : BinCircuit R (BVec k) (BVec k)).matrix = 1 := by
  ext x y
  simp [idCirc, BinCircuit.matrix, srcForm, Pi.single_apply, Matrix.one_apply, eq_comm]

theorem idCirc_pm1 : PM1 (idCirc : BinCircuit R (BVec k) (BVec k)) :=
  ⟨by simp [idCirc], fun x => ⟨1, .inp x, rfl, Or.inl rfl⟩⟩

/-- Yates's algorithm after `t` stages, with all scalars `±1`. -/
theorem yates_stages (A : Matrix (Fin 2) (Fin 2) R) (ρ γ : Fin 2)
    (hg : ∀ b, A ρ b = 1 ∨ A ρ b = -1) (hc : ∀ a b, a ≠ ρ → A a b = if b = γ then 1 else 0) :
    ∀ t, t ≤ k → ∃ C : BinCircuit R (BVec k) (BVec k), C.WF ∧
      C.matrix = kronProd (fun j : Fin k => if (j : ℕ) < t then A else 1) ∧
      C.size ≤ t * 2 ^ (k - 1) ∧ PM1 C := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨idCirc, idCirc_WF, ?_, by simp [idCirc, BinCircuit.size], idCirc_pm1⟩
    rw [idCirc_matrix]
    simp only [Nat.not_lt_zero, if_false]
    exact kronProd_one.symm
  | succ t ih =>
    intro ht
    obtain ⟨C, hwf, hmat, hsz, hpm⟩ := ih (by omega)
    have hst := stageCirc_WF A ρ γ (⟨t, by omega⟩ : Fin k)
    refine ⟨compCirc (stageCirc A ρ γ ⟨t, by omega⟩) C (fun _ => 0),
      compCirc_WF _ _ hst hwf _, ?_, ?_, compCirc_pm1 _ _ _ (stageCirc_pm1 A ρ γ _ hg) hpm⟩
    · rw [compCirc_matrix _ _ hst hwf, stageCirc_matrix A ρ γ _ hc, hmat, stage, kronProd_mul]
      congr 1
      funext j
      by_cases hjt : (j : ℕ) = t
      · have : j = ⟨t, by omega⟩ := Fin.ext hjt
        simp [this]
      · have hj' : j ≠ ⟨t, by omega⟩ := fun e => hjt (by rw [e])
        by_cases hlt : (j : ℕ) < t
        · simp [hj', hlt, show (j : ℕ) < t + 1 by omega]
        · simp [hj', hlt, show ¬ (j : ℕ) < t + 1 by omega]
    · have h2 := stageCirc_size A ρ γ (⟨t, by omega⟩ : Fin k)
      simp only [BinCircuit.size, compCirc, List.length_append, List.length_map] at hsz h2 ⊢
      rw [h2]
      nlinarith

/-- **Yates's algorithm**: `A^{⊗k}` with `k 2^{k−1}` gates and all scalars `±1`. -/
theorem yates_kronPow (A : Matrix (Fin 2) (Fin 2) R) (ρ γ : Fin 2)
    (hg : ∀ b, A ρ b = 1 ∨ A ρ b = -1) (hc : ∀ a b, a ≠ ρ → A a b = if b = γ then 1 else 0) :
    ∃ C : BinCircuit R (BVec k) (BVec k), C.WF ∧ C.matrix = kronPow A k ∧
      C.size ≤ k * 2 ^ (k - 1) ∧
      (∀ g ∈ C.gates, (g.a = 1 ∨ g.a = -1) ∧ (g.b = 1 ∨ g.b = -1)) ∧
      ∀ r c s, C.out r = some (c, s) → c = 1 ∨ c = -1 := by
  obtain ⟨C, hwf, hmat, hsz, hpm⟩ := yates_stages (k := k) A ρ γ hg hc k le_rfl
  refine ⟨C, hwf, ?_, hsz, hpm.1, fun r c s h => ?_⟩
  · rw [hmat, kronPow_def]
    congr 1
    funext j
    simp [j.isLt]
  · obtain ⟨c', s', h', hc'⟩ := hpm.2 r
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    rw [h'.1]
    exact hc'

end Compose

/-- Yates's algorithm for `Z_k`, `Z_k^{−1}`, `Z_kᵀ` and `R_k`, with all scalars `±1`. -/
theorem yates_remBCMat (K : Type*) [Field K] (k : ℕ) (M : Matrix (BVec k) (BVec k) K)
    (hM : RemBCMat K k M) :
    ∃ C : BinCircuit K (BVec k) (BVec k), C.WF ∧ C.matrix = M ∧ C.size ≤ k * 2 ^ (k - 1) ∧
      (∀ g ∈ C.gates, (g.a = 1 ∨ g.a = -1) ∧ (g.b = 1 ∨ g.b = -1)) ∧
      ∀ r c s, C.out r = some (c, s) → c = 1 ∨ c = -1 := by
  rcases hM with rfl | rfl | rfl | rfl
  · refine yates_kronPow (matZ1 K) 1 0 (fun b => ?_) (fun a b ha => ?_)
    · fin_cases b <;> simp [matZ1]
    · have : a = 0 := by fin_cases a <;> simp_all
      subst this
      fin_cases b <;> simp [matZ1]
  · rw [Matrix.inv_eq_left_inv (mobius_mul_zeta k)]
    refine yates_kronPow (matMu1 K) 1 0 (fun b => ?_) (fun a b ha => ?_)
    · fin_cases b <;> simp [matMu1]
    · have : a = 0 := by fin_cases a <;> simp_all
      subst this
      fin_cases b <;> simp [matMu1]
  · rw [zetaMat, kronPow_transpose]
    refine yates_kronPow (matZ1 K)ᵀ 0 1 (fun b => ?_) (fun a b ha => ?_)
    · fin_cases b <;> simp [matZ1]
    · have : a = 1 := by fin_cases a <;> simp_all
      subst this
      fin_cases b <;> simp [matZ1]
  · refine yates_kronPow (matR1 K) 0 0 (fun b => ?_) (fun a b ha => ?_)
    · fin_cases b <;> simp [matR1]
    · have : a = 1 := by fin_cases a <;> simp_all
      subst this
      fin_cases b <;> simp [matR1]

end BC
end EpRigidity
