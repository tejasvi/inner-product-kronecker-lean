import EpRigidity.MoCyc.Statement
import EpRigidity.MoCyc.Collapse

/-!
# Theorem 3.44, Step 1: restriction to signed sets

For signed sets `v_ρ` (`ρ < L`) with pairwise disjoint supports and a base point `u ∈ {0,1}ⁿ` with `u_i = 0`
where some `v_ρ` has sign `+1` and `u_i = 1` where some `v_ρ` has sign `−1` (`SignedFamily`), the point
`x(z) = u + ∑_ρ z_ρ v_ρ` (`xz`) lies in `{0,1}ⁿ` for `z ∈ {0,1}^L` (`xz_val`), and
`|x(z)| = |u| + ∑_ρ wt(v_ρ) z_ρ` (`card_xz`). Every bottom gate `[⟨w, x(z)⟩ mod 3 ∈ B]` is a `MOD_3` gate in `z`
(`gate_xz`). If the `v_ρ` are pairwise orthogonal for the quadratic part `K` of `S mod 3` (`bil`), then
`z ↦ C(x(z))` is computed by a `MOD_2 ∘ MOD_3` circuit of size `s + 1` with accepting set `{0}` or
`ℤ₂ ∖ {0}` (`restrict`): one new gate `[S(x(z)) ≡ r₀ (mod 3)]`, which is affine in `z` by
`affine_collapse`, and Step 0 (`cyclic_iff`) for the top gate.
-/

open Finset

namespace EpRigidity
namespace MoCyc

/-- The integer vector `x(z) = u + ∑_ρ z_ρ v_ρ` of Step 1 (the signed sets `v_ρ` read in `{0, ±1}`). -/
def xzInt {n L : ℕ} (u : BVec n) (v : Fin L → Fin n → ZMod 3) (z : BVec L) (i : Fin n) : ℤ :=
  ((u i : ℕ) : ℤ) + ∑ ρ, ((z ρ : ℕ) : ℤ) * rep3 (v ρ i)

/-- `x(z)` as a point of `{0,1}ⁿ`. -/
def xz {n L : ℕ} (u : BVec n) (v : Fin L → Fin n → ZMod 3) (z : BVec L) : BVec n :=
  fun i => if xzInt u v z i = 1 then 1 else 0

/-- The hypotheses of Step 1 on the signed sets `v_ρ` and the base point `u`. -/
structure SignedFamily {n L : ℕ} (u : BVec n) (v : Fin L → Fin n → ZMod 3) : Prop where
  disj : ∀ ρ σ, ρ ≠ σ → ∀ i, v ρ i = 0 ∨ v σ i = 0
  plus : ∀ ρ i, v ρ i = 1 → u i = 0
  minus : ∀ ρ i, v ρ i = -1 → u i = 1

theorem fin2_cases (b : Fin 2) : ((b : ℕ) : ℤ) = 0 ∨ ((b : ℕ) : ℤ) = 1 := by
  fin_cases b <;> simp

theorem xzInt_mem {n L : ℕ} {u : BVec n} {v : Fin L → Fin n → ZMod 3} (h : SignedFamily u v)
    (z : BVec L) (i : Fin n) : xzInt u v z i = 0 ∨ xzInt u v z i = 1 := by
  unfold xzInt
  by_cases hv : ∃ ρ, v ρ i ≠ 0
  · obtain ⟨ρ, hρ⟩ := hv
    have hsum : ∑ σ, ((z σ : ℕ) : ℤ) * rep3 (v σ i) = ((z ρ : ℕ) : ℤ) * rep3 (v ρ i) := by
      rw [Finset.sum_eq_single ρ]
      · intro σ _ hσ
        rcases h.disj σ ρ hσ i with h0 | h0
        · rw [h0, rep3_zero, mul_zero]
        · exact absurd h0 hρ
      · intro hρ'
        exact absurd (Finset.mem_univ ρ) hρ'
    rw [hsum]
    have hcases : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = -1 := by decide
    rcases hcases _ hρ with h1 | h1
    · have hu := h.plus ρ i h1
      have hr : rep3 (v ρ i) = 1 := by rw [h1]; decide
      rw [hu, hr]
      rcases fin2_cases (z ρ) with hz | hz <;> simp [hz]
    · have hu := h.minus ρ i h1
      have hr : rep3 (v ρ i) = -1 := by rw [h1]; decide
      rw [hu, hr]
      rcases fin2_cases (z ρ) with hz | hz <;> simp [hz]
  · simp only [not_exists, not_not] at hv
    have hsum : ∑ σ, ((z σ : ℕ) : ℤ) * rep3 (v σ i) = 0 :=
      Finset.sum_eq_zero fun σ _ => by rw [hv σ, rep3_zero, mul_zero]
    rw [hsum, add_zero]
    exact fin2_cases (u i)

theorem xz_val {n L : ℕ} {u : BVec n} {v : Fin L → Fin n → ZMod 3} (h : SignedFamily u v)
    (z : BVec L) (i : Fin n) : (((xz u v z) i : ℕ) : ℤ) = xzInt u v z i := by
  unfold xz
  rcases xzInt_mem h z i with h0 | h1
  · simp [h0]
  · simp [h1]

theorem card_supp_eq_sum {n : ℕ} (x : BVec n) :
    ((ThmM.supp x).card : ℤ) = ∑ i, ((x i : ℕ) : ℤ) := by
  unfold ThmM.supp
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize x i = b
  fin_cases b <;> decide

/-- `|x(z)| = |u| + ∑_ρ wt(v_ρ) z_ρ`. -/
theorem card_xz {n L : ℕ} {u : BVec n} {v : Fin L → Fin n → ZMod 3} (h : SignedFamily u v)
    (z : BVec L) :
    ((ThmM.supp (xz u v z)).card : ℤ) =
      ((ThmM.supp u).card : ℤ) + ∑ ρ, ((z ρ : ℕ) : ℤ) * wt3 (v ρ) := by
  rw [card_supp_eq_sum, card_supp_eq_sum]
  simp only [xz_val h z, xzInt, Finset.sum_add_distrib, wt3, Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-- The weights `w'_ρ = ⟨w, v_ρ⟩ ∈ ℤ` of a bottom gate after the restriction. -/
def rw3 {n L : ℕ} (w : Fin n → ℤ) (v : Fin L → Fin n → ZMod 3) : Fin L → ℤ :=
  fun ρ => ∑ i, w i * rep3 (v ρ i)

/-- The constant `⟨w, u⟩ mod 3`, absorbed into the accepting set. -/
def cst {n : ℕ} (w : Fin n → ℤ) (u : BVec n) : ZMod 3 :=
  (((∑ i, w i * ((u i : ℕ) : ℤ) : ℤ)) : ZMod 3)

/-- The accepting set `B − c`. -/
def shiftSet (B : Set (ZMod 3)) (c : ZMod 3) : Set (ZMod 3) := {t | t + c ∈ B}

/-- Integer weights from values in `𝔽₃`. -/
def valZ {L : ℕ} (f : Fin L → ZMod 3) : Fin L → ℤ := fun ρ => ((f ρ).val : ℤ)

/-- The bottom gates after the restriction `x = x(z)`: `[⟨w, x(z)⟩ mod 3 ∈ B]` is the `MOD_3` gate
`[⟨w', z⟩ mod 3 ∈ B − ⟨w, u⟩]`. -/
theorem gate_xz {n L : ℕ} {u : BVec n} {v : Fin L → Fin n → ZMod 3} (h : SignedFamily u v)
    (z : BVec L) (w : Fin n → ℤ) (B : Set (ZMod 3)) :
    modGate1 3 w B (xz u v z) ↔ modGate1 3 (rw3 w v) (shiftSet B (cst w u)) z := by
  unfold modGate1 rw3 shiftSet cst
  have hsum : (∑ i, w i * (((xz u v z) i : ℕ) : ℤ)) = (∑ i, w i * ((u i : ℕ) : ℤ)) +
      ∑ ρ, (∑ i, w i * rep3 (v ρ i)) * ((z ρ : ℕ) : ℤ) := by
    simp only [xz_val h z, xzInt, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Set.mem_ofPred_eq, Int.cast_add, add_comm]

/-- The indicator `G(t) = [t ∈ B]` of a bottom gate, as a function on `𝔽₃`. -/
noncomputable def gInd (B : Set (ZMod 3)) (t : ZMod 3) : ZMod 3 := by
  classical exact if t ∈ B then 1 else 0

/-- `γ₂ = 2(G(0) + G(1) + G(2))`, the quadratic coefficient of `G` (`interp3`). -/
noncomputable def gam2 (B : Set (ZMod 3)) : ZMod 3 := 2 * (gInd B 0 + gInd B 1 + gInd B 2)

/-- `⟨w, v⟩ mod 3` for an integer vector `w` and a signed set `v`. -/
def dot3 {n : ℕ} (w : Fin n → ℤ) (v : Fin n → ZMod 3) : ZMod 3 := ∑ i, (w i : ZMod 3) * v i

/-- The symmetric bilinear form `vᵀ K v'` of the quadratic part `xᵀ K x` of `S mod 3`, where
`K = ∑_j a_j γ₂_j w_j w_jᵀ` over `𝔽₃`. -/
noncomputable def bil {n s : ℕ} (a : Fin s → ℤ) (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod 3))
    (v v' : Fin n → ZMod 3) : ZMod 3 :=
  ∑ j, (a j : ZMod 3) * gam2 (B j) * dot3 (w j) v * dot3 (w j) v'

theorem bil_comm {n s : ℕ} (a : Fin s → ℤ) (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod 3))
    (v v' : Fin n → ZMod 3) : bil a w B v v' = bil a w B v' v := by
  unfold bil
  exact Finset.sum_congr rfl fun j _ => by ring

theorem dot3_single {n : ℕ} (w : Fin n → ℤ) (i : Fin n) :
    dot3 w (Pi.single i 1) = (w i : ZMod 3) := by
  unfold dot3
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `bil` is linear in its first argument. -/
theorem bil_sum_left {n s : ℕ} (a : Fin s → ℤ) (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod 3))
    (c v' : Fin n → ZMod 3) :
    bil a w B c v' = ∑ i, c i * bil a w B (Pi.single i 1) v' := by
  unfold bil
  simp only [dot3_single, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show dot3 (w j) c = ∑ i, (w j i : ZMod 3) * c i from rfl, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The sum `S(x) = ∑_j a_j g_j(x) ∈ ℤ` at the top gate. -/
noncomputable def Ssum {n s : ℕ} (a : Fin s → ℤ) (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod 3))
    (x : BVec n) : ℤ := by
  classical exact ∑ j, a j * (if modGate1 3 (w j) (B j) x then 1 else 0)

theorem modTop_iff_Ssum {n s : ℕ} (m : ℕ) (A : Set (ZMod m)) (a : Fin s → ℤ)
    (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod 3)) (x : BVec n) :
    modTop m A a (fun j => modGate1 3 (w j) (B j) x) ↔ ((Ssum a w B x : ℤ) : ZMod m) ∈ A := by
  classical
  unfold modTop Ssum
  rw [Int.cast_sum]
  have h : ∀ j, ((a j * (if modGate1 3 (w j) (B j) x then 1 else 0) : ℤ) : ZMod m) =
      (a j : ZMod m) * (if modGate1 3 (w j) (B j) x then 1 else 0) := fun j => by
    rw [Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero]
  rw [Finset.sum_congr rfl fun j _ => h j]

theorem Ssum_mod3 {n s : ℕ} (a : Fin s → ℤ) (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod 3))
    (x : BVec n) :
    ((Ssum a w B x : ℤ) : ZMod 3) =
      ∑ j, (a j : ZMod 3) * gInd (B j) (((∑ i, w j i * ((x i : ℕ) : ℤ) : ℤ)) : ZMod 3) := by
  classical
  unfold Ssum gInd modGate1
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero]

theorem interp3' (B : Set (ZMod 3)) (t : ZMod 3) :
    gInd B t = gInd B 0 + 2 * (gInd B 1 - gInd B 2) * t + gam2 B * t ^ 2 :=
  interp3 (gInd B) t

/-- **Step 1 of the proof of Theorem 3.44.** If the signed sets `v_ρ` of a `SignedFamily` are pairwise
orthogonal for `bil`, then `z ↦ C(x(z))` is computed by a `MOD_2 ∘ MOD_3` circuit of size `s + 1` with
accepting set `{0}` or `ℤ₂ ∖ {0}`. -/
theorem restrict {n L s : ℕ} (a₀ : ZMod 6) (a : Fin s → ℤ) (w : Fin s → Fin n → ℤ)
    (B : Fin s → Set (ZMod 3)) {u : BVec n} {v : Fin L → Fin n → ZMod 3} (h : SignedFamily u v)
    (horth : ∀ ρ σ, ρ ≠ σ → bil a w B (v ρ) (v σ) = 0) :
    ∃ (a' : Fin (s + 1) → ℤ) (A' : Set (ZMod 2)) (w' : Fin (s + 1) → Fin L → ℤ)
      (B' : Fin (s + 1) → Set (ZMod 3)), (A' = {0} ∨ A' = {0}ᶜ) ∧
      ∀ z : BVec L, modTop 2 A' a' (fun j => modGate1 3 (w' j) (B' j) z) ↔
        modTop 6 {a₀, a₀ + 1, a₀ + 2} a (fun j => modGate1 3 (w j) (B j) (xz u v z)) := by
  classical
  let c : Fin s → ZMod 3 := fun j => ∑ i, (w j i : ZMod 3) * ((u i : ℕ) : ZMod 3)
  let d : Fin s → Fin L → ZMod 3 := fun j ρ => dot3 (w j) (v ρ)
  let μ : ZMod 3 := ∑ j, (a j : ZMod 3) *
    (gInd (B j) 0 + 2 * (gInd (B j) 1 - gInd (B j) 2) * c j + gam2 (B j) * c j ^ 2)
  let lam : Fin L → ZMod 3 := fun ρ => ∑ j, (a j : ZMod 3) *
    (2 * (gInd (B j) 1 - gInd (B j) 2) * d j ρ + 2 * gam2 (B j) * c j * d j ρ + gam2 (B j) * d j ρ ^ 2)
  -- the linear forms after the restriction
  have hℓ : ∀ (z : BVec L) (j : Fin s), (((∑ i, w j i * (((xz u v z) i : ℕ) : ℤ) : ℤ)) : ZMod 3) =
      c j + ∑ ρ, ((z ρ : ℕ) : ZMod 3) * d j ρ := by
    intro z j
    have hsum : (∑ i, w j i * (((xz u v z) i : ℕ) : ℤ)) = (∑ i, w j i * ((u i : ℕ) : ℤ)) +
        ∑ ρ, ((z ρ : ℕ) : ℤ) * (∑ i, w j i * rep3 (v ρ i)) := by
      simp only [xz_val h z, xzInt, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    push_cast
    simp only [rep3_cast, c, d, dot3]
  -- `S(x(z)) mod 3` is affine in `z`
  have hS3 : ∀ z : BVec L, ((Ssum a w B (xz u v z) : ℤ) : ZMod 3) =
      μ + ∑ ρ, lam ρ * ((z ρ : ℕ) : ZMod 3) := by
    intro z
    have hzz : ∀ ρ, ((z ρ : ℕ) : ZMod 3) * ((z ρ : ℕ) : ZMod 3) = ((z ρ : ℕ) : ZMod 3) := fun ρ => by
      generalize z ρ = b
      fin_cases b <;> decide
    have hcol := affine_collapse (fun j => (a j : ZMod 3)) (fun j => gInd (B j) 0)
      (fun j => 2 * (gInd (B j) 1 - gInd (B j) 2)) (fun j => gam2 (B j)) c d
      (fun ρ σ hρσ => horth ρ σ hρσ) (fun ρ => ((z ρ : ℕ) : ZMod 3)) hzz
    refine Eq.trans ?_ hcol
    rw [Ssum_mod3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hℓ z j, interp3' (B j)]
  -- the new gate `[S(x(z)) ≡ r₀ (mod 3)]`
  have hnew : ∀ z : BVec L, modGate1 3 (valZ lam) {r0 a₀ - μ} z ↔
      ((Ssum a w B (xz u v z) : ℤ) : ZMod 3) = r0 a₀ := by
    intro z
    unfold modGate1 valZ
    have hcast : (((∑ ρ, ((lam ρ).val : ℤ) * ((z ρ : ℕ) : ℤ)) : ℤ) : ZMod 3) =
        ∑ ρ, lam ρ * ((z ρ : ℕ) : ZMod 3) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast, hS3 z, Set.mem_singleton_iff]
    constructor
    · intro hz
      rw [hz]
      ring
    · intro hz
      rw [← hz]
      ring
  refine ⟨Fin.snoc (α := fun _ => ℤ) a 1, {ZMod.cast a₀},
    Fin.snoc (α := fun _ => Fin L → ℤ) (fun j => rw3 (w j) v) (valZ lam),
    Fin.snoc (α := fun _ => Set (ZMod 3)) (fun j => shiftSet (B j) (cst (w j) u)) {r0 a₀ - μ},
    ?_, ?_⟩
  · rcases (show ∀ e : ZMod 2, e = 0 ∨ e = 1 by decide) (ZMod.cast a₀) with he | he
    · left
      rw [he]
    · right
      rw [he]
      ext t
      simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
      revert t
      decide
  · intro z
    rw [modTop_iff_Ssum (m := 6), Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      cyclic_iff]
    unfold modTop
    rw [Fin.sum_univ_castSucc, Set.mem_singleton_iff]
    have key : ∀ X Y : ZMod 2, X = Y → (X = ZMod.cast a₀ ↔ Y = ZMod.cast a₀) :=
      fun X Y hXY => by rw [hXY]
    apply key
    congr 1
    · unfold Ssum
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.snoc_castSucc]
      by_cases hg : modGate1 3 (w j) (B j) (xz u v z)
      · have hg' := (gate_xz h z (w j) (B j)).mp hg
        simp [hg, hg']
      · have hg' : ¬ modGate1 3 (rw3 (w j) v) (shiftSet (B j) (cst (w j) u)) z :=
          fun hh => hg ((gate_xz h z (w j) (B j)).mpr hh)
        simp [hg, hg']
    · simp only [Fin.snoc_last]
      by_cases hq : ((Ssum a w B (xz u v z) : ℤ) : ZMod 3) = r0 a₀
      · have hq' := (hnew z).mpr hq
        simp [hq, hq']
      · have hq' : ¬ modGate1 3 (valZ lam) {r0 a₀ - μ} z := fun hh => hq ((hnew z).mp hh)
        simp [hq, hq']

end MoCyc
end EpRigidity
