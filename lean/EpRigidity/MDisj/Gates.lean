import EpRigidity.MDisj.Defs

/-!
# Spiky rank of bottom gates read through maps (proof of Theorem 6.14 of arXiv:2612.00720v7)

Let `Φ : α → {0,1}^k` and `Ψ : β → {0,1}^k`, with `|α| + |β| ≤ 2^m`. For a bottom gate `g` of
Theorem 6.14, the matrix `(u, z) ↦ [g(Φ u, Ψ z)]` has spiky rank at most `m + 1` (`gateMat_sprLE`):

* a threshold gate is `[f(u) ≥ f'(z)]` for real functions `f, f'` (`sprLE_ge`);
* an exact threshold gate is `[f(u) = f'(z)]`, one spiky matrix;
* a conjunction of affine parity constraints is `[a(u) = b(z)]` for vectors over `𝔽₂`, one spiky
  matrix, and its complement is the difference of two;
* a rectangle is `[Φ u ∈ X] [Ψ z ∈ Y]`, one spiky matrix.
-/

open Finset

namespace EpRigidity

namespace MDisj

open Classical

variable {K : Type*} [CommRing K] {α β : Type*}

theorem isSpiky_labels {γ : Type*} [Countable γ] (u : α → K) (v : β → K) (a : α → γ)
    (b : β → γ) : IsSpiky (fun x y => u x * v y * (if a x = b y then (1 : K) else 0)) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat γ
  refine ⟨u, v, fun x => e (a x), fun y => e (b y), fun x y => ?_⟩
  beta_reduce
  by_cases h : a x = b y
  · rw [ite_eq_left h, ite_eq_left (congrArg e h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (he h'))]

theorem isSpiky_rect (P : α → Prop) (Q : β → Prop) :
    IsSpiky (fun x y => if P x ∧ Q y then (1 : K) else 0) := by
  refine ⟨fun x => if P x then 1 else 0, fun y => if Q y then 1 else 0, fun _ => 0, fun _ => 0,
    fun x y => ?_⟩
  beta_reduce
  by_cases h1 : P x <;> by_cases h2 : Q y <;> simp [h1, h2]

/-- The matrix of a bottom gate read through `Φ` and `Ψ`. -/
noncomputable def gateMat {k : ℕ} (g : R1.BotGate k) (Φ : α → BVec k) (Ψ : β → BVec k) :
    α → β → K :=
  fun u z => if g.val (Φ u) (Ψ z) then 1 else 0

theorem gateMat_sprLE [Fintype α] [Fintype β] {k : ℕ} (g : R1.BotGate k) (hg : IsDisjGate g)
    (Φ : α → BVec k) (Ψ : β → BVec k) (m : ℕ) (hm : 1 ≤ m)
    (hcard : Fintype.card α + Fintype.card β ≤ 2 ^ m) :
    SprLE (gateMat (K := K) g Φ Ψ) (m + 1) := by
  cases g with
  | thr L =>
    refine (sprLE_ge (K := K) (fun u => ∑ i, L.a i * bval (Φ u) i)
      (fun z => L.t - ∑ i, L.b i * bval (Ψ z) i) m hcard).congr fun u z => ?_
    have hiff : (R1.BotGate.thr L).val (Φ u) (Ψ z) ↔
        L.t - ∑ i, L.b i * bval (Ψ z) i ≤ ∑ i, L.a i * bval (Φ u) i := by
      simp only [R1.BotGate.val, AffForm.THR, AffForm.lhs]
      constructor <;> intro h <;> linarith
    unfold gateMat
    by_cases h : (R1.BotGate.thr L).val (Φ u) (Ψ z)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  | ethr L =>
    refine ((isSpiky_eq (K := K) (fun u => ∑ i, L.a i * bval (Φ u) i)
      (fun z => L.t - ∑ i, L.b i * bval (Ψ z) i)).sprLE.congr fun u z => ?_).mono (by omega)
    have hiff : (R1.BotGate.ethr L).val (Φ u) (Ψ z) ↔
        L.t - ∑ i, L.b i * bval (Ψ z) i = ∑ i, L.a i * bval (Φ u) i := by
      simp only [R1.BotGate.val, AffForm.ETHR, AffForm.lhs]
      constructor <;> intro h <;> linarith
    unfold gateMat
    by_cases h : (R1.BotGate.ethr L).val (Φ u) (Ψ z)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  | sym _ _ _ _ _ => exact absurd hg (by simp [IsDisjGate])
  | parity k' cons neg =>
    -- the conjunction is an equality of label vectors over `𝔽₂`
    have hconj : ∀ u z, (∀ j, (cons j).holds (Φ u) (Ψ z)) ↔
        (fun j => ∑ i, (cons j).u i * (((Φ u) i : ℕ) : ZMod 2)) =
          (fun j => (cons j).c - ∑ i, (cons j).v i * (((Ψ z) i : ℕ) : ZMod 2)) := by
      intro u z
      rw [funext_iff]
      refine forall_congr' fun j => ?_
      unfold R1.ParityCon.holds
      constructor
      · intro h
        rw [← h]
        ring
      · intro h
        rw [h]
        ring
    have hsp := isSpiky_labels (K := K) (fun _ : α => (1 : K)) (fun _ : β => (1 : K))
      (fun u => fun j => ∑ i, (cons j).u i * (((Φ u) i : ℕ) : ZMod 2))
      (fun z => fun j => (cons j).c - ∑ i, (cons j).v i * (((Ψ z) i : ℕ) : ZMod 2))
    cases neg with
    | false =>
      refine (hsp.sprLE.congr fun u z => ?_).mono (by omega)
      have hiff : (R1.BotGate.parity k' cons false).val (Φ u) (Ψ z) ↔
          ∀ j, (cons j).holds (Φ u) (Ψ z) := by
        simp [R1.BotGate.val, R1.litP]
      unfold gateMat
      rw [one_mul, one_mul]
      by_cases h : (R1.BotGate.parity k' cons false).val (Φ u) (Ψ z)
      · rw [ite_eq_left h, ite_eq_left ((hconj u z).mp (hiff.mp h))]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr ((hconj u z).mpr h')))]
    | true =>
      have h2 := isSpiky_one.sprLE.add (hsp.const_mul (-1 : K)).sprLE
      refine (h2.congr fun u z => ?_).mono (by omega)
      have hiff : (R1.BotGate.parity k' cons true).val (Φ u) (Ψ z) ↔
          ¬ ∀ j, (cons j).holds (Φ u) (Ψ z) := by
        simp [R1.BotGate.val, R1.litP]
      unfold gateMat
      rw [one_mul, one_mul]
      by_cases h : (R1.BotGate.parity k' cons true).val (Φ u) (Ψ z)
      · rw [ite_eq_left h, ite_eq_right (fun h' => (hiff.mp h) ((hconj u z).mpr h'))]
        ring
      · have h' : ∀ j, (cons j).holds (Φ u) (Ψ z) := by
          by_contra hc
          exact h (hiff.mpr hc)
        rw [ite_eq_right h, ite_eq_left ((hconj u z).mp h')]
        ring
  | rect X Y =>
    refine ((isSpiky_rect (K := K) (fun u => Φ u ∈ X) (fun z => Ψ z ∈ Y)).sprLE.congr
      fun u z => ?_).mono (by omega)
    have hiff : (R1.BotGate.rect X Y).val (Φ u) (Ψ z) ↔ Φ u ∈ X ∧ Ψ z ∈ Y := Iff.rfl
    unfold gateMat
    by_cases h : (R1.BotGate.rect X Y).val (Φ u) (Ψ z)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

end MDisj

end EpRigidity
