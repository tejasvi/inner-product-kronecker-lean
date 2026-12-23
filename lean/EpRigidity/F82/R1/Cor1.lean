import EpRigidity.F82.R1.Main2

/-!
# Substituting projections into bottom gates (proof of Corollary 7.2)

Section 7, proof of Corollary 7.2: "Substituting `X(x)` and `Y(y)` into a circuit for `IP_q` gives a circuit for
`f_r` of the same size and depth with gates of the same types: threshold and exact threshold gates on
repeated or constant bits are such gates on the original bits, literal repetitions in symmetric gates grow
by a factor `O_q(1)`, affine parity constraints stay affine, and rectangles stay rectangles."

A projection `σ : Fin k → Option (Fin n)` sends `x ∈ {0,1}^n` to `proj σ x ∈ {0,1}^k` whose coordinate `j` is
`x (σ j)`, or the constant `0` if `σ j = none`.  `BotGate.subst σx σy g` is a gate of the same type on
`{0,1}^n × {0,1}^n` with `(g.subst σx σy).val x y ↔ g.val (proj σx x) (proj σy y)` (`BotGate.subst_val`):
the weights, multiplicities and parity coefficients are summed over the preimages (`agg`), the symmetric
function is shifted by the number of negative-literal occurrences on constant coordinates, which are
satisfied since those coordinates are `0` (`cnone`), and rectangles are pulled back.  If every coordinate has at most `D` preimages, the multiplicities grow by at most the factor `D`
(`BotGate.subst_InG`).
-/

namespace EpRigidity.R1

open Finset

/-- Projection: coordinate `j` of the new input is the bit `x (σ j)`, or `0` if `σ j = none`. -/
def proj {n k : ℕ} (σ : Fin k → Option (Fin n)) (x : BVec n) : BVec k :=
  fun j => match σ j with
    | some l => x l
    | none => 0

/-- Weights summed over the preimages: `agg σ w l = ∑_{σ j = l} w j`. -/
def agg {R : Type} [AddCommMonoid R] {n k : ℕ} (σ : Fin k → Option (Fin n)) (w : Fin k → R)
    (l : Fin n) : R :=
  ∑ j ∈ univ.filter (fun j => σ j = some l), w j

/-- The weight on the constant coordinates. -/
def cnone {n k : ℕ} (σ : Fin k → Option (Fin n)) (w : Fin k → ℕ) : ℕ :=
  ∑ j ∈ univ.filter (fun j => σ j = none), w j

theorem sum_proj {R : Type} [CommSemiring R] {n k : ℕ} (σ : Fin k → Option (Fin n))
    (w : Fin k → R) (v : Fin 2 → R) (hv : v 0 = 0) (x : BVec n) :
    ∑ j, w j * v (proj σ x j) = ∑ l, agg σ w l * v (x l) := by
  have hpt : ∀ j, w j * v (proj σ x j) = ∑ l, if σ j = some l then w j * v (x l) else 0 := by
    intro j
    cases hσ : σ j with
    | none => simp [proj, hσ, hv]
    | some l₀ => simp [proj, hσ]
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [agg, Finset.sum_mul, Finset.sum_filter]

theorem sum_ite_proj {n k : ℕ} (σ : Fin k → Option (Fin n)) (p q : Fin k → ℕ) (x : BVec n) :
    ∑ j, (if proj σ x j = 1 then p j else q j) =
      cnone σ q + ∑ l, (if x l = 1 then agg σ p l else agg σ q l) := by
  rw [← Finset.sum_fiberwise univ σ (fun j => if proj σ x j = 1 then p j else q j),
    Fintype.sum_option]
  congr 1
  · unfold cnone
    refine Finset.sum_congr rfl fun j hj => ?_
    have hσ : σ j = none := (Finset.mem_filter.mp hj).2
    simp [proj, hσ]
  · refine Finset.sum_congr rfl fun l _ => ?_
    unfold agg
    by_cases hx : x l = 1
    · rw [ite_eq_left hx]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hσ : σ j = some l := (Finset.mem_filter.mp hj).2
      simp [proj, hσ, hx]
    · rw [ite_eq_right hx]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hσ : σ j = some l := (Finset.mem_filter.mp hj).2
      simp [proj, hσ, hx]

theorem symCount_proj {n k : ℕ} (σx σy : Fin k → Option (Fin n)) (μxp μxn μyp μyn : Fin k → ℕ)
    (x y : BVec n) :
    symCount μxp μxn μyp μyn (proj σx x) (proj σy y) =
      (cnone σx μxn + cnone σy μyn) +
        symCount (agg σx μxp) (agg σx μxn) (agg σy μyp) (agg σy μyn) x y := by
  unfold symCount
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_ite_proj, sum_ite_proj]
  ring

/-- Substitution of the projections `σx`, `σy` into a bottom gate. -/
def BotGate.subst {n k : ℕ} (σx σy : Fin k → Option (Fin n)) : BotGate k → BotGate n
  | .thr L => .thr ⟨agg σx L.a, agg σy L.b, L.t⟩
  | .ethr L => .ethr ⟨agg σx L.a, agg σy L.b, L.t⟩
  | .sym μxp μxn μyp μyn φ => .sym (agg σx μxp) (agg σx μxn) (agg σy μyp) (agg σy μyn)
      (fun c => φ (cnone σx μxn + cnone σy μyn + c))
  | .parity kk cons neg =>
      .parity kk (fun i => ⟨agg σx (cons i).u, agg σy (cons i).v, (cons i).c⟩) neg
  | .rect X Y => .rect {x | proj σx x ∈ X} {y | proj σy y ∈ Y}

theorem BotGate.subst_val {n k : ℕ} (σx σy : Fin k → Option (Fin n)) (g : BotGate k)
    (x y : BVec n) : (g.subst σx σy).val x y ↔ g.val (proj σx x) (proj σy y) := by
  have hR : ∀ (σ : Fin k → Option (Fin n)) (w : Fin k → ℝ) (z : BVec n),
      ∑ i, agg σ w i * bval z i = ∑ j, w j * bval (proj σ z) j := fun σ w z =>
    (sum_proj σ w (fun b => ((b : ℕ) : ℝ)) (by simp) z).symm
  have h2 : ∀ (σ : Fin k → Option (Fin n)) (w : Fin k → ZMod 2) (z : BVec n),
      ∑ i, agg σ w i * ((z i : ℕ) : ZMod 2) = ∑ j, w j * ((proj σ z j : ℕ) : ZMod 2) :=
    fun σ w z => (sum_proj σ w (fun b => ((b : ℕ) : ZMod 2)) (by simp) z).symm
  cases g with
  | thr L =>
    show (L.t ≤ (∑ i, agg σx L.a i * bval x i) + ∑ i, agg σy L.b i * bval y i) ↔
      (L.t ≤ (∑ i, L.a i * bval (proj σx x) i) + ∑ i, L.b i * bval (proj σy y) i)
    rw [hR, hR]
  | ethr L =>
    show ((∑ i, agg σx L.a i * bval x i) + ∑ i, agg σy L.b i * bval y i = L.t) ↔
      ((∑ i, L.a i * bval (proj σx x) i) + ∑ i, L.b i * bval (proj σy y) i = L.t)
    rw [hR, hR]
  | sym μxp μxn μyp μyn φ =>
    show φ (cnone σx μxn + cnone σy μyn +
        symCount (agg σx μxp) (agg σx μxn) (agg σy μyp) (agg σy μyn) x y) = true ↔
      φ (symCount μxp μxn μyp μyn (proj σx x) (proj σy y)) = true
    rw [symCount_proj]
  | parity kk cons neg =>
    have hc : ∀ j, (⟨agg σx (cons j).u, agg σy (cons j).v, (cons j).c⟩ : ParityCon n).holds x y ↔
        (cons j).holds (proj σx x) (proj σy y) := by
      intro j
      show (∑ i, agg σx (cons j).u i * ((x i : ℕ) : ZMod 2)) +
          (∑ i, agg σy (cons j).v i * ((y i : ℕ) : ZMod 2)) = (cons j).c ↔
        (∑ i, (cons j).u i * ((proj σx x i : ℕ) : ZMod 2)) +
          (∑ i, (cons j).v i * ((proj σy y i : ℕ) : ZMod 2)) = (cons j).c
      rw [h2, h2]
    show litP (!neg) (∀ j, (⟨agg σx (cons j).u, agg σy (cons j).v, (cons j).c⟩ : ParityCon n).holds x y) ↔
      litP (!neg) (∀ j, (cons j).holds (proj σx x) (proj σy y))
    simp only [hc]
  | rect X Y => exact Iff.rfl

theorem BotGate.subst_InG {n k : ℕ} (σx σy : Fin k → Option (Fin n)) {c₀ c₀' S S' D : ℕ}
    (hDx : ∀ l, (univ.filter fun j => σx j = some l).card ≤ D)
    (hDy : ∀ l, (univ.filter fun j => σy j = some l).card ≤ D)
    (hb : D * (k + S) ^ c₀ ≤ (n + S') ^ c₀') (g : BotGate k) (hg : g.InG c₀ S) :
    (g.subst σx σy).InG c₀' S' := by
  have hagg : ∀ (σ : Fin k → Option (Fin n)) (μ : Fin k → ℕ),
      (∀ l, (univ.filter fun j => σ j = some l).card ≤ D) →
      (∀ i, μ i ≤ (k + S) ^ c₀) → ∀ l, agg σ μ l ≤ (n + S') ^ c₀' := by
    intro σ μ hD hμ l
    unfold agg
    calc ∑ j ∈ univ.filter (fun j => σ j = some l), μ j
        ≤ ∑ _j ∈ univ.filter (fun j => σ j = some l), (k + S) ^ c₀ :=
          Finset.sum_le_sum fun j _ => hμ j
      _ = (univ.filter fun j => σ j = some l).card * (k + S) ^ c₀ := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D * (k + S) ^ c₀ := Nat.mul_le_mul_right _ (hD l)
      _ ≤ (n + S') ^ c₀' := hb
  cases g with
  | thr L => exact trivial
  | ethr L => exact trivial
  | sym μxp μxn μyp μyn φ =>
    exact fun l => ⟨hagg σx μxp hDx (fun i => (hg i).1) l, hagg σx μxn hDx (fun i => (hg i).2.1) l,
      hagg σy μyp hDy (fun i => (hg i).2.2.1) l, hagg σy μyn hDy (fun i => (hg i).2.2.2) l⟩
  | parity kk cons neg => exact trivial
  | rect X Y => exact trivial

end EpRigidity.R1
