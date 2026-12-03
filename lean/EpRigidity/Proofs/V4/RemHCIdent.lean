import EpRigidity.Statements.S7HeavyCut

/-!
# Remark 7.53(i): a dominant weight gives `x_{i*} ∧ y_{i*}`

Let `u ≥ 0` have its largest weight `u_max` at `i*` and `u_max > Σ`, the sum of the other weights.
Then `[⟨u, x⟩ + 2u_max y_{i*} ≥ 2.5u_max + Σ/2] = x_{i*} ∧ y_{i*}`: if `x_{i*} = y_{i*} = 1` the left
side is at least `3u_max`, otherwise it is at most `u_max + Σ`, `Σ + 2u_max` or `Σ`.

Consequently (`circuit_of_tops`), if every coordinate `i` is the dominant coordinate of some gate
`L(i)` with nonnegative weights, the parity of the gates `L(i)`, with thresholds
`θ − ⟨v, y⟩` for `v = 2u_max e_{i}` and `θ = 2.5u_max + Σ/2`, computes `IP₂` on all inputs. The map
`L` is injective, since a gate has at most one dominant coordinate.
-/

open Finset

namespace EpRigidity

namespace RemHC

open Classical

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

lemma bval_eq_zero {k : ℕ} {x : BVec k} {i : Fin k} (h : x i = 0) : bval x i = 0 := by
  simp [bval, h]

lemma bval_eq_one {k : ℕ} {x : BVec k} {i : Fin k} (h : x i = 1) : bval x i = 1 := by
  simp [bval, h]

lemma bval_nonneg {k : ℕ} (x : BVec k) (i : Fin k) : 0 ≤ bval x i := by
  rcases fin2_cases (x i) with h | h
  · rw [bval_eq_zero h]
  · rw [bval_eq_one h]; norm_num

lemma bval_le_one {k : ℕ} (x : BVec k) (i : Fin k) : bval x i ≤ 1 := by
  rcases fin2_cases (x i) with h | h
  · rw [bval_eq_zero h]; norm_num
  · rw [bval_eq_one h]

/-- **Remark 7.53(i).** -/
theorem dominant_iff {k : ℕ} (u : Fin k → ℝ) (i₀ : Fin k) (hpos : ∀ j, 0 ≤ u j)
    (hlt : ∑ j ∈ univ.erase i₀, u j < u i₀) (x y : BVec k) :
    (2.5 * u i₀ + (∑ j ∈ univ.erase i₀, u j) / 2 ≤ ∑ j, u j * bval x j + 2 * u i₀ * bval y i₀ ↔
      x i₀ = 1 ∧ y i₀ = 1) := by
  have hsplit : ∑ j, u j * bval x j = u i₀ * bval x i₀ + ∑ j ∈ univ.erase i₀, u j * bval x j :=
    (add_sum_erase _ _ (mem_univ i₀)).symm
  have hlo : 0 ≤ ∑ j ∈ univ.erase i₀, u j * bval x j :=
    sum_nonneg fun j _ => mul_nonneg (hpos j) (bval_nonneg x j)
  have hhi : ∑ j ∈ univ.erase i₀, u j * bval x j ≤ ∑ j ∈ univ.erase i₀, u j :=
    sum_le_sum fun j _ => by
      have := bval_le_one x j
      have := hpos j
      nlinarith
  have hS : 0 ≤ ∑ j ∈ univ.erase i₀, u j := sum_nonneg fun j _ => hpos j
  rw [hsplit]
  rcases fin2_cases (x i₀) with hx | hx <;> rcases fin2_cases (y i₀) with hy | hy
  · rw [bval_eq_zero hx, bval_eq_zero hy]
    simp only [hx, hy, zero_ne_one, false_and, iff_false, not_le]
    linarith
  · rw [bval_eq_zero hx, bval_eq_one hy]
    simp only [hx, hy, zero_ne_one, false_and, iff_false, not_le]
    linarith
  · rw [bval_eq_one hx, bval_eq_zero hy]
    simp only [hx, hy, zero_ne_one, and_false, iff_false, not_le]
    linarith
  · rw [bval_eq_one hx, bval_eq_one hy]
    simp only [hx, hy, and_self, iff_true]
    linarith

/-- Two dominant coordinates of the same nonnegative weight vector coincide. -/
lemma dominant_unique {k : ℕ} (u : Fin k → ℝ) (hpos : ∀ j, 0 ≤ u j) {i i' : Fin k}
    (hi : ∑ j ∈ univ.erase i, u j < u i) (hi' : ∑ j ∈ univ.erase i', u j < u i') : i = i' := by
  by_contra h
  have h1 : u i' ≤ ∑ j ∈ univ.erase i, u j :=
    single_le_sum (fun j _ => hpos j) (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩)
  have h2 : u i ≤ ∑ j ∈ univ.erase i', u j :=
    single_le_sum (fun j _ => hpos j) (mem_erase.mpr ⟨h, mem_univ _⟩)
  linarith

/-- `IP₂(x, y)` is the parity of the number of `i` with `x_i = y_i = 1`. -/
lemma ipq2_iff {k : ℕ} (x y : BVec k) :
    IPq 2 x y ↔ (∑ i, if x i = 1 ∧ y i = 1 then (1 : ZMod 2) else 0) = 0 := by
  have hcast : (∑ i, if x i = 1 ∧ y i = 1 then (1 : ZMod 2) else 0) = ((ip x y : ℕ) : ZMod 2) := by
    unfold ip
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rcases fin2_cases (x i) with hx | hx <;> rcases fin2_cases (y i) with hy | hy <;>
      simp [hx, hy]
  rw [hcast, ZMod.natCast_eq_zero_iff, IPq, Nat.dvd_iff_mod_eq_zero]

/-- If every coordinate `i` is dominant in a gate `L(i)` with nonnegative weights, some parity
circuit over the family with threshold gates computes `IP₂` on all inputs. -/
theorem circuit_of_tops {k N : ℕ} (u : Fin N → Fin k → ℝ) (L : Fin k → Fin N)
    (hpos : ∀ i j, 0 ≤ u (L i) j) (htop : ∀ i, ∑ j ∈ univ.erase i, u (L i) j < u (L i) i) :
    ∃ (v : Fin N → Fin k → ℝ) (θ : Fin N → ℝ) (S : Finset (Fin N)) (a : ZMod 2),
      ∀ x y : BVec k,
        (parityCirc S a (fun l => (⟨u l, fun y => θ l - ∑ j, v l j * bval y j⟩ : DirGate k).fires)
          x y ↔ IPq 2 x y) := by
  have hinj : Function.Injective L := by
    intro i i' h
    have h' := htop i'
    rw [← h] at h'
    exact dominant_unique (u (L i)) (hpos i) (htop i) h'
  have hL : ∀ i j, L j = L i ↔ j = i := fun i j => hinj.eq_iff
  refine ⟨fun l j => if L j = l then 2 * u l j else 0,
    fun l => ∑ i, if L i = l then 2.5 * u l i + (∑ j ∈ univ.erase i, u l j) / 2 else 0,
    univ.image L, 0, fun x y => ?_⟩
  rw [ipq2_iff]
  unfold parityCirc
  rw [sum_image fun i _ i' _ h => hinj h]
  have hfire : ∀ i, (⟨u (L i), fun y => (∑ i', if L i' = L i then
        2.5 * u (L i) i' + (∑ j ∈ univ.erase i', u (L i) j) / 2 else 0) -
        ∑ j, (if L j = L i then 2 * u (L i) j else 0) * bval y j⟩ : DirGate k).fires x y ↔
      x i = 1 ∧ y i = 1 := by
    intro i
    unfold DirGate.fires
    simp only [hL, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [← dominant_iff (u (L i)) i (hpos i) (htop i) x y]
    constructor <;> intro h <;> linarith
  exact Iff.of_eq (congrArg (· = (0 : ZMod 2)) (sum_congr rfl fun i _ => by
    simp only [hfire i]))

end RemHC

end EpRigidity
