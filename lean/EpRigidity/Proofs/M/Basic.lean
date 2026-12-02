import EpRigidity.Statements.V2

/-!
# Theorem M: basic notions (paper §3.4–3.5)

Subsets of `[k]` are `Finset (Fin k)`.  A *piece* is a labeling `lab : Fin k → Fin c` (its blocks
are the fibres; at most `c` blocks, empty fibres allowed) together with a function `φ` of count
vectors.  A *Young sum* over a finite family `𝒥` (indexed by any type `ι`) is
`F(u) = ∑_{J ∈ 𝒥} φ_J(ct_J(u))`.

* `ct lab u b = |u ∩ B_b|`, `blk lab b = B_b`;
* `GoodSet T Y x`: conditions (H) and (B) of Definition 3.13 for one set `T`;
* `Generic 𝒥 lab Y x`: `(Y, x)` is generic, i.e. `GoodSet` for every pairwise block
  intersection `B ∩ B'` (`B, B'` blocks of pieces of `𝒥`);
* `OSL`: the one-sided lemma (Theorem 3.14), as a `Prop`; it is proved in `M/OSL.lean`.
-/

namespace EpRigidity

namespace ThmM

open Finset

variable {k c : ℕ}

/-- Count vector of `u` on the blocks of `lab`. -/
def ct (lab : Fin k → Fin c) (u : Finset (Fin k)) : Fin c → ℕ :=
  fun b => (u.filter fun i => lab i = b).card

/-- The block `b` of `lab`. -/
def blk (lab : Fin k → Fin c) (b : Fin c) : Finset (Fin k) := univ.filter fun i => lab i = b

/-- A Young sum (Definition 3.12). -/
def youngSum {p : ℕ} {ι : Type*} (𝒥 : Finset ι) (lab : ι → Fin k → Fin c)
    (φ : ι → (Fin c → ℕ) → ZMod p) (u : Finset (Fin k)) : ZMod p :=
  ∑ J ∈ 𝒥, φ J (ct (lab J) u)

/-- `η = 1/100`. -/
noncomputable def eta : ℝ := 1 / 100

/-- `L₀ = k/(400 c²)`. -/
noncomputable def L0 (k c : ℕ) : ℝ := k / (400 * (c : ℝ) ^ 2)

/-- Conditions (H) and (B) of Definition 3.13 for one set `T`. -/
def GoodSet (k c : ℕ) (T Y x : Finset (Fin k)) : Prop :=
  |((T ∩ Y).card : ℝ) - T.card / 2| ≤ eta * T.card + L0 k c ∧
  |((T ∩ Y ∩ x).card : ℝ) - (T ∩ Y).card / 2| ≤ eta * T.card + L0 k c ∧
  |((T ∩ Yᶜ ∩ x).card : ℝ) - (T ∩ Yᶜ).card / 2| ≤ eta * T.card + L0 k c

/-- `(Y, x)` is generic for the family (Definition 3.13). -/
def Generic {ι : Type*} (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (Y x : Finset (Fin k)) :
    Prop :=
  ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, ∀ b b' : Fin c, GoodSet k c (blk (lab J) b ∩ blk (lab J') b') Y x

/-- **The one-sided lemma (Theorem 3.14)**, as a proposition (proved in `M/OSL.lean`). -/
def OSL : Prop :=
  ∀ q p c : ℕ, p.Prime → 2 ≤ q → ¬ p ∣ q → 2 ≤ c → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ (ι : Type) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (φ : ι → (Fin c → ℕ) → ZMod p),
      (𝒥.card : ℝ) ≤ Real.exp (epsM c q * k) →
      ∀ (Y : Finset (Fin k)) (r : ℕ),
        (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab φ u = 0) →
        ∀ x : Finset (Fin k), Generic 𝒥 lab Y x → youngSum 𝒥 lab φ x = 0

/-- The support of a 0/1 vector. -/
def supp {k : ℕ} (x : BVec k) : Finset (Fin k) := univ.filter fun i => x i = 1

theorem ip_eq_card {k : ℕ} (x y : BVec k) : ip x y = (supp x ∩ supp y).card := by
  unfold ip supp
  rw [← Finset.filter_and, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize x i = a
  generalize y i = b
  fin_cases a <;> fin_cases b <;> simp

/-- `BVec k ≃ Finset (Fin k)` via supports. -/
def suppEquiv (k : ℕ) : BVec k ≃ Finset (Fin k) where
  toFun := supp
  invFun := fun u i => if i ∈ u then 1 else 0
  left_inv := fun x => by
    funext i
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize x i = a
    fin_cases a <;> simp
  right_inv := fun u => by
    ext i
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]

theorem card_finset_fin (k : ℕ) : Fintype.card (Finset (Fin k)) = 2 ^ k := by
  rw [Fintype.card_finset, Fintype.card_fin]

end ThmM

end EpRigidity
