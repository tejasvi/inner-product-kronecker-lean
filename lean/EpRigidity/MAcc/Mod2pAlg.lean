import EpRigidity.MAcc.Statements

/-!
# Remark 3.4: combinations of `MOD_2` gates over `ℤ_p`

For an odd prime `p`, the functions `{0,1}ⁿ → ℤ_p` that are a constant plus a combination of at most `N` odd-parity
gates `[⟨u, x⟩ odd]` (`Comb p n N f`) are closed under sums and products, with explicit sizes: the product of two
odd-parity gates is `([ℓ₁ odd] + [ℓ₂ odd] − [ℓ₁ + ℓ₂ odd]) / 2` (`oddG_mul`). Hence a power `f^d` of such a
combination is again one, with at most `(N + 1)^d` gates (`Comb.pow`). A combination `f` with `N` gates gives a
`MOD_p ∘ MOD_2` circuit with accepting set `ℤ_p ∖ {0}` and at most `N + 1` gates that fires exactly where
`f(x) ≠ 0` (`Comb.circuit`, in `Mod2p.lean`).
-/

namespace EpRigidity

open Classical Finset

namespace Mod2p

/-- The parity `⟨u, x⟩ mod 2`. -/
def par {n : ℕ} (u : Fin n → ℤ) (x : BVec n) : ZMod 2 := ((∑ i, u i * ((x i : ℕ) : ℤ) : ℤ) : ZMod 2)

theorem par_add {n : ℕ} (u v : Fin n → ℤ) (x : BVec n) : par (u + v) x = par u x + par v x := by
  unfold par
  push_cast
  rw [← Finset.sum_add_distrib]
  congr 1
  funext i
  simp only [Pi.add_apply]
  push_cast
  ring

/-- The odd-parity gate `[⟨u, x⟩ odd]` as an element of `ℤ_p`. -/
noncomputable def oddG (p : ℕ) {n : ℕ} (u : Fin n → ℤ) (x : BVec n) : ZMod p :=
  if par u x = 1 then 1 else 0

/-- `[a = 1][b = 1] = ([a = 1] + [b = 1] − [a + b = 1]) / 2` for `a, b ∈ ℤ_2`, in a ring where `2` is a unit. -/
theorem bit_mul {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) (a b : ZMod 2) :
    (if a = 1 then (1 : R) else 0) * (if b = 1 then 1 else 0) =
      ↑h2.unit⁻¹ * ((if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) - (if a + b = 1 then 1 else 0)) := by
  have hu : (↑h2.unit⁻¹ : R) * 2 = 1 := by
    have := h2.unit.inv_mul
    rwa [IsUnit.unit_spec] at this
  have hz : ∀ b : ZMod 2, b ≠ 1 → b = 0 := by decide
  by_cases ha : a = 1 <;> by_cases hb : b = 1
  · have hab : ¬ a + b = 1 := by rw [ha, hb]; decide
    rw [ite_eq_left ha, ite_eq_left hb, ite_eq_right hab]
    linear_combination -hu
  · have hab : a + b = 1 := by rw [ha, hz b hb]; decide
    rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left hab]
    ring
  · have hab : a + b = 1 := by rw [hz a ha, hb]; decide
    rw [ite_eq_right ha, ite_eq_left hb, ite_eq_left hab]
    ring
  · have hab : ¬ a + b = 1 := by rw [hz a ha, hz b hb]; decide
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hab]
    ring

/-- **The product of two odd-parity gates** over `ℤ_p`, when `2` is a unit. -/
theorem oddG_mul {p n : ℕ} (h2 : IsUnit (2 : ZMod p)) (u v : Fin n → ℤ) (x : BVec n) :
    oddG p u x * oddG p v x = ↑h2.unit⁻¹ * (oddG p u x + oddG p v x - oddG p (u + v) x) := by
  unfold oddG
  rw [par_add]
  exact bit_mul h2 _ _

/-- `f` is a constant plus a combination of at most `N` odd-parity gates. -/
def Comb (p n N : ℕ) (f : BVec n → ZMod p) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c₀ : ZMod p) (c : ι → ZMod p) (u : ι → Fin n → ℤ),
    Fintype.card ι ≤ N ∧ ∀ x, f x = c₀ + ∑ k, c k * oddG p (u k) x

theorem Comb.const {p n : ℕ} (c₀ : ZMod p) : Comb p n 0 (fun _ => c₀) :=
  ⟨Empty, inferInstance, c₀, Empty.elim, Empty.elim, by simp, fun _ => by simp⟩

theorem Comb.gate {p n : ℕ} (u : Fin n → ℤ) : Comb p n 1 (fun x => oddG p u x) :=
  ⟨Unit, inferInstance, 0, fun _ => 1, fun _ => u, by simp, fun _ => by simp⟩

theorem Comb.mono {p n N M : ℕ} {f : BVec n → ZMod p} (hNM : N ≤ M) (hf : Comb p n N f) : Comb p n M f := by
  obtain ⟨ι, hι, c₀, c, u, hcard, h⟩ := hf
  exact ⟨ι, hι, c₀, c, u, hcard.trans hNM, h⟩

theorem Comb.congr_fun {p n N : ℕ} {f g : BVec n → ZMod p} (hf : Comb p n N f) (h : ∀ x, f x = g x) :
    Comb p n N g := by
  obtain ⟨ι, hι, c₀, c, u, hc, hf⟩ := hf
  exact ⟨ι, hι, c₀, c, u, hc, fun x => (h x).symm.trans (hf x)⟩

theorem Comb.add {p n N M : ℕ} {f g : BVec n → ZMod p} (hf : Comb p n N f) (hg : Comb p n M g) :
    Comb p n (N + M) (fun x => f x + g x) := by
  obtain ⟨ι, hι, c₀, c, u, hc, hf⟩ := hf
  obtain ⟨κ, hκ, d₀, d, v, hd, hg⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, c₀ + d₀, Sum.elim c d, Sum.elim u v, ?_, fun x => ?_⟩
  · rw [Fintype.card_sum]
    omega
  · dsimp only
    rw [hf x, hg x, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring

theorem Comb.smul {p n N : ℕ} {f : BVec n → ZMod p} (a : ZMod p) (hf : Comb p n N f) :
    Comb p n N (fun x => a * f x) := by
  obtain ⟨ι, hι, c₀, c, u, hc, hf⟩ := hf
  refine ⟨ι, hι, a * c₀, fun k => a * c k, u, hc, fun x => ?_⟩
  dsimp only
  rw [hf x, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem Comb.sub_const {p n N : ℕ} {f : BVec n → ZMod p} (b : ZMod p) (hf : Comb p n N f) :
    Comb p n N (fun x => f x - b) :=
  ((hf.add (Comb.const (-b))).mono (by omega)).congr_fun (fun x => by ring)

theorem Comb.const_sub {p n N : ℕ} {f : BVec n → ZMod p} (b : ZMod p) (hf : Comb p n N f) :
    Comb p n N (fun x => b - f x) :=
  (((hf.smul (-1)).add (Comb.const b)).mono (by omega)).congr_fun (fun x => by ring)

/-- The product of two gate combinations, as a combination: with `t = 1/2`,
`(∑ c_k h_k)(∑ d_l h'_l) = t (∑ d) (∑ c_k h_k) + t (∑ c) (∑ d_l h'_l) − t ∑_{k,l} c_k d_l h''_{kl}`. -/
theorem sum_mul_sum_oddG {p n : ℕ} (h2 : IsUnit (2 : ZMod p)) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ZMod p) (u : ι → Fin n → ℤ) (d : κ → ZMod p) (v : κ → Fin n → ℤ) (x : BVec n) :
    (∑ k, c k * oddG p (u k) x) * (∑ l, d l * oddG p (v l) x) =
      ↑h2.unit⁻¹ * (∑ l, d l) * (∑ k, c k * oddG p (u k) x) +
        ↑h2.unit⁻¹ * (∑ k, c k) * (∑ l, d l * oddG p (v l) x) -
          ↑h2.unit⁻¹ * ∑ k, ∑ l, c k * d l * oddG p (u k + v l) x := by
  rw [Finset.sum_mul_sum]
  have hterm : ∀ k l, c k * oddG p (u k) x * (d l * oddG p (v l) x) =
      ↑h2.unit⁻¹ * (d l * (c k * oddG p (u k) x)) + ↑h2.unit⁻¹ * (c k * (d l * oddG p (v l) x)) -
        ↑h2.unit⁻¹ * (c k * d l * oddG p (u k + v l) x) := fun k l => by
    rw [show c k * oddG p (u k) x * (d l * oddG p (v l) x) = c k * d l * (oddG p (u k) x * oddG p (v l) x) by ring,
      oddG_mul h2]
    ring
  have hDA : (∑ l, d l) * (∑ k, c k * oddG p (u k) x) = ∑ k, ∑ l, d l * (c k * oddG p (u k) x) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  have hCB : (∑ k, c k) * (∑ l, d l * oddG p (v l) x) = ∑ k, ∑ l, c k * (d l * oddG p (v l) x) := by
    rw [Finset.sum_mul_sum]
  rw [mul_assoc, hDA, mul_assoc, hCB, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => hterm k l

/-- **Products**: `N + M + N M` gates. -/
theorem Comb.mul {p n N M : ℕ} (h2 : IsUnit (2 : ZMod p)) {f g : BVec n → ZMod p} (hf : Comb p n N f)
    (hg : Comb p n M g) : Comb p n (N + M + N * M) (fun x => f x * g x) := by
  obtain ⟨ι, hι, c₀, c, u, hc, hf⟩ := hf
  obtain ⟨κ, hκ, d₀, d, v, hd, hg⟩ := hg
  refine ⟨(ι ⊕ κ) ⊕ (ι × κ), inferInstance, c₀ * d₀,
    Sum.elim (Sum.elim (fun k => (d₀ + ↑h2.unit⁻¹ * ∑ l, d l) * c k)
      (fun l => (c₀ + ↑h2.unit⁻¹ * ∑ k, c k) * d l)) (fun kl => -(↑h2.unit⁻¹ * (c kl.1 * d kl.2))),
    Sum.elim (Sum.elim u v) (fun kl => u kl.1 + v kl.2), ?_, fun x => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
    have := Nat.mul_le_mul hc hd
    omega
  · dsimp only
    rw [hf x, hg x, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    obtain ⟨X, hX⟩ : ∃ X, X = d₀ + ↑h2.unit⁻¹ * ∑ l, d l := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = c₀ + ↑h2.unit⁻¹ * ∑ k, c k := ⟨_, rfl⟩
    rw [← hX, ← hY]
    have e1 : ∑ k, X * c k * oddG p (u k) x = X * ∑ k, c k * oddG p (u k) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ l, Y * d l * oddG p (v l) x = Y * ∑ l, d l * oddG p (v l) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e3 : ∑ k, ∑ l, -(↑h2.unit⁻¹ * (c k * d l)) * oddG p (u k + v l) x =
        -(↑h2.unit⁻¹ * ∑ k, ∑ l, c k * d l * oddG p (u k + v l) x) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, e3, add_mul, mul_add, mul_add, sum_mul_sum_oddG h2, hX, hY]
    ring

/-- `B(N, 0) = 0`, `B(N, d + 1) = B + N + B N`, so that `B(N, d) + 1 = (N + 1)^d` (`powBound_add_one`). -/
def powBound (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => powBound N d + N + powBound N d * N

theorem powBound_add_one (N d : ℕ) : powBound N d + 1 = (N + 1) ^ d := by
  induction d with
  | zero => simp [powBound]
  | succ d ih =>
    rw [pow_succ, ← ih]
    simp only [powBound]
    ring

/-- **Powers**: `f^d` is a combination of at most `B(N, d) < (N + 1)^d` gates. -/
theorem Comb.pow {p n N : ℕ} (h2 : IsUnit (2 : ZMod p)) {f : BVec n → ZMod p} (hf : Comb p n N f) :
    ∀ d : ℕ, Comb p n (powBound N d) (fun x => f x ^ d)
  | 0 => (Comb.const 1).congr_fun (fun x => by simp)
  | d + 1 => ((Comb.pow h2 hf d).mul h2 hf).congr_fun (fun x => (pow_succ _ _).symm)

end Mod2p

end EpRigidity
