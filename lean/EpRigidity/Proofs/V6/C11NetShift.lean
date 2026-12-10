import EpRigidity.Statements.S5C11
import EpRigidity.Proofs.V6.C11Core
import EpRigidity.Proofs.V6.C11NetPrice

/-!
# Networks that realize every cyclic shift: the core of Theorem 5.28 and Remark 5.30

Logarithms are to base two and indices run over `ℤ/n`. Let `G` be a multigraph with terminals
`a_0, …, a_{n−1}, t_0, …, t_{n−1}`, let `X` be a member of a class satisfying the price comparison
(Lemma 5.23), and let `x` be a placement of the vertices of `G` in `X`.

* `shift_sum_le` (the step "one shift" of the proof of Theorem 5.28, and Remark 5.30): if vertex
  tables with edge widths `q_e` contract to `∑_w e_w ⊗ e_{shift_s(w)}`, then
  `∑_j d(x_{a_j}, x_{t_{j+s}}) ≤ ∑_e q_e d(x_{src e}, x_{tgt e})`. The contraction is the product
  of the equality wires `EQ(a_j, t_{j+s})`, every external bit being an end of exactly one of them;
  its price is `∑_j d(x_{a_j}, x_{t_{j+s}})` by additivity and the normalization of a one-bit wire,
  and at most the right side by the price comparison. The tables are arbitrary.
* `NetShiftBound D b`: the conclusion of Theorem 5.28 for maximum degree `D` and wires of width
  `b`: for some `c > 0` and `n₀`, every multigraph of maximum degree at most `D` with `2n` distinct
  terminals, `n ≥ n₀`, realizing every cyclic shift with `b`-bit edges has at least `c n √(log n)`
  vertices.
* `netshift_width` (the core of Theorem 5.28 and of Remark 5.32 (1)): the price comparison and the
  conclusions of Lemma 5.25 (`PlaceConcl 𝒳`) give `NetShiftBound D b` for every `D` and `b ≥ 1`.
  Apply the conclusions of Lemma 5.25 to `G`, with degree bound `max D 1`, width `b` and the lists
  `A = (a_j)`, `B = (t_k)`. With `P₀ = |V| ≥ 2n` and `P` the least power of two at least `P₀`, the
  placement satisfies `S ≤ C b P / √(log P)` for the total wire length
  `S = ∑_e b d(x_{src e}, x_{tgt e})`, and `n⁻² ∑_{j,k} (d(x_{a_j}, x_{t_k}) − 1)² ≤ C P / (n log P)`;
  the per-shift inequalities give `∑_j d(x_{a_j}, x_{t_{j+s}}) ≤ S` for every `s`. With
  `C' = max(C, 1) b` these are the data of a `ShiftPlacement`, and the averaging argument gives
  `|V| > n √(log n) / (8C')` for `n ≥ 2`. The threshold `n₀ = max(P₁, 2)` ensures `|V| ≥ 2n ≥ P₁`,
  the size required by Lemma 5.25.

The conclusions of Lemma 5.25 hold for a class without ports by Lemma 5.27 (Theorem 5.28,
Remark 5.32), and under Weak ETH by Lemma 5.25 itself (Corollary 5.36).
-/

open Finset

namespace EpRigidity

namespace NetShift

/-- **The per-shift inequality** (Remark 5.30): for arbitrary vertex tables with edge widths `w`
whose contraction is `∑_w e_w ⊗ e_{shift_s(w)}`, and every placement `x` in a member of a class
satisfying the price comparison, `∑_j d(x_{a_j}, x_{t_{j+s}}) ≤ ∑_e w_e d(x_{src e}, x_{tgt e})`. -/
theorem shift_sum_le {𝒳 : Set PricedSpace} (hprice : INT_S71_price 𝒳) {X : PricedSpace}
    (hX : X ∈ 𝒳) {n : ℕ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : MGraph V E)
    (w : E → ℕ) (a t : Fin n → V) (s : Fin n)
    (N : Network G w (Fin n ⊕ Fin n) (Sum.elim a t)) (hN : N.contract = shiftTensor s)
    (x : V → X.pt) :
    ∑ j, X.dist (x (a j)) (x (t (j + s))) ≤
      ∑ e, (w e : ℝ) * X.dist (x (G.src e)) (x (G.tgt e)) := by
  have hb := NetPrice.bijective_shift s
  have h := hprice X hX V E (Fin n ⊕ Fin n) (Fin n) G w (Sum.elim a t) N x _ _ hb
    (hN.trans (NetPrice.shiftTensor_eq_eqProduct s))
  rw [NetPrice.price_eqProduct X _ _ _ hb] at h
  simpa using h

/-- The conclusion of Theorem 5.28 for maximum degree `D` and wires of width `b`: there are `c > 0`
and `n₀` such that for `n ≥ n₀` every multigraph of maximum degree at most `D` with `2n` distinct
terminals realizing every cyclic shift with `b`-bit edges has at least `c n √(log n)` vertices. -/
def NetShiftBound (D b : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : MGraph V E)
      (a t : Fin n → V), G.MaxDegLE D → Function.Injective (Sum.elim a t) →
      RealizesAllShifts G b a t → c * n * Real.sqrt (Real.logb 2 n) ≤ Fintype.card V

/-- **The network bound** (the core of Theorem 5.28, and of Remark 5.32 (1) for wires of width `b`):
the price comparison and the conclusions of Lemma 5.25 give `NetShiftBound D b` for every `D` and
every `b ≥ 1`. -/
theorem netshift_width {𝒳 : Set PricedSpace} (hprice : INT_S71_price 𝒳)
    (hplace : PlaceConcl 𝒳) (D b : ℕ) (hb : 1 ≤ b) : NetShiftBound D b := by
  unfold NetShiftBound
  obtain ⟨C, hC⟩ := hplace (max D 1)
  obtain ⟨P₁, hP₁⟩ := hC b hb
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  set C' : ℝ := max C 1 * b with hC'
  have hC'1 : 1 ≤ C' := by nlinarith
  have hCC' : C ≤ C' := le_trans (le_max_left _ _) (by nlinarith)
  refine ⟨1 / (8 * C'), by positivity, max P₁ 2, ?_⟩
  intro n hn V E _ _ _ _ G a t hdeg hinj hreal
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have : NeZero n := ⟨by omega⟩
  have hcard : 2 * n ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_sum, two_mul] using this
  have hdeg' : G.MaxDegLE (max D 1) := fun v => le_trans (hdeg v) (le_max_left _ _)
  have hw : ∀ e : E, (fun _ : E => b) e ≤ max D 1 * b :=
    fun e => Nat.le_mul_of_pos_left b (by omega)
  obtain ⟨X, hX, x, hS, hε⟩ := hP₁ V E G (fun _ => b) hdeg' hw (by omega)
  have hP0 : 1 ≤ Fintype.card V := by omega
  have hP1 : (1 : ℝ) ≤ (pow2Ceil (Fintype.card V) : ℝ) := by
    exact_mod_cast NetPrice.one_le_pow2Ceil _
  have hlogP : 0 ≤ Real.logb 2 (pow2Ceil (Fintype.card V) : ℝ) :=
    Real.logb_nonneg (by norm_num) hP1
  let f := ZMod.finEquiv n
  -- the mean square deviation, transported from `Fin n` to `ℤ/n`
  have hsum2 : ∑ j : ZMod n, ∑ k : ZMod n,
      (X.dist (x (a (f.symm j))) (x (t (f.symm k))) - 1) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (X.dist (x (a i)) (x (t j)) - 1) ^ 2 := by
    refine Fintype.sum_equiv f.symm.toEquiv _ _ (fun j => ?_)
    exact Fintype.sum_equiv f.symm.toEquiv _ _ (fun k => rfl)
  have hε' := hε n a t (by omega) (hinj.comp Sum.inl_injective) (hinj.comp Sum.inr_injective)
  let SP : ShiftPlacement n (Fintype.card V) C' :=
    { P := pow2Ceil (Fintype.card V)
      d := fun j k => X.dist (x (a (f.symm j))) (x (t (f.symm k)))
      S := ∑ e, (b : ℝ) * X.dist (x (G.src e)) (x (G.tgt e))
      hP := ⟨NetPrice.le_pow2Ceil _, NetPrice.pow2Ceil_le_two_mul hP0⟩
      hS := by
        have h1 : ∑ e, (b : ℝ) * X.dist (x (G.src e)) (x (G.tgt e)) ≤
            C * b * (pow2Ceil (Fintype.card V) : ℝ) /
              Real.sqrt (Real.logb 2 (pow2Ceil (Fintype.card V) : ℝ)) := hS
        refine le_trans h1 (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        rw [hC']
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
      hε := by
        rw [hsum2]
        refine le_trans hε' (div_le_div_of_nonneg_right ?_ (mul_nonneg (by positivity) hlogP))
        exact mul_le_mul_of_nonneg_right hCC' (by positivity)
      hshift := fun s => by
        obtain ⟨N, hN⟩ := hreal (f.symm s)
        have h1 := shift_sum_le hprice hX G (fun _ => b) a t (f.symm s) N hN x
        have h2 : ∑ j : ZMod n, X.dist (x (a (f.symm j))) (x (t (f.symm (j + s)))) =
            ∑ j : Fin n, X.dist (x (a j)) (x (t (j + f.symm s))) := by
          refine Fintype.sum_equiv f.symm.toEquiv _ _ (fun j => ?_)
          rw [map_add]
          rfl
        exact h2.trans_le h1 }
  exact (netshift_core n (Fintype.card V) C' hn2 hcard SP).le

end NetShift

end EpRigidity
