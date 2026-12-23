import EpRigidity.OVExt.SumDefs
import EpRigidity.OVExt.CC0

/-!
# Proofs: Theorem 6.10(c) of arXiv:2612.00720v7 for exact linear combinations of gates

As in the record's proof of Theorem 6.10(a) (`I_15_holds`), with `ω = e^{2πi/q} ∈ ℂ` in place of a
root of unity over `𝔽_p`: `W = (ω^{⟨x,y⟩}) = ω^{c*} J + ∑_{c ≠ c*} (ω^c - ω^{c*}) M_{g_c}` is a
Kronecker power of a nondegenerate `2 × 2` matrix (`rs_core_field`), and an exact real linear
combination of `s` gates of cost at most `2^k B` gives a decomposition of `M_{g_c}` of cost at most
`2^k (1 + sB)` (`sum_depth2`). For part (b), fixing the residue bits `w` turns a gate on
`(x, y, w)` into a gate on `(x, y)` of the same kind (`evalX_fix`).
-/

open Finset

namespace EpRigidity

namespace OVExt

open Classical

/-- The core of the record's proof of Theorem 6.10(a), over any field with a root of unity
`ω ≠ 1` of order dividing `q`. -/
theorem rs_core_field (hPP : PlanarPricesHyp) (K : Type) [Field K] (q : ℕ) [NeZero q] (ω : K)
    (hω : ω ^ q = 1) (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) (k : ℕ) (X : ZMod q → ℝ)
    (hDc : ∀ c, ∃ D : Depth2 K (BVec k) (BVec k),
      D.matrix = commMat K (@gModb k q c) ∧ D.cost ≤ 2 ^ k * X c)
    (c₀ : ZMod q) : (2 : ℝ) ^ (gam2 * k) - 1 ≤ ∑ c ∈ Finset.univ.erase c₀, X c := by
  choose Dg hDgm hDgc using hDc
  obtain ⟨DS, hSm, hSc⟩ := Depth2.exists_sum (Finset.univ.erase c₀)
    (fun c => (Dg c).smul (ω ^ c.val - ω ^ c₀.val))
  have hWm : (((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul (ω ^ c₀.val)).add DS).matrix =
      kronProd (fun _ : Fin k => matM _ ω) := by
    rw [Depth2.add_matrix, Depth2.smul_matrix, Depth2.ones_matrix, hSm]
    ext x y
    rw [kronProd_matM_apply, ← W_entry hω x y c₀]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Depth2.smul_matrix, hDgm,
      onesMat, Matrix.of_apply, smul_eq_mul, mul_one]
  have h5 := (I_5_holds hPP K k (fun _ => matM _ ω) (fun _ => nondeg_matM hω0 hω1) _ hWm).1
  rw [rpow_Ed2] at h5
  have hc1 := ones_cost_BVec (R := K) k
  have hc2 := Depth2.smul_cost (ω ^ c₀.val) (Depth2.ones : Depth2 K (BVec k) (BVec k))
  have hc3 := Depth2.add_cost ((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul (ω ^ c₀.val)) DS
  have hc4 : ∑ c ∈ Finset.univ.erase c₀, ((Dg c).smul (ω ^ c.val - ω ^ c₀.val)).cost ≤
      ∑ c ∈ Finset.univ.erase c₀, 2 ^ k * X c :=
    Finset.sum_le_sum fun c _ => (Depth2.smul_cost _ _).trans (hDgc c)
  have hc5 : ∑ c ∈ Finset.univ.erase c₀, 2 ^ k * X c =
      2 ^ k * ∑ c ∈ Finset.univ.erase c₀, X c := by
    rw [Finset.mul_sum]
  have hcost : (((Depth2.ones : Depth2 K (BVec k) (BVec k)).smul (ω ^ c₀.val)).add DS).cost ≤
      2 ^ k * (1 + ∑ c ∈ Finset.univ.erase c₀, X c) := by
    rw [mul_add, mul_one, ← hc5]
    linarith
  have := le_of_mul_le_mul_left (h5.trans hcost) (by positivity)
  linarith

/-- An exact real linear combination of `s` gates of cost at most `2^k B` computing `f` gives a
decomposition of `M_f` of cost at most `2^k (1 + sB)`. -/
theorem sum_depth2 {k s : ℕ} (ks : Set GateKind) (B : ℝ)
    (hB : ∀ g ∈ ks, ∀ L : AffForm k, ∃ D : Depth2 ℝ (BVec k) (BVec k),
        D.matrix = Matrix.of (fun x y => g.eval L x y) ∧ D.cost ≤ 2 ^ k * B)
    {f : BVec k → BVec k → Prop} (h : SumComputes ks s (boolToReal f)) :
    ∃ D : Depth2 ℝ (BVec k) (BVec k), D.matrix = commMat ℝ f ∧ D.cost ≤ 2 ^ k * (1 + s * B) := by
  obtain ⟨c₀, c, g, L, hg, hf⟩ := h
  have hDj : ∀ j, ∃ D : Depth2 ℝ (BVec k) (BVec k),
      D.matrix = c j • Matrix.of (fun x y => (g j).eval (L j) x y) ∧ D.cost ≤ 2 ^ k * B := by
    intro j
    obtain ⟨D, hm, hc⟩ := hB (g j) (hg j) (L j)
    exact ⟨D.smul (c j), by rw [Depth2.smul_matrix, hm], (Depth2.smul_cost _ _).trans hc⟩
  choose Dj hDm hDc using hDj
  obtain ⟨DS, hSm, hSc⟩ := Depth2.exists_sum Finset.univ Dj
  refine ⟨((Depth2.ones : Depth2 ℝ (BVec k) (BVec k)).smul c₀).add DS, ?_, ?_⟩
  · rw [Depth2.add_matrix, Depth2.smul_matrix, Depth2.ones_matrix, hSm]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, hDm, onesMat,
      Matrix.of_apply, smul_eq_mul, mul_one]
    have hx := hf x y
    simp only [boolToReal] at hx
    simp only [commMat, Matrix.of_apply]
    rw [hx]
  · have hc1 := ones_cost_BVec (R := ℝ) k
    have hc2 := Depth2.smul_cost c₀ (Depth2.ones : Depth2 ℝ (BVec k) (BVec k))
    have hc3 := Depth2.add_cost ((Depth2.ones : Depth2 ℝ (BVec k) (BVec k)).smul c₀) DS
    have hc4 : ∑ j ∈ Finset.univ, (Dj j).cost ≤ ∑ _j : Fin s, 2 ^ k * B :=
      Finset.sum_le_sum fun j _ => hDc j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc4
    calc _ ≤ 2 ^ k + s * (2 ^ k * B) := by linarith
      _ = 2 ^ k * (1 + s * B) := by ring

/-- **Theorem 6.10(c), part (a), for exact linear combinations of gates**, from
`PlanarPricesHyp`. -/
theorem thm610_c_sum_holds : thm610_c_sum := by
  intro hPP q hq _ k _ s c₀
  have hq0 : q ≠ 0 := by omega
  have hprim := Complex.isPrimitiveRoot_exp q hq0
  have hω0 : Complex.exp (2 * Real.pi * Complex.I / q) ≠ 0 := Complex.exp_ne_zero _
  have hω1 := hprim.ne_one (by omega)
  have hf : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key : ∀ (ks : Set GateKind) (B : ℝ),
      (∀ g ∈ ks, ∀ L : AffForm k, ∃ D : Depth2 ℝ (BVec k) (BVec k),
        D.matrix = Matrix.of (fun x y => g.eval L x y) ∧ D.cost ≤ 2 ^ k * B) →
      (∀ c, SumComputes ks (s c) (boolToReal (@gModb k q c))) →
      (2 : ℝ) ^ (gam2 * k) - 1 ≤ ∑ c ∈ univ.erase c₀, (1 + (s c : ℝ) * B) := by
    intro ks B hB hs
    refine rs_core_field hPP ℂ q _ hprim.pow_eq_one hω0 hω1 k (fun c => 1 + (s c : ℝ) * B)
      (fun c => ?_) c₀
    obtain ⟨D, hm, hc⟩ := sum_depth2 ks B hB (hs c)
    refine ⟨D.map (algebraMap ℝ ℂ), ?_, ?_⟩
    · rw [depth2_map_matrix, hm, commMat_map]
    · rw [depth2_map_cost _ hf]
      exact hc
  have hpos : (0 : ℝ) ≤ 2 ^ k * ((k : ℝ) + 2) := by positivity
  have h1 : (2 : ℝ) ^ k ≤ 2 ^ k * ((k : ℝ) + 2) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · have := key {GateKind.thr} ((k : ℝ) + 2) (fun g hg L => by
      rw [Set.mem_singleton_iff] at hg
      subst hg
      obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.1 ℝ k L
      exact ⟨D, hm, hc⟩) hs
    refine this.trans (Finset.sum_le_sum fun c _ => ?_)
    have : (0 : ℝ) ≤ s c := Nat.cast_nonneg _
    nlinarith
  · have := key {GateKind.ethr} 1 (fun g hg L => by
      rw [Set.mem_singleton_iff] at hg
      subst hg
      obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.2.1 ℝ k L
      exact ⟨D, hm, by linarith⟩) hs
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun c _ => by ring))
  · have := key {GateKind.thr, GateKind.ethr, GateKind.relu} (2 * ((k : ℝ) + 2))
      (fun g hg L => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl
        · obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.1 ℝ k L
          exact ⟨D, hm, by linarith⟩
        · obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.2.1 ℝ k L
          exact ⟨D, hm, by linarith⟩
        · obtain ⟨-, D, -, hm, hc, -⟩ := I_11_holds.2.2.1 k L
          exact ⟨D, hm, by linarith⟩) hs
    refine this.trans (Finset.sum_le_sum fun c _ => ?_)
    have : (0 : ℝ) ≤ s c := Nat.cast_nonneg _
    nlinarith

/-- **Theorem 6.10(c), part (a), second sentence, for exact linear combinations of gates**, from
`PlanarPricesHyp`. -/
theorem thm610_c_sum_two_holds : thm610_c_sum_two := by
  intro hPP q hq _ k hk s
  exact ⟨fun hs => two_of_sum hq _ _ fun c₀ => (thm610_c_sum_holds hPP q hq k hk s c₀).1 hs,
    fun hs => two_of_sum hq _ _ fun c₀ => (thm610_c_sum_holds hPP q hq k hk s c₀).2.1 hs,
    fun hs => two_of_sum hq _ _ fun c₀ => (thm610_c_sum_holds hPP q hq k hk s c₀).2.2 hs⟩

/-- Fixing the residue bits `w` of a gate on `(x, y, w)` gives the gate of the same kind on
`(x, y)` with threshold `t - ⟨e, w⟩`. -/
theorem evalX_fix {k nb : ℕ} (g : GateKind) (L : AffFormX k nb) (w : Fin nb → Fin 2)
    (x y : BVec k) : g.evalX L x y w = g.eval (L.fix w) x y := by
  have hl : (L.fix w).lhs x y - (L.fix w).t = L.lhs x y w - L.t := by
    unfold AffFormX.fix AffForm.lhs AffFormX.lhs
    dsimp only
    ring
  cases g with
  | thr =>
    have e : (L.fix w).THR x y ↔ L.t ≤ L.lhs x y w := by
      unfold AffForm.THR
      constructor <;> intro h <;> linarith
    show (if L.t ≤ L.lhs x y w then (1 : ℝ) else 0) = (if (L.fix w).THR x y then 1 else 0)
    by_cases h : L.t ≤ L.lhs x y w
    · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h'))]
  | ethr =>
    have e : (L.fix w).ETHR x y ↔ L.lhs x y w = L.t := by
      unfold AffForm.ETHR
      constructor <;> intro h <;> linarith
    show (if L.lhs x y w = L.t then (1 : ℝ) else 0) = (if (L.fix w).ETHR x y then 1 else 0)
    by_cases h : L.lhs x y w = L.t
    · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h'))]
  | relu =>
    show max 0 (L.lhs x y w - L.t) = (L.fix w).ReLU x y
    unfold AffForm.ReLU
    rw [hl]

/-- Fixing the residue bits `w` of an exact linear combination of gates on `(x, y, w)`. -/
theorem sumComputesX_fix {k nb s : ℕ} {ks : Set GateKind}
    {f : BVec k → BVec k → (Fin nb → Fin 2) → ℝ} (h : SumComputesX ks s f) (w : Fin nb → Fin 2) :
    SumComputes ks s (fun x y => f x y w) := by
  obtain ⟨c₀, c, g, L, hg, hf⟩ := h
  refine ⟨c₀, c, g, fun j => (L j).fix w, hg, fun x y => ?_⟩
  simp only [evalX_fix] at hf
  exact hf x y w

/-- **Theorem 6.10(c), part (b), for exact linear combinations of gates**, from
`PlanarPricesHyp`. -/
theorem thm610_c_sum_b_holds : thm610_c_sum_b := by
  intro hPP q hq k hk s
  have : NeZero q := ⟨by omega⟩
  choose w hwc using fun c : ZMod q => exists_bits c
  have hfix : ∀ ks : Set GateKind, SumComputesX ks s (@bigGr k q) →
      ∀ c : ZMod q, SumComputes ks s (boolToReal (@gModb k q c)) := by
    intro ks h c
    have e : boolToReal (@gModb k q c) = fun x y => bigGr q x y (w c) := by
      funext x y
      have hiff : gModb c x y ↔ bigGb q x y (w c) := by
        unfold gModb bigGb
        rw [hwc c]
      simp only [boolToReal, bigGr]
      by_cases h : gModb c x y
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    rw [e]
    exact sumComputesX_fix h (w c)
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcard : (Finset.univ.erase (0 : ZMod q)).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have H := thm610_c_sum_holds hPP q hq k hk (fun _ => s) 0
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, hq1] at H
  exact ⟨fun h => H.1 (hfix _ h), fun h => H.2.1 (hfix _ h), fun h => H.2.2 (hfix _ h)⟩

end OVExt

end EpRigidity
