import EpRigidity.Proofs.IP2

/-!
# I.15: a threshold analogue of Razborov–Smolensky

Over `K = \overline{𝔽_p}` take a primitive `q`-th root of unity `ω` (`gcd(p,q) = 1`).  Then
`W = (ω^{⟨x,y⟩}) = M_ω^{⊗k}` with `M_ω = [[1,1],[1,ω]]` nondegenerate, and
`W = ω^{c₀} J + ∑_{c ≠ c₀} (ω^c - ω^{c₀}) M_{g_c}`.  MOD_p∘THR circuits for the `g_c` give
depth-2 decompositions of the `M_{g_c}` over `𝔽_p` (I.11, I.12), base-changed to `K`; I.5 for `W`
gives the bound.
-/

open Matrix

namespace EpRigidity

/-- MOD_p∘G circuits give depth-2 decompositions over `𝔽_p` (I.12 + I.11 (iv)). -/
theorem mod_depth2 {k s p : ℕ} (hp : p.Prime) (bk : BKind) (Bm : ℝ) (hBm : 0 ≤ Bm)
    (hB : ∀ (L : Fin s → AffForm k) (T : Finset (Fin s)), T.card ≤ p - 1 →
      ∃ D' : Depth2 (ZMod p) (BVec k) (BVec k),
        D'.matrix = commMat (ZMod p) (fun x y => ∀ j ∈ T, bk.gate (L j) x y) ∧
        D'.cost ≤ 2 ^ k * Bm)
    {f : BVec k → BVec k → Prop} (h : ModComputes p bk s f) :
    ∃ D : Depth2 (ZMod p) (BVec k) (BVec k), D.matrix = commMat (ZMod p) f ∧
      D.cost ≤ ((s : ℝ) + 1) ^ (p - 1) * (2 ^ k * Bm) := by
  haveI := Fact.mk hp
  obtain ⟨a, A, L, hf⟩ := h
  obtain ⟨P, hdeg, hml, hcard, hev⟩ := I_12_holds p s a A
  obtain ⟨DM, hDm, hDc⟩ := poly_depth2 (fun j => bk.gate (L j)) (2 ^ k * Bm) (p - 1)
    (fun T hT => hB L T hT) P hdeg hml
  refine ⟨DM, ?_, ?_⟩
  · rw [hDm]
    ext x y
    rw [Matrix.of_apply]
    classical
    have key : ∀ j, (if bk.gate (L j) x y then (1 : ZMod p) else 0) =
        (((if bk.gate (L j) x y then (1 : Fin 2) else 0 : Fin 2) : ℕ) : ZMod p) := fun j => by
      split_ifs <;> simp
    have hfx := hf x y
    simp only [key] at hfx ⊢
    rw [← hev (fun j => if bk.gate (L j) x y then 1 else 0)]
    simp only [commMat, Matrix.of_apply]
    by_cases hI : f x y
    · rw [if_pos hI, if_pos (hfx.mp hI)]
    · rw [if_neg hI, if_neg (fun h => hI (hfx.mpr h))]
  · have hcard' : (P.support.card : ℝ) ≤ ((s : ℝ) + 1) ^ (p - 1) := by exact_mod_cast hcard
    exact hDc.trans (mul_le_mul_of_nonneg_right hcard' (mul_nonneg (by positivity) hBm))

theorem commMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (g : BVec m → BVec m → Prop) : (commMat R g).map f = commMat S g := by
  ext x y
  simp only [commMat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem depth2_map_cost {K S : Type*} [CommRing K] [CommRing S] {α β : Type*} [Fintype α]
    [Fintype β] (f : K →+* S) (hf : Function.Injective f) (D : Depth2 K α β) :
    (D.map f).cost = D.cost := by
  rw [cost_eq_costq_half, depth2_map_costq f hf, ← cost_eq_costq_half]

theorem matM_apply_pow {R : Type*} [CommRing R] (φ : R) (a b : Fin 2) :
    matM R φ a b = φ ^ ((a : ℕ) * (b : ℕ)) := by
  fin_cases a <;> fin_cases b <;> simp [matM]

theorem kronProd_matM_apply {R : Type*} [CommRing R] (φ : R) (m : ℕ) (x y : BVec m) :
    kronProd (fun _ : Fin m => matM R φ) x y = φ ^ ip x y := by
  simp only [kronProd, Matrix.of_apply, matM_apply_pow, ip]
  rw [Finset.prod_pow_eq_pow_sum]

theorem nondeg_matM {K : Type*} [Field K] {φ : K} (h0 : φ ≠ 0) (h1 : φ ≠ 1) :
    Nondeg2 (matM K φ) := by
  refine ⟨fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [matM, h0]
  · rw [matM, Matrix.det_fin_two_of]
    have : (1 : K) * φ - 1 * 1 = φ - 1 := by ring
    rw [this]
    exact sub_ne_zero.mpr h1

/-- A primitive `q`-th root of unity in `\overline{𝔽_p}` for `gcd(p, q) = 1`. -/
theorem exists_primRoot (p q : ℕ) [Fact p.Prime] (hq : 0 < q) (hpq : Nat.Coprime p q) :
    ∃ ω : AlgebraicClosure (ZMod p), IsPrimitiveRoot ω q := by
  haveI : NeZero ((q : ℕ) : AlgebraicClosure (ZMod p)) := ⟨by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p]
    intro h
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hpq (dvd_refl p) h)⟩
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root
    (Polynomial.cyclotomic q (AlgebraicClosure (ZMod p)))
    (Polynomial.degree_cyclotomic_pos q _ hq).ne'
  exact ⟨ω, Polynomial.isRoot_cyclotomic_iff.mp hω⟩

/-- `ω^{⟨x,y⟩} = ω^{c₀} + ∑_{c ≠ c₀} (ω^c - ω^{c₀}) [⟨x,y⟩ ≡ c]`. -/
theorem W_entry {K : Type*} [CommRing K] {q : ℕ} [NeZero q] {ω : K} (hω : ω ^ q = 1) {k : ℕ}
    (x y : BVec k) (c₀ : ZMod q) :
    ω ^ c₀.val + ∑ c ∈ Finset.univ.erase c₀,
        (ω ^ c.val - ω ^ c₀.val) * commMat K (@gModb k q c) x y = ω ^ ip x y := by
  have hpow : ω ^ ip x y = ω ^ ((ip x y : ℕ) : ZMod q).val := by
    rw [ZMod.val_natCast]
    conv_lhs => rw [← Nat.mod_add_div (ip x y) q, pow_add, pow_mul, hω, one_pow, mul_one]
  rw [hpow]
  simp only [commMat, Matrix.of_apply]
  by_cases hr : ((ip x y : ℕ) : ZMod q) = c₀
  · rw [Finset.sum_eq_zero, hr, add_zero]
    intro c hc
    have hc' : c ≠ c₀ := Finset.ne_of_mem_erase hc
    rw [if_neg (show ¬ gModb c x y from fun h => hc' (by unfold gModb at h; rw [← h, hr])),
      mul_zero]
  · rw [Finset.sum_eq_single ((ip x y : ℕ) : ZMod q)]
    · rw [if_pos (show gModb ((ip x y : ℕ) : ZMod q) x y from rfl), mul_one]
      ring
    · intro c _ hc
      rw [if_neg (show ¬ gModb c x y from fun h => hc (by unfold gModb at h; rw [h])), mul_zero]
    · intro h
      exact absurd (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩) h

/-- **I.15 holds.** -/
theorem I_15_holds : I_15 := by
  intro hPP p q _ hp hq hpq k _ s hs c₀
  haveI := Fact.mk hp
  obtain ⟨ω, hω⟩ := exists_primRoot p q (by omega) hpq
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hω1 : ω ≠ 1 := hω.ne_one (by omega)
  have hf : Function.Injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) :=
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  have hDc : ∀ c, ∃ D : Depth2 (AlgebraicClosure (ZMod p)) (BVec k) (BVec k),
      D.matrix = commMat (AlgebraicClosure (ZMod p)) (@gModb k q c) ∧
      D.cost ≤ ((s c : ℝ) + 1) ^ (p - 1) * (2 ^ k * ((k : ℝ) + 2) ^ (p - 1)) := by
    intro c
    obtain ⟨D, hm, hc⟩ := mod_depth2 hp BKind.thr (((k : ℝ) + 2) ^ (p - 1)) (by positivity)
      (fun L T hT => and_thr_depth2_le (ZMod p) L T hT) (hs c)
    refine ⟨D.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), ?_, ?_⟩
    · rw [depth2_map_matrix, hm, commMat_map]
    · rw [depth2_map_cost _ hf]
      exact hc
  choose Dg hDgm hDgc using hDc
  obtain ⟨DS, hSm, hSc⟩ := Depth2.exists_sum (Finset.univ.erase c₀)
    (fun c => (Dg c).smul (ω ^ c.val - ω ^ c₀.val))
  have hWm : (((Depth2.ones : Depth2 (AlgebraicClosure (ZMod p)) (BVec k) (BVec k)).smul
      (ω ^ c₀.val)).add DS).matrix = kronProd (fun _ : Fin k => matM _ ω) := by
    rw [Depth2.add_matrix, Depth2.smul_matrix, Depth2.ones_matrix, hSm]
    ext x y
    rw [kronProd_matM_apply, ← W_entry hω.pow_eq_one x y c₀]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Depth2.smul_matrix, hDgm,
      onesMat, Matrix.of_apply, smul_eq_mul, mul_one]
  have h5 := (I_5_holds hPP (AlgebraicClosure (ZMod p)) k (fun _ => matM _ ω)
    (fun _ => nondeg_matM hω0 hω1) _ hWm).1
  rw [rpow_Ed2] at h5
  have hc1 := ones_cost_BVec (R := AlgebraicClosure (ZMod p)) k
  have hc2 := Depth2.smul_cost (ω ^ c₀.val)
    (Depth2.ones : Depth2 (AlgebraicClosure (ZMod p)) (BVec k) (BVec k))
  have hc3 := Depth2.add_cost ((Depth2.ones : Depth2 (AlgebraicClosure (ZMod p)) (BVec k)
    (BVec k)).smul (ω ^ c₀.val)) DS
  have hc4 : ∑ c ∈ Finset.univ.erase c₀, ((Dg c).smul (ω ^ c.val - ω ^ c₀.val)).cost ≤
      ∑ c ∈ Finset.univ.erase c₀, ((s c : ℝ) + 1) ^ (p - 1) * (2 ^ k * ((k : ℝ) + 2) ^ (p - 1)) :=
    Finset.sum_le_sum fun c _ => (Depth2.smul_cost _ _).trans (hDgc c)
  have hc5 : ∑ c ∈ Finset.univ.erase c₀,
      ((s c : ℝ) + 1) ^ (p - 1) * (2 ^ k * ((k : ℝ) + 2) ^ (p - 1)) =
      2 ^ k * ∑ c ∈ Finset.univ.erase c₀, ((s c : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hcost : (((Depth2.ones : Depth2 (AlgebraicClosure (ZMod p)) (BVec k) (BVec k)).smul
      (ω ^ c₀.val)).add DS).cost ≤ 2 ^ k * (1 + ∑ c ∈ Finset.univ.erase c₀,
        ((s c : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)) := by
    rw [mul_add, mul_one, ← hc5]
    linarith
  have := le_of_mul_le_mul_left (h5.trans hcost) (by positivity)
  linarith

/-- **I.15, "at least two hard", holds.** -/
theorem I_15_two_holds : I_15_two := by
  intro hPP p q hp hq hpq k hk s hs
  haveI : NeZero q := ⟨by omega⟩
  let v : ZMod q → ℝ := fun c => ((s c : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1)
  obtain ⟨c₁, -, hc₁⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hne : (Finset.univ.erase c₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
    omega
  obtain ⟨c₂, hc₂mem, hc₂⟩ := Finset.exists_max_image (Finset.univ.erase c₁) v hne
  have h15 := I_15_holds hPP p q hp hq hpq k hk s hs c₁
  have hsum : ∑ c ∈ Finset.univ.erase c₁, v c ≤ (Finset.univ.erase c₁).card • v c₂ :=
    Finset.sum_le_card_nsmul _ _ _ hc₂
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hsum
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hq1] at hsum
  have hqpos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h2 : ((2 : ℝ) ^ (gam2 * k) - 1) / (q - 1) ≤ v c₂ := by
    rw [div_le_iff₀ hqpos]
    have : ∑ c ∈ Finset.univ.erase c₁, v c =
        ∑ c ∈ Finset.univ.erase c₁, ((s c : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1) := rfl
    linarith
  refine ⟨c₁, c₂, (Finset.ne_of_mem_erase hc₂mem).symm, ?_, h2⟩
  exact h2.trans (hc₁ c₂ (Finset.mem_univ _))

/-- Fixing the residue bits `w` of a threshold gate on `(x, y, w)`. -/
def AffFormX.fix {k nb : ℕ} (L : AffFormX k nb) (w : Fin nb → Fin 2) : AffForm k :=
  ⟨L.a, L.b, L.t - ∑ i, L.e i * ((w i : ℕ) : ℝ)⟩

theorem AffFormX.fix_THR {k nb : ℕ} (L : AffFormX k nb) (w : Fin nb → Fin 2) (x y : BVec k) :
    (L.fix w).THR x y ↔ L.THR x y w := by
  unfold AffFormX.fix AffForm.THR AffForm.lhs AffFormX.THR
  dsimp only
  constructor <;> intro h <;> linarith

/-- Binary representation of a residue in `⌈log₂ q⌉` bits. -/
theorem exists_bits {q : ℕ} [NeZero q] (c : ZMod q) :
    ∃ w : Fin (Nat.clog 2 q) → Fin 2, ((bitsVal w : ℕ) : ZMod q) = c := by
  have hlt : c.val < 2 ^ Nat.clog 2 q :=
    lt_of_lt_of_le (ZMod.val_lt c) (Nat.le_pow_clog (by norm_num) q)
  refine ⟨finFunctionFinEquiv.symm ⟨c.val, hlt⟩, ?_⟩
  have h := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm (⟨c.val, hlt⟩ : Fin (2 ^ _)))
  rw [Equiv.apply_symm_apply] at h
  have hb : bitsVal (finFunctionFinEquiv.symm (⟨c.val, hlt⟩ : Fin (2 ^ _))) = c.val := by
    unfold bitsVal
    rw [← h]
  rw [hb, ZMod.natCast_zmod_val]

/-- **I.15 for `G_q` holds.** -/
theorem I_15_G_holds : I_15_G := by
  intro hPP p q hp hq hpq k hk s hG
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨a, A, L, hf⟩ := hG
  have hs : ∀ c : ZMod q, ModComputes p BKind.thr s (@gModb k q c) := by
    intro c
    obtain ⟨w, hw⟩ := exists_bits c
    refine ⟨a, A, fun j => (L j).fix w, fun x y => ?_⟩
    have h1 : gModb c x y ↔ bigGb q x y w := by
      unfold gModb bigGb
      rw [hw]
    rw [h1, hf x y w]
    have h2 : ∀ j, (by classical exact if (L j).THR x y w then (1 : ZMod p) else 0) =
        (by classical exact if BKind.gate BKind.thr ((L j).fix w) x y then (1 : ZMod p) else 0) := by
      intro j
      classical
      by_cases h : (L j).THR x y w
      · rw [if_pos h, if_pos (show BKind.gate BKind.thr ((L j).fix w) x y from
          ((L j).fix_THR w x y).mpr h)]
      · rw [if_neg h, if_neg (show ¬ BKind.gate BKind.thr ((L j).fix w) x y from
          fun h' => h (((L j).fix_THR w x y).mp h'))]
    simp only [h2]
  have h15 := I_15_holds hPP p q hp hq hpq k hk (fun _ => s) hs 0
  have hcard : (Finset.univ.erase (0 : ZMod q)).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at h15
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hq1] at h15
  have hv : 1 ≤ ((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]))
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  nlinarith

/-- **I.15, converse, holds.** -/
theorem I_15_upper_holds : I_15_upper := by
  intro q k x y w
  unfold bigGb ip bitsVal
  push_cast
  rw [sub_eq_zero]

end EpRigidity
