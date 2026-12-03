import EpRigidity.Proofs.V4.SCOpsToom
import EpRigidity.Proofs.V4.SCOpsConv
import EpRigidity.Proofs.SumAlgebra
import EpRigidity.Proofs.Ranked
import EpRigidity.Proofs.PaperIIProofs

/-!
# Subset convolution over a commutative ring in which `30` is a unit: the operation count

Let `R` be a commutative ring in which `30` is a unit, and let `Z`, `μ` be binary linear circuits for
the zeta and Möbius transforms on `BVec n` with at most `s` gates each (Theorem 5.9(b), from
`BB_F7_two`: `s ≤ C 2^n (1 + n)^{1/2+ε}`). The arithmetic circuit `scGates` (the ranked transform of
Björklund, Husfeldt, Kaski and Koivisto) consists of the following blocks:
* for `i = 0, …, n`, the block of `Z` applied to the layer `{T : |T| = i}` of `f`, which computes the
  ranked zeta transform `f̂(i, ·)`; and the same for `g`;
* for every `X`, Toom-3 at level `k = ⌈log₃(n + 1)⌉` applied to `∑_{i ≤ n} f̂(i, X) z^i` and
  `∑_{i ≤ n} ĝ(i, X) z^i`, whose coefficient `l` is `h_l(X) = ∑_{i ≤ l} f̂(i, X) ĝ(l − i, X)`;
* for `l = 0, …, n`, the block of `μ` applied to `h_l`.
By the identity of the ranked transform, `(f ∗ g)(S) = ∑_{X ⊆ S} (−1)^{|S|−|X|} h_{|S|}(X)` is the
output `S` of the `|S|`-th Möbius block. The circuit has at most
`2(n + 1)(3s + 2^n) + 2^n toomLen k + (n + 1)(3s + 2^n)` gates, with `toomLen k ≤ 31 · 5^k` and
`5^k ≤ 6 (1 + n)^{3/2}` (as `3^k ≤ 3(n + 1)` and `25 ≤ 27`); hence at most
`(9C + 189) 2^n (1 + n)^{3/2+ε}` gates.
-/

open Polynomial

namespace EpRigidity

namespace SCOps

/-! ## Numerical facts -/

theorem five_pow_clog_le (n : ℕ) :
    (5 : ℝ) ^ Nat.clog 3 (n + 1) ≤ 6 * (1 + n : ℝ) ^ ((3 : ℝ) / 2) := by
  have h3k : 3 ^ Nat.clog 3 (n + 1) ≤ 3 * (n + 1) := by
    rcases Nat.lt_or_ge 1 (n + 1) with h | h
    · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 3) h
      have hk1 := Nat.clog_pos (by norm_num : 1 < 3) h
      obtain ⟨k', hk'⟩ : ∃ k', Nat.clog 3 (n + 1) = k' + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hk1).symm⟩
      rw [hk'] at h1 ⊢
      simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h1
      rw [pow_succ]
      omega
    · have hn : n = 0 := by omega
      subst hn
      simp
  set k := Nat.clog 3 (n + 1)
  have h3k' : (3 : ℝ) ^ k ≤ 3 * (1 + n) := by
    have : ((3 ^ k : ℕ) : ℝ) ≤ ((3 * (n + 1) : ℕ) : ℝ) := by exact_mod_cast h3k
    push_cast at this
    linarith
  have h25 : (25 : ℝ) ^ k ≤ 27 * (1 + n : ℝ) ^ 3 := by
    calc (25 : ℝ) ^ k ≤ 27 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = ((3 : ℝ) ^ k) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (3 * (1 + n)) ^ 3 := pow_le_pow_left₀ (by positivity) h3k' 3
      _ = 27 * (1 + n) ^ 3 := by ring
  have hpos : (0 : ℝ) ≤ 6 * (1 + n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hsq : ((5 : ℝ) ^ k) ^ 2 ≤ (6 * (1 + n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
    have e1 : ((5 : ℝ) ^ k) ^ 2 = 25 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : ((1 + n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + n) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [e1, mul_pow, e2]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 + n by positivity) 3]
  exact le_of_sq_le_sq hsq hpos

theorem bsize_le_n {n : ℕ} (S : BVec n) : bsize S ≤ n := by
  unfold bsize
  calc ∑ i, (S i : ℕ) ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ => by have := (S i).isLt; omega
    _ = n := by simp

theorem mul_add_le_succ_mul {i n L : ℕ} (h : i ≤ n) : i * L + L ≤ (n + 1) * L := by
  nlinarith [Nat.mul_le_mul_right L h]

/-! ## The circuit -/

section Circuit

variable {R : Type} [CommRing R] {n : ℕ}

/-- The input `f = X ∘ inl`. -/
noncomputable def inpF (n : ℕ) : BVec n → MvPolynomial (BVec n ⊕ BVec n) R :=
  fun T => MvPolynomial.X (Sum.inl T)

/-- The input `g = X ∘ inr`. -/
noncomputable def inpG (n : ℕ) : BVec n → MvPolynomial (BVec n ⊕ BVec n) R :=
  fun U => MvPolynomial.X (Sum.inr U)

/-- The layer `{T : |T| = i}` of `f`, as operands. -/
def layerF (n i : ℕ) : BVec n → ASrc R (BVec n ⊕ BVec n) :=
  fun T => if bsize T = i then .var (Sum.inl T) else .const 0

/-- The layer `{U : |U| = i}` of `g`, as operands. -/
def layerG (n i : ℕ) : BVec n → ASrc R (BVec n ⊕ BVec n) :=
  fun U => if bsize U = i then .var (Sum.inr U) else .const 0

/-- An enumeration of `BVec n`. -/
noncomputable def enumX (n : ℕ) : List (BVec n) := List.ofFn (Fintype.equivFin (BVec n)).symm

theorem length_enumX (n : ℕ) : (enumX n).length = Fintype.card (BVec n) := by
  simp [enumX]

theorem enumX_get (X : BVec n) :
    (enumX n)[(Fintype.equivFin (BVec n) X : ℕ)]'(by
      rw [length_enumX]; exact (Fintype.equivFin (BVec n) X).isLt) = X := by
  simp [enumX]

/-- The polynomial `∑_{i ≤ n} f̂(i, X) z^i`. -/
noncomputable def polyR (f : BVec n → MvPolynomial (BVec n ⊕ BVec n) R) (X : BVec n) :
    (MvPolynomial (BVec n ⊕ BVec n) R)[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (rankedZeta f i X)

theorem coeff_polyR (f : BVec n → MvPolynomial (BVec n ⊕ BVec n) R) (X : BVec n) (i : ℕ) :
    (polyR f X).coeff i = if i < n + 1 then rankedZeta f i X else 0 := by
  simp only [polyR, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp

theorem coeff_mul_polyR (f g : BVec n → MvPolynomial (BVec n ⊕ BVec n) R) (X : BVec n) {l : ℕ}
    (hl : l ≤ n) : (polyR f X * polyR g X).coeff l =
      ∑ i ∈ Finset.range (l + 1), rankedZeta f i X * rankedZeta g (l - i) X := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [coeff_polyR, show i < n + 1 by omega, show l - i < n + 1 by omega, ↓reduceIte]

variable (Cz Cm : BinCircuit R (BVec n) (BVec n)) (u2 u3 : R) (k : ℕ)

/-- The number of gates of the block of a transform. -/
def lenC (C : BinCircuit R (BVec n) (BVec n)) : ℕ := 3 * C.gates.length + Fintype.card (BVec n)

/-- The first Toom input for `X`: `i ↦ f̂(i, X)` for `i ≤ n`. -/
noncomputable def inA (X : BVec n) : ℕ → ASrc R (BVec n ⊕ BVec n) :=
  fun i => if i ≤ n then convOut Cz (0 + i * lenC Cz) X else .const 0

/-- The second Toom input for `X`: `i ↦ ĝ(i, X)` for `i ≤ n`. -/
noncomputable def inB (X : BVec n) : ℕ → ASrc R (BVec n ⊕ BVec n) :=
  fun i => if i ≤ n then convOut Cz ((n + 1) * lenC Cz + i * lenC Cz) X else .const 0

/-- The position of the products. -/
def off3 : ℕ := (n + 1) * lenC Cz + (n + 1) * lenC Cz

/-- The position of the Möbius transforms. -/
def off4 : ℕ := off3 Cz + Fintype.card (BVec n) * toomLen k

/-- The input of the `l`-th Möbius transform: `X ↦ h_l(X)`, coefficient `l` of the product for
`X`. -/
noncomputable def inH (l : ℕ) (X : BVec n) : ASrc R (BVec n ⊕ BVec n) :=
  (toom u2 u3 k (off3 Cz + (Fintype.equivFin (BVec n) X : ℕ) * toomLen k) (inA Cz X)
    (inB Cz X)).2 l

/-- The zeta transforms of the layers of `f`. -/
noncomputable def blkZf : List (AGate R (BVec n ⊕ BVec n)) :=
  loopL (lenC Cz) (fun i o => conv Cz (layerF n i) o) 0 (List.range (n + 1))

/-- The zeta transforms of the layers of `g`. -/
noncomputable def blkZg : List (AGate R (BVec n ⊕ BVec n)) :=
  loopL (lenC Cz) (fun i o => conv Cz (layerG n i) o) ((n + 1) * lenC Cz) (List.range (n + 1))

/-- The products, one for each `X`. -/
noncomputable def blkT : List (AGate R (BVec n ⊕ BVec n)) :=
  loopL (toomLen k) (fun X o => (toom u2 u3 k o (inA Cz X) (inB Cz X)).1) (off3 Cz) (enumX n)

/-- The Möbius transforms. -/
noncomputable def blkM : List (AGate R (BVec n ⊕ BVec n)) :=
  loopL (lenC Cm) (fun l o => conv Cm (inH Cz u2 u3 k l) o) (off4 Cz k) (List.range (n + 1))

/-- The arithmetic circuit for the subset convolution. -/
noncomputable def scGates : List (AGate R (BVec n ⊕ BVec n)) :=
  blkZf Cz ++ (blkZg Cz ++ (blkT Cz u2 u3 k ++ blkM Cz Cm u2 u3 k))

theorem length_blockF : ∀ (i o : ℕ), (conv Cz (layerF (R := R) n i) o).length = lenC Cz :=
  fun _ _ => length_conv _ _ _

theorem length_blockG : ∀ (i o : ℕ), (conv Cz (layerG (R := R) n i) o).length = lenC Cz :=
  fun _ _ => length_conv _ _ _

theorem length_blockT : ∀ (X : BVec n) (o : ℕ),
    (toom u2 u3 k o (inA Cz X) (inB Cz X)).1.length = toomLen k :=
  fun _ _ => length_toom _ _ _ _ _ _

theorem length_blockM : ∀ (l o : ℕ), (conv Cm (inH Cz u2 u3 k l) o).length = lenC Cm :=
  fun _ _ => length_conv _ _ _

theorem length_blkZf : (blkZf Cz).length = (n + 1) * lenC Cz := by
  rw [blkZf, length_loopL (length_blockF Cz)]
  simp

theorem length_blkZg : (blkZg Cz).length = (n + 1) * lenC Cz := by
  rw [blkZg, length_loopL (length_blockG Cz)]
  simp

theorem length_blkT : (blkT Cz u2 u3 k).length = Fintype.card (BVec n) * toomLen k := by
  rw [blkT, length_loopL (length_blockT Cz u2 u3 k), length_enumX]

theorem length_blkM : (blkM Cz Cm u2 u3 k).length = (n + 1) * lenC Cm := by
  rw [blkM, length_loopL (length_blockM Cz Cm u2 u3 k)]
  simp

theorem length_scGates : (scGates Cz Cm u2 u3 k).length = off4 Cz k + (n + 1) * lenC Cm := by
  simp only [scGates, List.length_append, length_blkZf, length_blkZg, length_blkT, length_blkM,
    off4, off3]
  ring

theorem placed_parts :
    Placed (scGates Cz Cm u2 u3 k) 0 (blkZf Cz) ∧
      Placed (scGates Cz Cm u2 u3 k) ((n + 1) * lenC Cz) (blkZg Cz) ∧
      Placed (scGates Cz Cm u2 u3 k) (off3 Cz) (blkT Cz u2 u3 k) ∧
      Placed (scGates Cz Cm u2 u3 k) (off4 Cz k) (blkM Cz Cm u2 u3 k) := by
  have h : Placed (scGates Cz Cm u2 u3 k) 0
      (blkZf Cz ++ (blkZg Cz ++ (blkT Cz u2 u3 k ++ blkM Cz Cm u2 u3 k))) := placed_self _
  have h1 := h.right' (o' := (n + 1) * lenC Cz) (by rw [length_blkZf]; ring)
  have h2 := h1.right' (o' := off3 Cz) (by rw [length_blkZg]; rfl)
  have h3 := h2.right' (o' := off4 Cz k) (by rw [length_blkT]; rfl)
  exact ⟨h.left, h1.left, h2.left, h3⟩

/-! ## Well-formedness -/

theorem vvalid_inA (X : BVec n) {o : ℕ} (ho : off3 Cz ≤ o) : VValid o (inA Cz X) := by
  intro i
  unfold inA
  split_ifs with hi
  · have h1 : (convOut (κ := BVec n ⊕ BVec n) Cz (0 + i * lenC Cz) X).Valid
        (0 + i * lenC Cz + lenC Cz) := convOut_valid Cz _ X
    refine srcValid_mono h1 ?_
    have := mul_add_le_succ_mul (L := lenC Cz) hi
    unfold off3 at ho
    omega
  · trivial

theorem vvalid_inB (X : BVec n) {o : ℕ} (ho : off3 Cz ≤ o) : VValid o (inB Cz X) := by
  intro i
  unfold inB
  split_ifs with hi
  · have h1 : (convOut (κ := BVec n ⊕ BVec n) Cz ((n + 1) * lenC Cz + i * lenC Cz) X).Valid
        ((n + 1) * lenC Cz + i * lenC Cz + lenC Cz) := convOut_valid Cz _ X
    refine srcValid_mono h1 ?_
    have := mul_add_le_succ_mul (L := lenC Cz) hi
    unfold off3 at ho
    omega
  · trivial

theorem vvalid_inH (l : ℕ) {o : ℕ} (ho : off4 Cz k ≤ o) : VValid o (inH Cz u2 u3 k l) := by
  intro X
  set e := Fintype.equivFin (BVec n)
  have hv := (toom_valid u2 u3 k (off3 Cz + (e X : ℕ) * toomLen k) (inA Cz X) (inB Cz X)
    (vvalid_inA Cz X (by omega)) (vvalid_inB Cz X (by omega))).2 l
  refine srcValid_mono hv ?_
  have := mul_add_le_succ_mul (L := toomLen k)
    (show (e X : ℕ) ≤ Fintype.card (BVec n) - 1 by have := (e X).isLt; omega)
  have hc : Fintype.card (BVec n) - 1 + 1 = Fintype.card (BVec n) := by
    have := (e X).isLt
    omega
  rw [hc] at this
  unfold off4 at ho
  omega

theorem scGates_valid (hz : Cz.WF) (hm : Cm.WF) : BValid 0 (scGates Cz Cm u2 u3 k) := by
  unfold scGates
  refine BValid.append' (o' := (n + 1) * lenC Cz)
    (bvalid_loopL (length_blockF Cz) fun j _ => conv_valid hz fun T => ?_) ?_
    (by rw [length_blkZf]; ring)
  · unfold layerF
    split_ifs <;> trivial
  refine BValid.append' (o' := off3 Cz)
    (bvalid_loopL (length_blockG Cz) fun j _ => conv_valid hz fun T => ?_) ?_
    (by rw [length_blkZg]; rfl)
  · unfold layerG
    split_ifs <;> trivial
  refine BValid.append' (o' := off4 Cz k)
    (bvalid_loopL (length_blockT Cz u2 u3 k) fun j _ =>
      (toom_valid u2 u3 k _ _ _ (vvalid_inA Cz _ (by omega)) (vvalid_inB Cz _ (by omega))).1) ?_
    (by rw [length_blkT]; rfl)
  exact bvalid_loopL (length_blockM Cz Cm u2 u3 k) fun j _ =>
    conv_valid hm (vvalid_inH Cz u2 u3 k _ (by omega))

/-! ## The values -/

variable {Cz Cm u2 u3 k}

theorem val_zetaF (hG : WFg (scGates Cz Cm u2 u3 k)) (hz : Cz.WF)
    (hzm : Cz.matrix = zetaMat R n) {i : ℕ} (hi : i ≤ n) (X : BVec n) :
    asrcPolyR (evalAGatesR [] (scGates Cz Cm u2 u3 k)) (convOut Cz (0 + i * lenC Cz) X) =
      rankedZeta (inpF n) i X := by
  have hpl := Placed.loopL (length_blockF Cz) (placed_parts Cz Cm u2 u3 k).1 i (by simp; omega)
  simp only [List.getElem_range] at hpl
  rw [conv_spec hG hz hpl X, hzm]
  unfold rankedZeta
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [zetaMat_apply]
  unfold layerF inpF
  by_cases h1 : ∀ j, T j ≤ X j <;> by_cases h2 : bsize T = i <;> simp [h1, h2, asrcPolyR]

theorem val_zetaG (hG : WFg (scGates Cz Cm u2 u3 k)) (hz : Cz.WF)
    (hzm : Cz.matrix = zetaMat R n) {i : ℕ} (hi : i ≤ n) (X : BVec n) :
    asrcPolyR (evalAGatesR [] (scGates Cz Cm u2 u3 k))
        (convOut Cz ((n + 1) * lenC Cz + i * lenC Cz) X) =
      rankedZeta (inpG n) i X := by
  have hpl := Placed.loopL (length_blockG Cz) (placed_parts Cz Cm u2 u3 k).2.1 i (by simp; omega)
  simp only [List.getElem_range] at hpl
  rw [conv_spec hG hz hpl X, hzm]
  unfold rankedZeta
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [zetaMat_apply]
  unfold layerG inpG
  by_cases h1 : ∀ j, T j ≤ X j <;> by_cases h2 : bsize T = i <;> simp [h1, h2, asrcPolyR]

theorem vrep_inA (hG : WFg (scGates Cz Cm u2 u3 k)) (hz : Cz.WF)
    (hzm : Cz.matrix = zetaMat R n) (hk : n + 1 ≤ 3 ^ k) (X : BVec n) :
    VRep (evalAGatesR [] (scGates Cz Cm u2 u3 k)) (3 ^ k) (inA Cz X) (polyR (inpF n) X) := by
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · simp [inA, show ¬ i ≤ n by omega]
  · rw [coeff_polyR]
    unfold inA
    by_cases h : i ≤ n
    · simp only [h, show i < n + 1 by omega, ↓reduceIte]
      exact val_zetaF hG hz hzm h X
    · simp only [h, show ¬ i < n + 1 by omega, ↓reduceIte]
      simp [asrcPolyR]

theorem vrep_inB (hG : WFg (scGates Cz Cm u2 u3 k)) (hz : Cz.WF)
    (hzm : Cz.matrix = zetaMat R n) (hk : n + 1 ≤ 3 ^ k) (X : BVec n) :
    VRep (evalAGatesR [] (scGates Cz Cm u2 u3 k)) (3 ^ k) (inB Cz X) (polyR (inpG n) X) := by
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · simp [inB, show ¬ i ≤ n by omega]
  · rw [coeff_polyR]
    unfold inB
    by_cases h : i ≤ n
    · simp only [h, show i < n + 1 by omega, ↓reduceIte]
      exact val_zetaG hG hz hzm h X
    · simp only [h, show ¬ i < n + 1 by omega, ↓reduceIte]
      simp [asrcPolyR]

theorem vrep_toom (h2 : 2 * u2 = 1) (h3 : 3 * u3 = 1) (hG : WFg (scGates Cz Cm u2 u3 k))
    (hz : Cz.WF) (hzm : Cz.matrix = zetaMat R n) (hk : n + 1 ≤ 3 ^ k) (X : BVec n) :
    VRep (evalAGatesR [] (scGates Cz Cm u2 u3 k)) (2 * 3 ^ k)
      (toom u2 u3 k (off3 Cz + (Fintype.equivFin (BVec n) X : ℕ) * toomLen k) (inA Cz X)
        (inB Cz X)).2 (polyR (inpF n) X * polyR (inpG n) X) := by
  have hpl := Placed.loopL (length_blockT Cz u2 u3 k) (placed_parts Cz Cm u2 u3 k).2.2.1
    (Fintype.equivFin (BVec n) X) (by rw [length_enumX]; exact (Fintype.equivFin (BVec n) X).isLt)
  simp only [enumX_get] at hpl
  exact toom_spec h2 h3 hG k _ _ _ _ _ hpl (vrep_inA hG hz hzm hk X) (vrep_inB hG hz hzm hk X)

theorem val_out (h2 : 2 * u2 = 1) (h3 : 3 * u3 = 1) (hG : WFg (scGates Cz Cm u2 u3 k))
    (hz : Cz.WF) (hzm : Cz.matrix = zetaMat R n) (hm : Cm.WF) (hmm : Cm.matrix = mobiusMat R n)
    (hk : n + 1 ≤ 3 ^ k) (S : BVec n) :
    asrcPolyR (evalAGatesR [] (scGates Cz Cm u2 u3 k))
        (convOut Cm (off4 Cz k + bsize S * lenC Cm) S) =
      subsetConv (inpF n) (inpG n) S := by
  have hS : bsize S ≤ n := bsize_le_n S
  have hpl := Placed.loopL (length_blockM Cz Cm u2 u3 k) (placed_parts Cz Cm u2 u3 k).2.2.2 (bsize S)
    (by simp; omega)
  simp only [List.getElem_range] at hpl
  have hid := II_13_identity_holds (MvPolynomial (BVec n ⊕ BVec n) R) n (inpF n) (inpG n) S
  rw [conv_spec hG hm hpl S, hmm, hid]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hv := (vrep_toom h2 h3 hG hz hzm hk X).2 (bsize S)
  rw [show asrcPolyR (evalAGatesR [] (scGates Cz Cm u2 u3 k)) (inH Cz u2 u3 k (bsize S) X) =
    _ from hv, coeff_mul_polyR _ _ X hS, mobiusMat_apply]
  split_ifs <;> simp

end Circuit

end SCOps

/-! ## The operation count -/

open SCOps in
/-- **Proposition 5.16** (rings in which `30` is a unit), the operation count. -/
theorem unb_prop_sc_ops_holds : unb_prop_sc_ops := by
  intro hF7 ε hε
  obtain ⟨C8, hC8⟩ := II_8_cost_holds hF7 (1 / 2 + ε) (by linarith)
  refine ⟨9 * C8 + 189, fun R _ h30 n => ?_⟩
  obtain ⟨s, hs, ⟨Cz, hzwf, hzsize, hzm⟩, ⟨Cm, hmwf, hmsize, hmm⟩⟩ := hC8 R h30 n
  have h2u : IsUnit (2 : R) :=
    isUnit_of_mul_isUnit_left (y := (15 : R)) (by norm_num; exact h30)
  have h3u : IsUnit (3 : R) :=
    isUnit_of_mul_isUnit_left (y := (10 : R)) (by norm_num; exact h30)
  obtain ⟨u2, h2⟩ := h2u.exists_right_inv
  obtain ⟨u3, h3⟩ := h3u.exists_right_inv
  have hk : n + 1 ≤ 3 ^ Nat.clog 3 (n + 1) := Nat.le_pow_clog (by norm_num) _
  have h5 := five_pow_clog_le n
  set k := Nat.clog 3 (n + 1) with hkdef
  have hG : WFg (scGates Cz Cm u2 u3 k) := wfg_of_bvalid (scGates_valid Cz Cm u2 u3 k hzwf hmwf)
  refine ⟨scGates Cz Cm u2 u3 k, hG, ?_, fun S => ⟨off4 Cz k + bsize S * lenC Cm +
    3 * Cm.gates.length + Fintype.equivFin (BVec n) S, ?_, ?_⟩⟩
  · -- the number of gates
    have hcard : Fintype.card (BVec n) = 2 ^ n := by simp [BVec]
    have hzl : Cz.gates.length ≤ s := hzsize
    have hml : Cm.gates.length ≤ s := hmsize
    have hT := toomLen_le k
    have hlen : (scGates Cz Cm u2 u3 k).length ≤
        (n + 1) * (9 * s + 3 * 2 ^ n) + 2 ^ n * (31 * 5 ^ k) := by
      rw [length_scGates]
      simp only [off4, off3, lenC, hcard]
      calc (n + 1) * (3 * Cz.gates.length + 2 ^ n) + (n + 1) * (3 * Cz.gates.length + 2 ^ n) +
            2 ^ n * toomLen k + (n + 1) * (3 * Cm.gates.length + 2 ^ n)
          ≤ (n + 1) * (3 * s + 2 ^ n) + (n + 1) * (3 * s + 2 ^ n) + 2 ^ n * (31 * 5 ^ k) +
            (n + 1) * (3 * s + 2 ^ n) := by gcongr
        _ = (n + 1) * (9 * s + 3 * 2 ^ n) + 2 ^ n * (31 * 5 ^ k) := by ring
    have hlenR : ((scGates Cz Cm u2 u3 k).length : ℝ) ≤
        (n + 1) * (9 * s + 3 * 2 ^ n) + 2 ^ n * (31 * 5 ^ k) := by exact_mod_cast hlen
    have hn1 : (1 : ℝ) ≤ 1 + n := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
    have hP : (1 + n : ℝ) ^ (3 / 2 + ε) = (1 + n) * (1 + n) ^ (1 / 2 + ε) := by
      rw [show (3 / 2 + ε : ℝ) = 1 + (1 / 2 + ε) by ring, Real.rpow_add (by linarith),
        Real.rpow_one]
    have hP1 : (1 + n : ℝ) ≤ (1 + n) ^ (3 / 2 + ε) := by
      calc (1 + n : ℝ) = (1 + n) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hP2 : (1 + n : ℝ) ^ ((3 : ℝ) / 2) ≤ (1 + n) ^ (3 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hsR : (s : ℝ) ≤ C8 * 2 ^ n * (1 + n) ^ (1 / 2 + ε) := hs
    calc ((scGates Cz Cm u2 u3 k).length : ℝ)
        ≤ (n + 1) * (9 * s + 3 * 2 ^ n) + 2 ^ n * (31 * 5 ^ k) := hlenR
      _ = 9 * ((1 + n) * s) + 3 * 2 ^ n * (1 + n) + 31 * 2 ^ n * 5 ^ k := by ring
      _ ≤ 9 * ((1 + n) * (C8 * 2 ^ n * (1 + n) ^ (1 / 2 + ε))) +
            3 * 2 ^ n * (1 + n) ^ (3 / 2 + ε) + 31 * 2 ^ n * (6 * (1 + n) ^ ((3 : ℝ) / 2)) := by
          gcongr
      _ = 9 * C8 * 2 ^ n * ((1 + n) * (1 + n) ^ (1 / 2 + ε)) +
            3 * 2 ^ n * (1 + n) ^ (3 / 2 + ε) + 186 * 2 ^ n * (1 + n) ^ ((3 : ℝ) / 2) := by ring
      _ ≤ 9 * C8 * 2 ^ n * (1 + n) ^ (3 / 2 + ε) + 3 * 2 ^ n * (1 + n) ^ (3 / 2 + ε) +
            186 * 2 ^ n * (1 + n) ^ (3 / 2 + ε) := by
          rw [← hP]
          gcongr
      _ = (9 * C8 + 189) * 2 ^ n * (1 + n : ℝ) ^ (3 / 2 + ε) := by ring
  · -- the output gate exists
    have hv := convOut_valid (κ := BVec n ⊕ BVec n) Cm (off4 Cz k + bsize S * lenC Cm) S
    have hb := mul_add_le_succ_mul (L := lenC Cm) (bsize_le_n S)
    rw [length_scGates]
    change _ < off4 Cz k + bsize S * lenC Cm + lenC Cm at hv
    omega
  · exact val_out h2 h3 hG hzwf hzm hmwf hmm hk S

end EpRigidity
