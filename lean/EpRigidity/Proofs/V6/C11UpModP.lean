import EpRigidity.Proofs.V6.C11UpArith

/-!
# Boolean circuits for the field operations of `𝔽_p`

An element `a` of `ZMod p`, `p < 2^L`, is coded by the `L` binary digits of its representative
`a.val ∈ [0, p)` (`encP`).

* Addition: an adder and a conditional subtraction of `p` (`addP`), `15 L + 10` gates.
* Subtraction: an adder computes `a + 2^L − b`, whose carry is `[a ≥ b]`; a second adder adds `p`
  when the carry is zero (its complemented second operand has the bit `p_i ∧ ¬carry`) (`subP`),
  `10 L` gates.
* Multiplication by Barrett reduction, for `2^{L−1} < p < 2^L` and a circuit `M` for the
  multiplication of two `(L+1)`-bit numbers: `z = a b`, `q₁ = ⌊z/2^{L−1}⌋`, `μ = ⌊4^L/p⌋`,
  `q₃ = ⌊q₁ μ / 2^{L+1}⌋`; then `q₃ p ≤ z < q₃ p + 3p` (`barrett`), so `r = z − q₃ p`, computed
  modulo `2^{L+2}`, lies in `[0, 3p)`, and two conditional subtractions of `p` give `z mod p`
  (`mulP`). Three copies of `M` and `25 L + 50` further gates.
-/

open Finset

namespace EpRigidity

namespace C11Up

open C11Circ

/-! ## Arithmetic facts -/

theorem mod_add_lt {a b p : ℕ} (ha : a < p) (hb : b < p) :
    (a + b) % p = if p ≤ a + b then a + b - p else a + b := by
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem zmod_val_sub {p : ℕ} [NeZero p] (a b : ZMod p) :
    (a - b).val = (a.val + p - b.val) % p := by
  have h1 := ZMod.val_add (a - b) b
  rw [sub_add_cancel] at h1
  have hb := ZMod.val_lt b
  have hab := ZMod.val_lt (a - b)
  rcases Nat.lt_or_ge ((a - b).val + b.val) p with h | h
  · rw [Nat.mod_eq_of_lt h] at h1
    rw [show a.val + p - b.val = (a - b).val + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hab]
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at h1
    rw [show a.val + p - b.val = (a - b).val by omega, Nat.mod_eq_of_lt hab]

theorem sub_mod_low {z t M : ℕ} (hM : 0 < M) (h1 : t ≤ z) (h2 : z < t + M) :
    (z % M + M - t % M) % M = z - t := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hD : D < M := by omega
  have hT := Nat.mod_lt t hM
  rw [Nat.add_mod, Nat.mod_eq_of_lt hD]
  rcases Nat.lt_or_ge (t % M + D) M with h | h
  · rw [Nat.mod_eq_of_lt h, show t % M + D + M - t % M = D + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hD]
    omega
  · have e : (t % M + D) % M = t % M + D - M := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e, show t % M + D - M + M - t % M = D by omega, Nat.mod_eq_of_lt hD]
    omega

theorem csub_twice {r p : ℕ} (hr : r < 3 * p) :
    (if p ≤ (if p ≤ r then r - p else r) then (if p ≤ r then r - p else r) - p
      else (if p ≤ r then r - p else r)) = r % p := by
  have h1 := Nat.mod_add_div r p
  have h2 : r / p < 3 := Nat.div_lt_of_lt_mul (by linarith)
  have h3 : r % p < p := Nat.mod_lt _ (by omega)
  interval_cases hq : r / p <;> split_ifs <;> omega

/-- **Barrett reduction.** For `2^{L−1} < p < 2^L` and `z < p²`, with `q₁ = ⌊z/2^{L−1}⌋`,
`μ = ⌊2^{2L}/p⌋` and `q₃ = ⌊q₁ μ/2^{L+1}⌋`: `q₃ p ≤ z < q₃ p + 3p`. -/
theorem barrett {p L z : ℕ} (hL : 1 ≤ L) (hp1 : 2 ^ (L - 1) < p) (hp2 : p < 2 ^ L)
    (hz : z < p * p) :
    z / 2 ^ (L - 1) * (2 ^ (2 * L) / p) / 2 ^ (L + 1) * p ≤ z ∧
      z < z / 2 ^ (L - 1) * (2 ^ (2 * L) / p) / 2 ^ (L + 1) * p + 3 * p := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp1
  have e1 := Nat.div_add_mod z (2 ^ (L - 1))
  have e2 := Nat.div_add_mod (2 ^ (2 * L)) p
  have e3 := Nat.div_add_mod (z / 2 ^ (L - 1) * (2 ^ (2 * L) / p)) (2 ^ (L + 1))
  have r1 := Nat.mod_lt z (show 0 < 2 ^ (L - 1) by positivity)
  have r2 := Nat.mod_lt (2 ^ (2 * L)) hp0
  have r3 := Nat.mod_lt (z / 2 ^ (L - 1) * (2 ^ (2 * L) / p))
    (show 0 < 2 ^ (L + 1) by positivity)
  set P := 2 ^ (L - 1) with hP
  set q₁ := z / P
  set μ := 2 ^ (2 * L) / p
  set q₃ := q₁ * μ / 2 ^ (L + 1)
  have hPpos : 0 < P := by positivity
  have h2L : 2 ^ (2 * L) = P * 2 ^ (L + 1) := by
    rw [hP, ← pow_add]; congr 1; omega
  have hLL : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
  have hq1 : q₁ < 2 ^ (L + 1) := by
    rw [Nat.div_lt_iff_lt_mul hPpos]
    calc z < p * p := hz
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hp2.le hp2.le
      _ = 2 ^ (L + 1) * P := by rw [hLL, h2L, mul_comm]
  have hpos2 : 0 < 2 ^ (2 * L) := by positivity
  constructor
  · refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 ^ (L + 1) by positivity)
    calc q₃ * p * 2 ^ (L + 1) = (2 ^ (L + 1) * q₃) * p := by ring
      _ ≤ (q₁ * μ) * p := Nat.mul_le_mul_right _ (by omega)
      _ = q₁ * (p * μ) := by ring
      _ ≤ q₁ * 2 ^ (2 * L) := Nat.mul_le_mul_left _ (by omega)
      _ = (P * q₁) * 2 ^ (L + 1) := by rw [h2L]; ring
      _ ≤ z * 2 ^ (L + 1) := Nat.mul_le_mul_right _ (by omega)
  · refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (2 * L)) ?_
    have key : z * 2 ^ (2 * L) = (q₃ * p) * 2 ^ (2 * L) +
        (P * p * (q₁ * μ % 2 ^ (L + 1)) + P * q₁ * (2 ^ (2 * L) % p) + z % P * 2 ^ (2 * L)) := by
      calc z * 2 ^ (2 * L) = (P * q₁ + z % P) * 2 ^ (2 * L) := by rw [e1]
        _ = P * q₁ * (p * μ + 2 ^ (2 * L) % p) + z % P * 2 ^ (2 * L) := by
          rw [e2]; ring
        _ = P * p * (2 ^ (L + 1) * q₃ + q₁ * μ % 2 ^ (L + 1)) + P * q₁ * (2 ^ (2 * L) % p) +
            z % P * 2 ^ (2 * L) := by rw [e3]; ring
        _ = _ := by rw [h2L]; ring
    have b1 : P * p * (q₁ * μ % 2 ^ (L + 1)) < p * 2 ^ (2 * L) := by
      calc P * p * (q₁ * μ % 2 ^ (L + 1)) < P * p * 2 ^ (L + 1) :=
            Nat.mul_lt_mul_of_pos_left r3 (by positivity)
        _ = p * 2 ^ (2 * L) := by rw [h2L]; ring
    have b2 : P * q₁ * (2 ^ (2 * L) % p) < p * 2 ^ (2 * L) := by
      calc P * q₁ * (2 ^ (2 * L) % p) = P * (q₁ * (2 ^ (2 * L) % p)) := by ring
        _ < P * (2 ^ (L + 1) * p) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hq1 r2) hPpos
        _ = p * 2 ^ (2 * L) := by rw [h2L]; ring
    have b3 : z % P * 2 ^ (2 * L) < p * 2 ^ (2 * L) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos2
    rw [key]
    nlinarith

/-! ## Codes and inputs -/

/-- The code of `a ∈ ZMod p`: the `L` low binary digits of `a.val`. -/
def encP (L p : ℕ) (a : ZMod p) : Fin L → Bool := fun l => a.val.testBit l

/-- The bits of the first operand. -/
def xS (L i : ℕ) : BoolSrc (Fin L ⊕ Fin L) :=
  if h : i < L then .inp (Sum.inl ⟨i, h⟩) else .const false

/-- The bits of the second operand. -/
def yS (L i : ℕ) : BoolSrc (Fin L ⊕ Fin L) :=
  if h : i < L then .inp (Sum.inr ⟨i, h⟩) else .const false

theorem xS_valid (L i : ℕ) : (xS L i).Valid 0 := by unfold xS; split_ifs <;> trivial

theorem yS_valid (L i : ℕ) : (yS L i).Valid 0 := by unfold yS; split_ifs <;> trivial

variable {L p : ℕ}

theorem val_lt_pow [NeZero p] (hp : p < 2 ^ L) (a : ZMod p) {w : ℕ} (hw : L ≤ w) :
    a.val < 2 ^ w :=
  lt_of_lt_of_le (lt_trans (ZMod.val_lt a) hp) (Nat.pow_le_pow_right two_pos hw)

theorem sv_xS [NeZero p] (hp : p < 2 ^ L) (a b : ZMod p) (G : List (BoolGate (Fin L ⊕ Fin L)))
    (i : ℕ) : sv (Sum.elim (encP L p a) (encP L p b)) G (xS L i) = a.val.testBit i := by
  rw [sv_of_valid0 _ _ (xS_valid L i)]
  unfold xS
  split_ifs with h
  · rfl
  · exact (Nat.testBit_lt_two_pow (val_lt_pow hp a (not_lt.1 h))).symm

theorem sv_yS [NeZero p] (hp : p < 2 ^ L) (a b : ZMod p) (G : List (BoolGate (Fin L ⊕ Fin L)))
    (i : ℕ) : sv (Sum.elim (encP L p a) (encP L p b)) G (yS L i) = b.val.testBit i := by
  rw [sv_of_valid0 _ _ (yS_valid L i)]
  unfold yS
  split_ifs with h
  · rfl
  · exact (Nat.testBit_lt_two_pow (val_lt_pow hp b (not_lt.1 h))).symm

theorem bv_xS [NeZero p] (hp : p < 2 ^ L) (a b : ZMod p) (G : List (BoolGate (Fin L ⊕ Fin L)))
    {w : ℕ} (hw : L ≤ w) :
    bv w (fun i => sv (Sum.elim (encP L p a) (encP L p b)) G (xS L i)) = a.val := by
  rw [bv_congr fun i _ => sv_xS hp a b G i]
  exact bv_testBit (val_lt_pow hp a hw)

theorem bv_yS [NeZero p] (hp : p < 2 ^ L) (a b : ZMod p) (G : List (BoolGate (Fin L ⊕ Fin L)))
    {w : ℕ} (hw : L ≤ w) :
    bv w (fun i => sv (Sum.elim (encP L p a) (encP L p b)) G (yS L i)) = b.val := by
  rw [bv_congr fun i _ => sv_yS hp a b G i]
  exact bv_testBit (val_lt_pow hp b hw)

/-- Output bits with value `c.val` give the code of `c`. -/
theorem enc_of_bv {f : ℕ → Bool} {w : ℕ} (hw : L ≤ w) (c : ZMod p) (h : bv w f = c.val) :
    (fun l : Fin L => f l) = encP L p c :=
  funext fun l => bv_val_bits h (lt_of_lt_of_le l.2 hw)

/-! ## Addition and subtraction -/

variable (L p) in
/-- Addition in `𝔽_p`. -/
def addP : BoolCircuit (Fin L ⊕ Fin L) (Fin L) :=
  ⟨csubG p (L + 1) (sumS 0 (.const false) L) (addG false (xS L) (yS L) (.const false) [] L),
    fun l => csubS (addG false (xS L) (yS L) (.const false) [] L).length (L + 1) l⟩

theorem addP_spec [NeZero p] (hp : p < 2 ^ L) :
    ((addP L p).WF ∧ (addP L p).FanInLE 2 ∧ (addP L p).size = 15 * L + 10) ∧
      ∀ a b : ZMod p, (addP L p).eval (Sum.elim (encP L p a) (encP L p b)) =
        encP L p (a + b) := by
  obtain ⟨hok1, hv1, hx1⟩ := addG_spec false (xS L) (yS L) (.const false) GOK.nil L
    (fun i _ => xS_valid L i) (fun i _ => yS_valid L i) trivial
  have hl1 : (addG false (xS L) (yS L) (.const false) [] L).length = 5 * L := by
    simp [addG_length]
  have hp' : p < 2 ^ (L + 1) := lt_of_lt_of_le hp (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨hok2, hl2, hv2, hx2⟩ := csub_spec p (L + 1) hp' (sumS 0 (.const false) L) hok1
    (fun i _ => hv1 i)
  refine ⟨⟨⟨hok2.1, fun l => hv2 l⟩, hok2.2, ?_⟩, fun a b => ?_⟩
  · show (csubG _ _ _ _).length = _
    rw [hl2, hl1]; ring
  set z := Sum.elim (encP L p a) (encP L p b)
  obtain ⟨-, hval1⟩ := hx1 z
  obtain ⟨-, hval2⟩ := hx2 z
  rw [bv_xS hp a b [] le_rfl] at hval1
  simp only [Bool.false_xor, sv_const, Bool.toNat_false, add_zero] at hval1
  rw [bv_yS hp a b [] le_rfl] at hval1
  change bv (L + 1) (fun i => sv z (addG false (xS L) (yS L) (.const false) [] L)
    (sumS 0 (.const false) L i)) = _ at hval1
  rw [hval1, ← mod_add_lt (ZMod.val_lt a) (ZMod.val_lt b), ← ZMod.val_add] at hval2
  exact enc_of_bv (by omega) _ hval2

variable (L p) in
/-- The second adder of the subtraction: it adds `p` when the carry of the first is zero. -/
def subP : BoolCircuit (Fin L ⊕ Fin L) (Fin L) :=
  ⟨addG true (sumS 0 (.const true) L)
      (fun i => if p.testBit i then carryS 0 (.const true) L else .const true) (.const false)
      (addG true (xS L) (yS L) (.const true) [] L) L,
    fun l => sumS (addG true (xS L) (yS L) (.const true) [] L).length (.const false) L l⟩

theorem subP_spec [NeZero p] (hp : p < 2 ^ L) :
    ((subP L p).WF ∧ (subP L p).FanInLE 2 ∧ (subP L p).size = 10 * L) ∧
      ∀ a b : ZMod p, (subP L p).eval (Sum.elim (encP L p a) (encP L p b)) =
        encP L p (a - b) := by
  set G1 := addG true (xS L) (yS L) (.const true) [] L
  obtain ⟨hok1, hv1, hx1⟩ := addG_spec true (xS L) (yS L) (.const true) GOK.nil L
    (fun i _ => xS_valid L i) (fun i _ => yS_valid L i) trivial
  have hl1 : G1.length = 5 * L := by simp [G1, addG_length]
  set bS : ℕ → BoolSrc (Fin L ⊕ Fin L) :=
    fun i => if p.testBit i then carryS 0 (.const true) L else .const true
  have hbS : ∀ i < L, (bS i).Valid G1.length := by
    intro i _
    simp only [bS]
    split_ifs
    · rw [hl1]; simpa using carryS_valid (N := 0) (cin := .const true) trivial L
    · trivial
  obtain ⟨hok2, hv2, hx2⟩ := addG_spec true (sumS 0 (.const true) L) bS (.const false) hok1 L
    (fun i _ => hv1 i) hbS trivial
  refine ⟨⟨⟨hok2.1, fun l => hv2 l⟩, hok2.2, ?_⟩, fun a b => ?_⟩
  · show (addG _ _ _ _ _ _).length = _
    rw [addG_length, hl1]; ring
  set z := Sum.elim (encP L p a) (encP L p b)
  obtain ⟨hpre1, hval1⟩ := hx1 z
  obtain ⟨-, hval2⟩ := hx2 z
  set A := a.val
  set B := b.val
  have hA : A < p := ZMod.val_lt a
  have hB : B < p := ZMod.val_lt b
  have hpL : p ≤ 2 ^ L := hp.le
  rw [bv_xS hp a b [] le_rfl] at hval1
  have hnb := bv_not L (fun i => sv z [] (yS L i))
  rw [bv_yS hp a b [] le_rfl] at hnb
  simp only [Bool.true_xor, sv_const, Bool.toNat_true] at hval1
  -- the first adder: low part `D` and carry `c`
  set c := sv z G1 (carryS 0 (.const true) L)
  have e1 : bv (L + 1) (fun i => sv z G1 (sumS 0 (.const true) L i)) =
      bv L (fun i => sv z G1 (sumS 0 (.const true) L i)) + c.toNat * 2 ^ L := by
    rw [bv_succ]; simp [sumS, c]
  change bv (L + 1) (fun i => sv z G1 (sumS 0 (.const true) L i)) = _ at hval1
  rw [e1] at hval1
  set D := bv L (fun i => sv z G1 (sumS 0 (.const true) L i))
  have hD := bv_lt L (fun i => sv z G1 (sumS 0 (.const true) L i))
  have hc : c = decide (B ≤ A) := by
    cases hcv : c <;> rw [hcv] at hval1 <;> simp at hval1 ⊢ <;> omega
  -- the second adder
  have hb2 : (fun i => xor true (sv z G1 (bS i))) = fun i => p.testBit i && !c := by
    funext i
    simp only [bS]
    split_ifs with h <;> simp [h, c]
  rw [hb2] at hval2
  simp only [sv_const, Bool.toNat_false, add_zero] at hval2
  rw [bv_and_const L p hp] at hval2
  have hout : bv L (fun l => sv z (subP L p).gates (sumS G1.length (.const false) L l)) =
      (a - b).val := by
    rw [bv_mod (Nat.le_succ L)]
    change bv (L + 1) (fun i => sv z (addG true (sumS 0 (.const true) L) bS (.const false) G1 L)
      (sumS G1.length (.const false) L i)) % 2 ^ L = _
    rw [hval2, zmod_val_sub]
    rw [hc] at hval1 ⊢
    by_cases h : B ≤ A
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, add_zero]
      simp only [h, decide_true, Bool.toNat_true, one_mul] at hval1
      rw [show D = A - B by omega, Nat.mod_eq_of_lt (by omega),
        show A + p - B = (A - B) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [h, decide_false, Bool.not_false, ite_true]
      simp only [h, decide_false, Bool.toNat_false, zero_mul, add_zero] at hval1
      rw [show D + p = (A + p - B) + 2 ^ L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact enc_of_bv le_rfl _ hout

/-! ## Multiplication by Barrett reduction -/

section Barrett

variable (L p) (M : BoolCircuit (Fin (L + 1) ⊕ Fin (L + 1)) (Fin (2 * (L + 1))))

/-- The product `z = a b`. -/
def gZ : List (BoolGate (Fin L ⊕ Fin L)) := mulG M (xS L) (yS L) []

/-- The bits of `z`. -/
def bZ : ℕ → BoolSrc (Fin L ⊕ Fin L) := mulS M (xS L) (yS L) 0

/-- The bits of `μ = ⌊2^{2L}/p⌋`. -/
def bMu (i : ℕ) : BoolSrc (Fin L ⊕ Fin L) := .const ((2 ^ (2 * L) / p).testBit i)

/-- The bits of `p`. -/
def bP (i : ℕ) : BoolSrc (Fin L ⊕ Fin L) := .const (p.testBit i)

/-- The product `q₁ μ`, with `q₁ = ⌊z/2^{L−1}⌋`. -/
def gQ : List (BoolGate (Fin L ⊕ Fin L)) :=
  mulG M (fun i => bZ L M (L - 1 + i)) (bMu L p) (gZ L M)

/-- The bits of `q₃ = ⌊q₁ μ/2^{L+1}⌋`. -/
def bQ (i : ℕ) : BoolSrc (Fin L ⊕ Fin L) :=
  mulS M (fun i => bZ L M (L - 1 + i)) (bMu L p) (gZ L M).length (L + 1 + i)

/-- The product `t = q₃ p`. -/
def gT : List (BoolGate (Fin L ⊕ Fin L)) := mulG M (bQ L p M) (bP L p) (gQ L p M)

/-- The bits of `t`. -/
def bT : ℕ → BoolSrc (Fin L ⊕ Fin L) := mulS M (bQ L p M) (bP L p) (gQ L p M).length

/-- `r = z − t` modulo `2^{L+2}`. -/
def gR : List (BoolGate (Fin L ⊕ Fin L)) :=
  addG true (bZ L M) (bT L p M) (.const true) (gT L p M) (L + 2)

/-- The first conditional subtraction. -/
def gR1 : List (BoolGate (Fin L ⊕ Fin L)) :=
  csubG p (L + 2) (sumS (gT L p M).length (.const true) (L + 2)) (gR L p M)

/-- Multiplication in `𝔽_p`: the second conditional subtraction. -/
def mulP : BoolCircuit (Fin L ⊕ Fin L) (Fin L) :=
  ⟨csubG p (L + 2) (csubS (gR L p M).length (L + 2)) (gR1 L p M),
    fun l => csubS (gR1 L p M).length (L + 2) l⟩

end Barrett

theorem mulP_spec [NeZero p] (hL : 1 ≤ L) (hp1 : 2 ^ (L - 1) < p) (hp2 : p < 2 ^ L)
    {M : BoolCircuit (Fin (L + 1) ⊕ Fin (L + 1)) (Fin (2 * (L + 1)))}
    (hM : intMulProblem.SolvedBy (L + 1) 2 M) :
    ((mulP L p M).WF ∧ (mulP L p M).FanInLE 2 ∧ (mulP L p M).size = 3 * M.size + 25 * L + 50) ∧
      ∀ a b : ZMod p, (mulP L p M).eval (Sum.elim (encP L p a) (encP L p b)) =
        encP L p (a * b) := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp1
  have hpw : ∀ w, L ≤ w → p < 2 ^ w :=
    fun w hw => lt_of_lt_of_le hp2 (Nat.pow_le_pow_right two_pos hw)
  have hmu : 2 ^ (2 * L) / p < 2 ^ (L + 1) := by
    rw [Nat.div_lt_iff_lt_mul hp0]
    calc 2 ^ (2 * L) = 2 ^ (L + 1) * 2 ^ (L - 1) := by rw [← pow_add]; congr 1; omega
      _ < 2 ^ (L + 1) * p := Nat.mul_lt_mul_of_pos_left hp1 (by positivity)
  -- z = a b
  obtain ⟨hokZ, hlZ, hvZ, hxZ⟩ := mul_spec hM (xS L) (yS L) GOK.nil
    (fun i _ => xS_valid L i) (fun i _ => yS_valid L i)
  replace hokZ : GOK (gZ L M) := hokZ
  replace hlZ : (gZ L M).length = M.size := by
    have h := hlZ; simp only [List.length_nil, zero_add] at h; exact h
  replace hvZ : ∀ k, (bZ L M k).Valid (gZ L M).length := hvZ
  replace hxZ : ∀ x, bv (2 * (L + 1)) (fun k => sv x (gZ L M) (bZ L M k)) =
      bv (L + 1) (fun i => sv x [] (xS L i)) * bv (L + 1) (fun i => sv x [] (yS L i)) :=
    fun x => (hxZ x).2
  -- q₁ μ
  obtain ⟨hokQ, hlQ, hvQ, hxQ⟩ := mul_spec hM (fun i => bZ L M (L - 1 + i)) (bMu L p) hokZ
    (fun i _ => hvZ _) (fun _ _ => trivial)
  replace hokQ : GOK (gQ L p M) := hokQ
  replace hlQ : (gQ L p M).length = (gZ L M).length + M.size := hlQ
  replace hvQ : ∀ i, (bQ L p M i).Valid (gQ L p M).length := fun i => hvQ _
  replace hxQ : ∀ x, (∀ s : BoolSrc (Fin L ⊕ Fin L), s.Valid (gZ L M).length →
      sv x (gQ L p M) s = sv x (gZ L M) s) ∧
      bv (2 * (L + 1)) (fun k => sv x (gQ L p M)
        (mulS M (fun i => bZ L M (L - 1 + i)) (bMu L p) (gZ L M).length k)) =
      bv (L + 1) (fun i => sv x (gZ L M) (bZ L M (L - 1 + i))) *
        bv (L + 1) (fun i => sv x (gZ L M) (bMu L p i)) := hxQ
  -- t = q₃ p
  obtain ⟨hokT, hlT, hvT, hxT⟩ := mul_spec hM (bQ L p M) (bP L p) hokQ (fun i _ => hvQ i)
    (fun _ _ => trivial)
  replace hokT : GOK (gT L p M) := hokT
  replace hlT : (gT L p M).length = (gQ L p M).length + M.size := hlT
  replace hvT : ∀ k, (bT L p M k).Valid (gT L p M).length := hvT
  replace hxT : ∀ x, (∀ s : BoolSrc (Fin L ⊕ Fin L), s.Valid (gQ L p M).length →
      sv x (gT L p M) s = sv x (gQ L p M) s) ∧
      bv (2 * (L + 1)) (fun k => sv x (gT L p M) (bT L p M k)) =
      bv (L + 1) (fun i => sv x (gQ L p M) (bQ L p M i)) *
        bv (L + 1) (fun i => sv x (gQ L p M) (bP L p i)) := hxT
  have hlZT : (gZ L M).length ≤ (gT L p M).length := by omega
  -- r
  obtain ⟨hokR, hvR, hxR⟩ := addG_spec true (bZ L M) (bT L p M) (.const true) hokT (L + 2)
    (fun i _ => vmono (hvZ i) hlZT) (fun i _ => hvT i) trivial
  replace hokR : GOK (gR L p M) := hokR
  have hlR : (gR L p M).length = (gT L p M).length + 5 * (L + 2) := addG_length _ _ _ _ _ _
  have hp' := hpw (L + 2) (by omega)
  obtain ⟨hokR1, hlR1, hvR1, hxR1⟩ := csub_spec p (L + 2) hp'
    (sumS (gT L p M).length (.const true) (L + 2)) hokR (fun i _ => hvR i)
  obtain ⟨hokR2, hlR2, hvR2, hxR2⟩ := csub_spec p (L + 2) hp'
    (csubS (gR L p M).length (L + 2)) hokR1 (fun i _ => hvR1 i)
  refine ⟨⟨⟨hokR2.1, fun l => hvR2 l⟩, hokR2.2, ?_⟩, fun a b => ?_⟩
  · have h2 : (csubG p (L + 2) (csubS (gR L p M).length (L + 2)) (gR1 L p M)).length =
        (gR1 L p M).length + 10 * (L + 2) := hlR2
    have h1 : (gR1 L p M).length = (gR L p M).length + 10 * (L + 2) := hlR1
    show (csubG p (L + 2) (csubS (gR L p M).length (L + 2)) (gR1 L p M)).length = _
    omega
  set z := Sum.elim (encP L p a) (encP L p b)
  set A := a.val
  set B := b.val
  have hA : A < p := ZMod.val_lt a
  have hB : B < p := ZMod.val_lt b
  have hAB : A * B < p * p := Nat.mul_lt_mul'' hA hB
  obtain ⟨hbar1, hbar2⟩ := barrett hL hp1 hp2 hAB
  -- the value of z
  have hZv := hxZ z
  rw [bv_xS hp2 a b [] (by omega), bv_yS hp2 a b [] (by omega)] at hZv
  -- q₁
  have hz2 : A * B < 2 ^ (2 * L) := by
    calc A * B < p * p := hAB
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hp2.le hp2.le
      _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; omega
  have hq1 : A * B / 2 ^ (L - 1) < 2 ^ (L + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    calc A * B < 2 ^ (2 * L) := hz2
      _ = 2 ^ (L + 1 + (L - 1)) := by congr 1; omega
  have hQ1v : bv (L + 1) (fun i => sv z (gZ L M) (bZ L M (L - 1 + i))) =
      A * B / 2 ^ (L - 1) := by
    rw [show bv (L + 1) (fun i => sv z (gZ L M) (bZ L M (L - 1 + i))) = _ from
      bv_shift (W := 2 * (L + 1)) (by omega) (fun k => sv z (gZ L M) (bZ L M k)), hZv,
      Nat.mod_eq_of_lt hq1]
  obtain ⟨hpreQ, hQv⟩ := hxQ z
  have hmuv : bv (L + 1) (fun i => sv z (gZ L M) (bMu L p i)) = 2 ^ (2 * L) / p :=
    bv_testBit hmu
  rw [hQ1v, hmuv] at hQv
  -- q₃
  obtain ⟨q₃, hq₃⟩ : ∃ q, q = A * B / 2 ^ (L - 1) * (2 ^ (2 * L) / p) / 2 ^ (L + 1) := ⟨_, rfl⟩
  rw [← hq₃] at hbar1 hbar2
  have hq3 : q₃ < 2 ^ (L + 1) := by
    rw [hq₃, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    calc A * B / 2 ^ (L - 1) * (2 ^ (2 * L) / p) < 2 ^ (L + 1) * 2 ^ (L + 1) :=
          Nat.mul_lt_mul'' hq1 hmu
      _ = 2 ^ (L + 1 + (L + 1)) := by rw [← pow_add]
  have hQ3v : bv (L + 1) (fun i => sv z (gQ L p M) (bQ L p M i)) = q₃ := by
    rw [show bv (L + 1) (fun i => sv z (gQ L p M) (bQ L p M i)) = _ from
      bv_shift (W := 2 * (L + 1)) (by omega) (fun k => sv z (gQ L p M)
        (mulS M (fun i => bZ L M (L - 1 + i)) (bMu L p) (gZ L M).length k)), hQv, ← hq₃,
      Nat.mod_eq_of_lt hq3]
  obtain ⟨hpreT, hTv⟩ := hxT z
  have hpv : bv (L + 1) (fun i => sv z (gQ L p M) (bP L p i)) = p :=
    bv_testBit (hpw (L + 1) (by omega))
  rw [hQ3v, hpv] at hTv
  -- r
  obtain ⟨-, hRv⟩ := hxR z
  have hZT : bv (L + 2) (fun i => sv z (gT L p M) (bZ L M i)) = A * B % 2 ^ (L + 2) := by
    rw [bv_congr fun i _ => (hpreT _ (vmono (hvZ i) (by omega))).trans (hpreQ _ (hvZ i)),
      bv_mod (show L + 2 ≤ 2 * (L + 1) by omega), hZv]
  have hTT : bv (L + 2) (fun i => sv z (gT L p M) (bT L p M i)) = q₃ * p % 2 ^ (L + 2) := by
    rw [bv_mod (show L + 2 ≤ 2 * (L + 1) by omega), hTv]
  have hnt := bv_not (L + 2) (fun i => sv z (gT L p M) (bT L p M i))
  rw [hTT] at hnt
  rw [hZT] at hRv
  simp only [Bool.true_xor, sv_const, Bool.toNat_true] at hRv
  have h3p : 3 * p < 2 ^ (L + 2) := by
    rw [pow_add]; omega
  have hr : bv (L + 2) (fun i => sv z (gR L p M) (sumS (gT L p M).length (.const true) (L + 2) i))
      = A * B - q₃ * p := by
    rw [bv_mod (Nat.le_succ (L + 2))]
    change bv (L + 2 + 1) (fun i => sv z (addG true (bZ L M) (bT L p M) (.const true) (gT L p M)
      (L + 2)) (sumS (gT L p M).length (.const true) (L + 2) i)) % _ = _
    rw [hRv, ← sub_mod_low (M := 2 ^ (L + 2)) (by positivity) hbar1 (by omega)]
    congr 1
    have := Nat.mod_lt (q₃ * p) (show 0 < 2 ^ (L + 2) by positivity)
    omega
  obtain ⟨-, hR1v⟩ := hxR1 z
  rw [hr] at hR1v
  obtain ⟨-, hR2v⟩ := hxR2 z
  have hmod : (A * B - q₃ * p) % p = A * B % p := by
    rw [mul_comm q₃ p]; exact Nat.sub_mul_mod (by rw [mul_comm]; exact hbar1)
  rw [hR1v, csub_twice (r := A * B - q₃ * p) (p := p) (by omega), hmod,
    ← ZMod.val_mul] at hR2v
  exact enc_of_bv (by omega) _ hR2v

/-! ## The gadgets -/

/-- The gadgets over `𝔽_p`. -/
def gadP (L p : ℕ) [Fact p.Prime] (M : BoolCircuit (Fin (L + 1) ⊕ Fin (L + 1)) (Fin (2 * (L + 1)))) :
    Gadgets (ZMod p) L :=
  ⟨encP L p, addP L p, subP L p, mulP L p M⟩

/-- **The gadgets over `𝔽_p`**: well formed, of fan-in two, with at most `3 |M| + 25 L + 50` gates,
and correct. -/
theorem gadP_good [Fact p.Prime] (hL : 1 ≤ L) (hp1 : 2 ^ (L - 1) < p) (hp2 : p < 2 ^ L)
    {M : BoolCircuit (Fin (L + 1) ⊕ Fin (L + 1)) (Fin (2 * (L + 1)))}
    (hM : intMulProblem.SolvedBy (L + 1) 2 M) :
    (gadP L p M).Good (3 * M.size + 25 * L + 50) := by
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := addP_spec (L := L) hp2
  obtain ⟨⟨s1, s2, s3⟩, s4⟩ := subP_spec (L := L) hp2
  obtain ⟨⟨m1, m2, m3⟩, m4⟩ := mulP_spec hL hp1 hp2 hM
  refine ⟨fun B hB => ?_, fun a b => ⟨a4 a b, s4 a b, m4 a b⟩⟩
  simp only [gadP, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl
  · exact ⟨a1, a2, by omega⟩
  · exact ⟨s1, s2, by omega⟩
  · exact ⟨m1, m2, by omega⟩

end C11Up

end EpRigidity
