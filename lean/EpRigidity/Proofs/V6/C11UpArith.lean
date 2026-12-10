import EpRigidity.Proofs.V6.C11UpBool

/-!
# Adders, conditional subtraction and multiplication circuits on binary numbers

Numbers are given by sources of their bits, least significant first; `bv w f` is the value of the
bits `f_0, …, f_{w−1}`.

* `FA neg`: a full adder (five gates of fan-in two) adding `a`, `b ⊕ neg` and a carry.
* `addG neg a b cin G w`: the ripple-carry adder of `w` full adders; its output bits `sumS` (the
  `w` sum bits and the final carry) have the value `A + B' + c`, where `B' = B` for `neg = false`
  and `B' = 2^w − 1 − B` for `neg = true` (`addG_spec`). With `neg = true` and carry one it
  computes `A + 2^w − B`.
* `csubG p w a G`: conditional subtraction of a constant `p < 2^w`: one adder compares `A` with
  `p` (the carry of `A + 2^w − p` is `[A ≥ p]`), a second subtracts `[A ≥ p] p` (its second
  operand has the bit `[A ≥ p]` where `p` has a one); the value is `A − p` if `A ≥ p` and `A`
  otherwise, with `10 w` gates (`csub_spec`).
* `mulG M a b G`: a copy of a circuit `M` for the multiplication of two `W`-bit numbers; its
  output bits have the value `A B` (`mul_spec`).
-/

open Finset

namespace EpRigidity

namespace C11Up

open C11Circ

variable {ι : Type}

/-! ## Binary values -/

theorem bv_split (w₁ w₂ : ℕ) (f : ℕ → Bool) :
    bv (w₁ + w₂) f = bv w₁ f + 2 ^ w₁ * bv w₂ (fun i => f (w₁ + i)) := by
  unfold bv
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add]; ring

theorem bv_mod {w W : ℕ} (h : w ≤ W) (f : ℕ → Bool) : bv w f = bv W f % 2 ^ w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bv_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bv_lt _ _)]

theorem bv_shift {s w W : ℕ} (h : s + w ≤ W) (f : ℕ → Bool) :
    bv w (fun i => f (s + i)) = bv W f / 2 ^ s % 2 ^ w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_assoc, bv_split s (w + d), Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (bv_lt _ _), zero_add, bv_mod (Nat.le_add_right w d)]

theorem bv_not (w : ℕ) (f : ℕ → Bool) : bv w (fun i => !f i) + bv w f + 1 = 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [bv_succ, bv_succ, pow_succ]
    have h1 : (!f w).toNat + (f w).toNat = 1 := by cases f w <;> rfl
    have h3 : (!f w).toNat * 2 ^ w + (f w).toNat * 2 ^ w = 2 ^ w := by
      rw [← add_mul, h1, one_mul]
    linarith

theorem bv_and_const (w p : ℕ) (hp : p < 2 ^ w) (c : Bool) :
    bv w (fun i => p.testBit i && c) = if c then p else 0 := by
  cases c
  · simp [bv]
  · simpa using bv_testBit hp

theorem bv_val_bits {w : ℕ} {f : ℕ → Bool} {v : ℕ} (h : bv w f = v) {i : ℕ} (hi : i < w) :
    f i = v.testBit i := by
  rw [← h, testBit_bv]; simp [hi]

/-! ## The full adder -/

theorem gok_snoc2 {G : List (BoolGate ι)} (hG : GOK G) {f : Bool → Bool → Bool} {a b : BoolSrc ι}
    (ha : a.Valid G.length) (hb : b.Valid G.length) : GOK (G ++ [gate2 f a b]) :=
  gok_snoc hG (gate2_valid ha hb) (le_refl 2)

/-- A full adder; with `neg` the second input is complemented. Outputs: the sum and the carry. -/
def FA (neg : Bool) : BoolCircuit (Fin 3) (Fin 2) :=
  ⟨[] ++ [gate2 (fun a b => xor a (xor neg b)) (.inp 0) (.inp 1)] ++
      [gate2 xor (.gate 0) (.inp 2)] ++ [gate2 (fun a b => a && xor neg b) (.inp 0) (.inp 1)] ++
      [gate2 (· && ·) (.gate 0) (.inp 2)] ++ [gate2 (· || ·) (.gate 2) (.gate 3)],
    ![.gate 1, .gate 4]⟩

theorem FA_ok (neg : Bool) : (FA neg).WF ∧ (FA neg).FanInLE 2 ∧ (FA neg).size = 5 := by
  have h : GOK (FA neg).gates := by
    refine gok_snoc2 (gok_snoc2 (gok_snoc2 (gok_snoc2 (gok_snoc2 GOK.nil ?_ ?_) ?_ ?_) ?_ ?_) ?_
      ?_) ?_ ?_ <;> simp [BoolSrc.Valid]
  refine ⟨⟨h.1, fun r => ?_⟩, h.2, rfl⟩
  fin_cases r
  · show 1 < 5; omega
  · show 4 < 5; omega

theorem FA_eval (neg : Bool) (z : Fin 3 → Bool) :
    ((FA neg).eval z 0).toNat + 2 * ((FA neg).eval z 1).toNat =
      (z 0).toNat + (xor neg (z 1)).toNat + (z 2).toNat := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Bool, z = ![a, b, c] :=
    ⟨z 0, z 1, z 2, by funext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases neg <;> rfl

/-! ## The ripple-carry adder -/

/-- The carry after `w` full adders appended after `N` gates (the carry `cin` for `w = 0`). -/
def carryS (N : ℕ) (cin : BoolSrc ι) (w : ℕ) : BoolSrc ι :=
  if w = 0 then cin else .gate (N + 5 * w - 1)

/-- The output bits of the adder: the sum bit `i` for `i < w`, the final carry otherwise. -/
def sumS (N : ℕ) (cin : BoolSrc ι) (w i : ℕ) : BoolSrc ι :=
  if i < w then .gate (N + 5 * i + 1) else carryS N cin w

/-- The ripple-carry adder: `w` full adders appended to `G`, the full adder `i` adding `a_i`,
`b_i ⊕ neg` and the carry. -/
def addG (neg : Bool) (a b : ℕ → BoolSrc ι) (cin : BoolSrc ι) (G : List (BoolGate ι)) :
    ℕ → List (BoolGate ι)
  | 0 => G
  | w + 1 => emit (addG neg a b cin G w) (FA neg) ![a w, b w, carryS G.length cin w]

theorem addG_length (neg : Bool) (a b : ℕ → BoolSrc ι) (cin : BoolSrc ι) (G : List (BoolGate ι))
    (w : ℕ) : (addG neg a b cin G w).length = G.length + 5 * w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [addG, emit_length, ih, (FA_ok neg).2.2]; ring

theorem carryS_valid {N : ℕ} {cin : BoolSrc ι} (hc : cin.Valid N) (w : ℕ) :
    (carryS N cin w).Valid (N + 5 * w) := by
  unfold carryS
  split_ifs with h
  · exact vmono hc (by omega)
  · show N + 5 * w - 1 < N + 5 * w; omega

theorem sumS_valid {N : ℕ} {cin : BoolSrc ι} (hc : cin.Valid N) (w i : ℕ) :
    (sumS N cin w i).Valid (N + 5 * w) := by
  unfold sumS
  split_ifs with h
  · show N + 5 * i + 1 < N + 5 * w; omega
  · exact carryS_valid hc w

/-- **The adder.** -/
theorem addG_spec (neg : Bool) (a b : ℕ → BoolSrc ι) (cin : BoolSrc ι) {G : List (BoolGate ι)}
    (hG : GOK G) (w : ℕ) (ha : ∀ i < w, (a i).Valid G.length)
    (hb : ∀ i < w, (b i).Valid G.length) (hc : cin.Valid G.length) :
    GOK (addG neg a b cin G w) ∧
      (∀ i, (sumS G.length cin w i).Valid (addG neg a b cin G w).length) ∧
      ∀ x, (∀ s : BoolSrc ι, s.Valid G.length → sv x (addG neg a b cin G w) s = sv x G s) ∧
        bv (w + 1) (fun i => sv x (addG neg a b cin G w) (sumS G.length cin w i)) =
          bv w (fun i => sv x G (a i)) + bv w (fun i => xor neg (sv x G (b i))) +
            (sv x G cin).toNat := by
  induction w with
  | zero =>
    refine ⟨hG, fun i => ?_, fun x => ⟨fun s _ => rfl, ?_⟩⟩
    · simpa [sumS, carryS, addG] using hc
    · simp [bv, sumS, carryS, addG]
  | succ w ih =>
    obtain ⟨hok, -, hx⟩ := ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))
    have hlen := addG_length neg a b cin G w
    set Gw := addG neg a b cin G w
    set σ : Fin 3 → BoolSrc ι := ![a w, b w, carryS G.length cin w]
    have hσ : ∀ k, (σ k).Valid Gw.length := by
      intro k
      rw [hlen]
      fin_cases k
      · exact vmono (ha w (by omega)) (by omega)
      · exact vmono (hb w (by omega)) (by omega)
      · exact carryS_valid hc w
    have hG' : addG neg a b cin G (w + 1) = emit Gw (FA neg) σ := rfl
    rw [hG']
    refine ⟨gok_emit hok (FA_ok neg).1 (FA_ok neg).2.1 hσ, fun i => ?_, fun x => ?_⟩
    · rw [emit_length, hlen, (FA_ok neg).2.2]
      exact vmono (sumS_valid hc _ i) (by omega)
    obtain ⟨hpre, hv⟩ := hx x
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [sv_emit_of_valid _ _ _ _ (vmono hs (by omega)), hpre s hs]
    have hFA := FA_eval neg (fun k => sv x Gw (σ k))
    have e0 : (sumS G.length cin (w + 1) w : BoolSrc ι) =
        rsrc Gw.length σ ((FA neg).out 0) := by
      simp only [sumS, lt_add_one, ite_true, hlen]
      rfl
    have e1 : (sumS G.length cin (w + 1) (w + 1) : BoolSrc ι) =
        rsrc Gw.length σ ((FA neg).out 1) := by
      simp only [sumS, lt_irrefl, ite_false, carryS, Nat.add_one_ne_zero, hlen]
      show BoolSrc.gate _ = BoolSrc.gate _
      congr 1
    have hold : ∀ i < w, sv x (emit Gw (FA neg) σ) (sumS G.length cin (w + 1) i) =
        sv x Gw (sumS G.length cin w i) := by
      intro i hi
      have : (sumS G.length cin (w + 1) i : BoolSrc ι) = sumS G.length cin w i := by
        simp [sumS, hi, show i < w + 1 by omega]
      rw [this, sv_emit_of_valid _ _ _ _ (by rw [hlen]; exact sumS_valid hc w i)]
    have hcw : (sumS G.length cin w w : BoolSrc ι) = carryS G.length cin w := by
      simp [sumS]
    rw [bv_succ, bv_succ, bv_congr hold, e0, e1, sv_emit_out _ _ _ _ hσ,
      sv_emit_out _ _ _ _ hσ, bv_succ, bv_succ]
    rw [bv_succ, hcw] at hv
    have ha' : sv x Gw (σ 0) = sv x G (a w) := hpre _ (ha w (by omega))
    have hb' : sv x Gw (σ 1) = sv x G (b w) := hpre _ (hb w (by omega))
    have hc' : sv x Gw (σ 2) = sv x Gw (carryS G.length cin w) := rfl
    rw [ha', hb', hc'] at hFA
    rw [pow_succ]
    have h2 : ((FA neg).eval (fun k => sv x Gw (σ k)) 0).toNat * 2 ^ w +
        ((FA neg).eval (fun k => sv x Gw (σ k)) 1).toNat * (2 ^ w * 2) =
        ((sv x G (a w)).toNat + (xor neg (sv x G (b w))).toNat +
          (sv x Gw (carryS G.length cin w)).toNat) * 2 ^ w := by
      rw [← hFA]; ring
    linarith

/-! ## Conditional subtraction of a constant -/

/-- Conditional subtraction of the constant `p` on `w` bits: the comparison adder, then the
subtracting adder. -/
def csubG (p w : ℕ) (a : ℕ → BoolSrc ι) (G : List (BoolGate ι)) : List (BoolGate ι) :=
  addG true a (fun i => if p.testBit i then carryS G.length (.const true) w else .const false)
    (.const true) (addG true a (fun i => .const (p.testBit i)) (.const true) G w) w

/-- The output bits of the conditional subtraction appended after `N` gates. -/
def csubS (N w i : ℕ) : BoolSrc ι := sumS (N + 5 * w) (.const true) w i

/-- **Conditional subtraction.** -/
theorem csub_spec (p w : ℕ) (hp : p < 2 ^ w) (a : ℕ → BoolSrc ι) {G : List (BoolGate ι)}
    (hG : GOK G) (ha : ∀ i < w, (a i).Valid G.length) :
    GOK (csubG p w a G) ∧ (csubG p w a G).length = G.length + 10 * w ∧
      (∀ i, (csubS G.length w i : BoolSrc ι).Valid (csubG p w a G).length) ∧
      ∀ x, (∀ s : BoolSrc ι, s.Valid G.length → sv x (csubG p w a G) s = sv x G s) ∧
        bv w (fun i => sv x (csubG p w a G) (csubS G.length w i)) =
          if p ≤ bv w (fun i => sv x G (a i)) then bv w (fun i => sv x G (a i)) - p
          else bv w (fun i => sv x G (a i)) := by
  set G1 := addG true a (fun i => .const (p.testBit i)) (.const true) G w
  have hl1 : G1.length = G.length + 5 * w := addG_length _ _ _ _ _ _
  obtain ⟨hok1, hv1, hx1⟩ := addG_spec true a (fun i => .const (p.testBit i)) (.const true) hG w
    ha (fun _ _ => trivial) trivial
  set b2 : ℕ → BoolSrc ι :=
    fun i => if p.testBit i then carryS G.length (.const true) w else .const false
  have hb2 : ∀ i < w, (b2 i).Valid G1.length := by
    intro i _
    simp only [b2]
    split_ifs
    · rw [hl1]; exact carryS_valid (cin := .const true) trivial w
    · trivial
  obtain ⟨hok2, hv2, hx2⟩ := addG_spec true a b2 (.const true) hok1 w
    (fun i hi => vmono (ha i hi) (by rw [hl1]; omega)) hb2 trivial
  have hcs : ∀ i, (csubS G.length w i : BoolSrc ι) = sumS G1.length (.const true) w i := by
    intro i; rw [hl1]; rfl
  refine ⟨hok2, by simp only [csubG]; rw [addG_length, hl1]; ring, fun i => ?_, fun x => ?_⟩
  · rw [hcs]; exact hv2 i
  obtain ⟨hpre1, hval1⟩ := hx1 x
  obtain ⟨hpre2, hval2⟩ := hx2 x
  refine ⟨fun s hs => ?_, ?_⟩
  · show sv x (addG true a b2 (.const true) G1 w) s = _
    rw [hpre2 s (vmono hs (by rw [hl1]; omega)), hpre1 s hs]
  set A := bv w (fun i => sv x G (a i))
  -- the comparison
  set c := sv x G1 (carryS G.length (.const true) w)
  have hnp := bv_not w (fun i => p.testBit i)
  rw [bv_testBit hp] at hnp
  have hc : c.toNat = if p ≤ A then 1 else 0 := by
    have e := hval1
    rw [bv_succ] at e
    have hcw : (sumS G.length (.const true) w w : BoolSrc ι) = carryS G.length (.const true) w := by
      simp [sumS]
    rw [hcw] at e
    simp only [sv_const, Bool.true_xor, Bool.toNat_true] at e
    have hA : A < 2 ^ w := bv_lt _ _
    have hlo := bv_lt w (fun i => sv x G1 (sumS G.length (.const true) w i))
    change bv w (fun i => sv x G1 (sumS G.length (.const true) w i)) + c.toNat * 2 ^ w =
      A + bv w (fun i => !p.testBit i) + 1 at e
    cases hcv : c <;> rw [hcv] at e <;> split_ifs with h <;> simp at e ⊢ <;> omega
  -- the subtraction
  have hb2v : (fun i => xor true (sv x G1 (b2 i))) = fun i => !(p.testBit i && c) := by
    funext i
    simp only [b2]
    split_ifs with h <;> simp [h, c]
  have hand := bv_and_const w p hp c
  have hnot := bv_not w (fun i => p.testBit i && c)
  rw [hb2v] at hval2
  have hA2 : bv w (fun i => sv x G1 (a i)) = A :=
    bv_congr fun i hi => hpre1 _ (ha i hi)
  rw [hA2] at hval2
  simp only [sv_const, Bool.toNat_true] at hval2
  have hout : bv w (fun i => sv x (csubG p w a G) (csubS G.length w i)) =
      bv (w + 1) (fun i => sv x (addG true a b2 (.const true) G1 w)
        (sumS G1.length (.const true) w i)) % 2 ^ w := by
    rw [← bv_mod (Nat.le_succ w)]
    exact bv_congr fun i _ => by rw [hcs]; rfl
  have hA : A < 2 ^ w := bv_lt _ _
  have hpA : c = true ↔ p ≤ A := by
    constructor
    · intro h
      rw [h] at hc
      by_contra h'
      rw [ite_eq_right h'] at hc
      exact absurd hc (by decide)
    · intro h
      rw [ite_eq_left h] at hc
      cases hcc : c
      · rw [hcc] at hc; exact absurd hc (by decide)
      · rfl
  rw [hout, hval2]
  have hnot := bv_not w (fun i => p.testBit i && c)
  rw [bv_and_const w p hp c] at hnot
  by_cases h : p ≤ A
  · have hc1 : c = true := hpA.2 h
    rw [ite_eq_left h]
    rw [hc1] at hnot ⊢
    rw [ite_eq_left rfl] at hnot
    rw [show A + bv w (fun i => !(p.testBit i && true)) + 1 = (A - p) + 2 ^ w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hc0 : c = false := by
      cases hcc : c
      · rfl
      · exact absurd (hpA.1 hcc) h
    rw [ite_eq_right h]
    rw [hc0] at hnot ⊢
    rw [ite_eq_right (by decide)] at hnot
    rw [show A + bv w (fun i => !(p.testBit i && false)) + 1 = A + 2 ^ w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hA]

/-! ## Multiplication -/

variable {W : ℕ}

/-- The wiring of a multiplication circuit on the bits `a` and `b`. -/
def mulσ (a b : ℕ → BoolSrc ι) : Fin W ⊕ Fin W → BoolSrc ι :=
  Sum.elim (fun i => a i) (fun i => b i)

/-- A copy of the multiplication circuit `M` on the bits `a` and `b`. -/
def mulG (M : BoolCircuit (Fin W ⊕ Fin W) (Fin (2 * W))) (a b : ℕ → BoolSrc ι)
    (G : List (BoolGate ι)) : List (BoolGate ι) :=
  emit G M (mulσ a b)

/-- The output bits of the copy appended after `N` gates. -/
def mulS (M : BoolCircuit (Fin W ⊕ Fin W) (Fin (2 * W))) (a b : ℕ → BoolSrc ι) (N k : ℕ) :
    BoolSrc ι :=
  if h : k < 2 * W then rsrc N (mulσ a b) (M.out ⟨k, h⟩) else .const false

/-- **Multiplication.** -/
theorem mul_spec {M : BoolCircuit (Fin W ⊕ Fin W) (Fin (2 * W))}
    (hM : intMulProblem.SolvedBy W 2 M) (a b : ℕ → BoolSrc ι) {G : List (BoolGate ι)}
    (hG : GOK G) (ha : ∀ i < W, (a i).Valid G.length) (hb : ∀ i < W, (b i).Valid G.length) :
    GOK (mulG M a b G) ∧ (mulG M a b G).length = G.length + M.size ∧
      (∀ k, (mulS M a b G.length k).Valid (mulG M a b G).length) ∧
      ∀ x, (∀ s : BoolSrc ι, s.Valid G.length → sv x (mulG M a b G) s = sv x G s) ∧
        bv (2 * W) (fun k => sv x (mulG M a b G) (mulS M a b G.length k)) =
          bv W (fun i => sv x G (a i)) * bv W (fun i => sv x G (b i)) := by
  have hσ : ∀ k : Fin W ⊕ Fin W, (mulσ a b k : BoolSrc ι).Valid G.length := by
    intro k
    cases k with
    | inl i => exact ha i i.2
    | inr i => exact hb i i.2
  refine ⟨gok_emit hG hM.1 hM.2.1 hσ, emit_length _ _ _, fun k => ?_, fun x =>
    ⟨fun s hs => sv_emit_of_valid _ _ _ _ hs, ?_⟩⟩
  · unfold mulS
    split_ifs
    · exact emit_out_valid hM.1 hσ _
    · trivial
  have hP : bv W (fun i => sv x G (a i)) * bv W (fun i => sv x G (b i)) < 2 ^ (2 * W) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul'' (bv_lt _ _) (bv_lt _ _)
  rw [← bv_testBit hP]
  refine bv_congr fun k hk => ?_
  unfold mulS
  rw [dite_eq_left hk]
  show sv x (emit G M (mulσ a b)) _ = _
  rw [sv_emit_out _ _ _ _ hσ]
  refine (congrFun (hM.2.2 (fun k => sv x G (mulσ a b k)) trivial) ⟨k, hk⟩).trans ?_
  show Nat.testBit (binVal _ * binVal _) k = _
  rw [bv_eq_binVal, bv_eq_binVal]
  rfl

end C11Up

end EpRigidity
