import EpRigidity.Proofs.V6.C11UpModP

/-!
# The circuit for integer multiplication (Theorem 5.34 (ii))

Let `b ≥ 1`, `m ≥ 1` with `n ≤ b m` and `m ≤ 2^b`, and a prime `2^{3b} < p < 2^{3b+1}`; codes in
`𝔽_p` have `L = 3b + 1` bits. Write `a = ∑_i a_i 2^{b i}` and `a' = ∑_j a'_j 2^{b j}` with blocks
`0 ≤ a_i, a'_j < 2^b` (`blk`). The convolution `c_k = ∑_{i+j=k} a_i a'_j` (`cval`) satisfies
`c_k < m 2^{2b} ≤ 2^{3b} < p`, so `c_k` is the value at the blocks of the coefficient `k` of the
product of two length-`m` polynomials over `𝔽_p`, read as a number in `[0, p)`.

* The arithmetic circuit over `𝔽_p` is compiled with the circuits for the field operations of
  `𝔽_p` (`gadP`); the input code of block `i` reads the input bits `b i, …, b i + b − 1`
  (`inS2`). The source `cS k o` carries the binary digit `o` of `c_k` (`cst_spec`).
* Recombination: `∑_k c_k 2^{b k} = a a'` (`conv_identity`). Split every `c_k < 2^{3b}` into its
  three digits `D(k, r) < 2^b` in base `2^b`; the three numbers `A_r = ∑_k D(k, r) 2^{b(k+r)}`
  (`r = 0, 1, 2`) have their digits in disjoint blocks, so their bits are sources of the compiled
  circuit (`aS`, `aS_bv`), and `A_0 + A_1 + A_2 = a a'` is computed by two adders.
-/

open Finset

namespace EpRigidity

namespace C11Up

open C11Circ

/-! ## Binary values in blocks -/

theorem bv_chunks (b J : ℕ) (f : ℕ → Bool) :
    bv (b * J) f = ∑ j ∈ range J, 2 ^ (b * j) * bv b (fun l => f (b * j + l)) := by
  induction J with
  | zero => simp [bv]
  | succ J ih => rw [Nat.mul_succ, bv_split, ih, Finset.sum_range_succ]

theorem bv_zero_ext {w W : ℕ} (h : w ≤ W) {f : ℕ → Bool}
    (hf : ∀ t, w ≤ t → t < W → f t = false) : bv W f = bv w f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bv_split]
  have : bv d (fun i => f (w + i)) = 0 := by
    rw [bv_congr (g := fun _ => false) fun i hi => hf _ (by omega) (by omega)]
    simp [bv]
  rw [this, mul_zero, add_zero]

theorem bv_lead_zero (s w : ℕ) {f : ℕ → Bool} (hf : ∀ t < s, f t = false) :
    bv (s + w) f = 2 ^ s * bv w (fun t => f (s + t)) := by
  rw [bv_split]
  have : bv s f = 0 := by
    rw [bv_congr (g := fun _ => false) fun i hi => hf i hi]
    simp [bv]
  rw [this, zero_add]

/-- `∑_k 2^{b k} ∑_{i+j=k} A_i B_j = (∑_i 2^{b i} A_i)(∑_j 2^{b j} B_j)`. -/
theorem conv_identity (m b : ℕ) (A B : ℕ → ℕ) :
    ∑ k ∈ range (2 * m), 2 ^ (b * k) *
        ∑ q ∈ univ.filter (fun q : Fin m × Fin m => (q.1 : ℕ) + q.2 = k), A q.1 * B q.2 =
      (∑ i ∈ range m, 2 ^ (b * i) * A i) * ∑ j ∈ range m, 2 ^ (b * j) * B j := by
  have h1 : ∀ k ∈ range (2 * m), 2 ^ (b * k) *
      ∑ q ∈ univ.filter (fun q : Fin m × Fin m => (q.1 : ℕ) + q.2 = k), A q.1 * B q.2 =
      ∑ q ∈ univ.filter (fun q : Fin m × Fin m => (q.1 : ℕ) + q.2 = k),
        2 ^ (b * ((q.1 : ℕ) + q.2)) * (A q.1 * B q.2) := by
    intro k _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_fiberwise_of_maps_to (g := fun q : Fin m × Fin m =>
    (q.1 : ℕ) + q.2) (fun q _ => by simp only [Finset.mem_range]; omega)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => 2 ^ (b * i) * A i),
    ← Fin.sum_univ_eq_sum_range (fun j => 2 ^ (b * j) * B j), Finset.sum_mul_sum,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, pow_add]; ring

/-! ## The setting -/

section Setup

variable (n b m p : ℕ)

/-- The input bits, extended by zeros beyond `n`. -/
def ext (x : Fin n → Bool) (t : ℕ) : Bool := if h : t < n then x ⟨t, h⟩ else false

/-- The value of block `i`: the bits `x_{b i}, …, x_{b i + b − 1}`. -/
def blk (x : Fin n → Bool) (i : ℕ) : ℕ := bv b (fun l => ext n x (b * i + l))

/-- The convolution `c_k = ∑_{i+j=k} a_i a'_j` of the blocks. -/
def cval (z : Fin n ⊕ Fin n → Bool) (k : ℕ) : ℕ :=
  ∑ q ∈ univ.filter (fun q : Fin m × Fin m => (q.1 : ℕ) + q.2 = k),
    blk n b (fun t => z (Sum.inl t)) q.1 * blk n b (fun t => z (Sum.inr t)) q.2

/-- The sources of the code of a block of the first (`inl`) or the second (`inr`) operand. -/
def inS2 : Fin m ⊕ Fin m → Fin (3 * b + 1) → BoolSrc (Fin n ⊕ Fin n)
  | .inl i, l =>
    if h : (l : ℕ) < b ∧ b * i + l < n then .inp (.inl ⟨b * i + l, h.2⟩) else .const false
  | .inr i, l =>
    if h : (l : ℕ) < b ∧ b * i + l < n then .inp (.inr ⟨b * i + l, h.2⟩) else .const false

/-- The point of `𝔽_p^{2m}` given by the blocks. -/
def Xp (z : Fin n ⊕ Fin n → Bool) : Fin m ⊕ Fin m → ZMod p
  | .inl i => (blk n b (fun t => z (Sum.inl t)) i : ZMod p)
  | .inr j => (blk n b (fun t => z (Sum.inr t)) j : ZMod p)

variable [Fact p.Prime]
  (M : BoolCircuit (Fin (3 * b + 1 + 1) ⊕ Fin (3 * b + 1 + 1)) (Fin (2 * (3 * b + 1 + 1))))
  (gates : List (AGate (ZMod p) (Fin m ⊕ Fin m))) (jk : ℕ → ℕ)

/-- The compiled arithmetic circuit over `𝔽_p`. -/
def cst : List (BoolGate (Fin n ⊕ Fin n)) × List (Fin (3 * b + 1) → BoolSrc (Fin n ⊕ Fin n)) :=
  compile (gadP (3 * b + 1) p M) (inS2 n b m) gates

/-- The binary digit `o` of `c_k`. -/
def cS (k o : ℕ) : BoolSrc (Fin n ⊕ Fin n) :=
  if h : k < 2 * m - 1 ∧ o < 3 * b + 1 then codeS (cst n b m p M gates).2 (jk k) ⟨o, h.2⟩
  else .const false

/-- The bit `t` of the summand `A_r`. -/
def aS (r t : ℕ) : BoolSrc (Fin n ⊕ Fin n) :=
  if b * r ≤ t then cS n b m p M gates jk ((t - b * r) / b) (b * r + (t - b * r) % b)
  else .const false

/-- The width of the summands. -/
def Wd : ℕ := b * (2 * m + 2)

/-- The circuit for integer multiplication: the first adder computes `A_0 + A_1`, the second adds
`A_2`. -/
def intCirc : BoolCircuit (Fin n ⊕ Fin n) (Fin (2 * n)) :=
  ⟨addG false (sumS (cst n b m p M gates).1.length (.const false) (Wd b m))
      (aS n b m p M gates jk 2) (.const false)
      (addG false (aS n b m p M gates jk 0) (aS n b m p M gates jk 1) (.const false)
        (cst n b m p M gates).1 (Wd b m)) (Wd b m + 1),
    fun k => sumS (addG false (aS n b m p M gates jk 0) (aS n b m p M gates jk 1) (.const false)
        (cst n b m p M gates).1 (Wd b m)).length (.const false) (Wd b m + 1) k⟩

end Setup

variable {n b m p : ℕ}

theorem blk_lt (x : Fin n → Bool) (i : ℕ) : blk n b x i < 2 ^ b := bv_lt _ _

theorem cval_eq_zero (z : Fin n ⊕ Fin n → Bool) {k : ℕ} (hk : 2 * m - 1 ≤ k) :
    cval n b m z k = 0 := by
  unfold cval
  rw [Finset.sum_eq_zero]
  intro q hq
  have := (Finset.mem_filter.1 hq).2
  have h1 := q.1.2
  have h2 := q.2.2
  omega

theorem cval_lt (z : Fin n ⊕ Fin n → Bool) (hm2 : m ≤ 2 ^ b) (k : ℕ) :
    cval n b m z k < 2 ^ (3 * b) := by
  unfold cval
  have hcard : (univ.filter (fun q : Fin m × Fin m => (q.1 : ℕ) + q.2 = k)).card ≤ m := by
    calc (univ.filter (fun q : Fin m × Fin m => (q.1 : ℕ) + q.2 = k)).card
        ≤ (univ : Finset (Fin m)).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.1) (fun q _ => Finset.mem_univ _) ?_
          intro q hq q' hq' he
          have e1 := (Finset.mem_filter.1 hq).2
          have e2 := (Finset.mem_filter.1 hq').2
          have he' : q.1 = q'.1 := he
          have h3 := congrArg Fin.val he'
          exact Prod.ext he' (Fin.ext (by omega))
      _ = m := by simp
  have hterm : ∀ q ∈ univ.filter (fun q : Fin m × Fin m => (q.1 : ℕ) + q.2 = k),
      blk n b (fun t => z (Sum.inl t)) q.1 * blk n b (fun t => z (Sum.inr t)) q.2 ≤
        2 ^ (2 * b) - 1 := by
    intro q _
    have h1 := blk_lt (n := n) (b := b) (fun t => z (Sum.inl t)) q.1
    have h2 := blk_lt (n := n) (b := b) (fun t => z (Sum.inr t)) q.2
    have : blk n b (fun t => z (Sum.inl t)) q.1 * blk n b (fun t => z (Sum.inr t)) q.2 <
        2 ^ b * 2 ^ b := Nat.mul_lt_mul'' h1 h2
    rw [two_mul, pow_add]
    omega
  calc _ ≤ (univ.filter (fun q : Fin m × Fin m => (q.1 : ℕ) + q.2 = k)).card *
        (2 ^ (2 * b) - 1) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ m * (2 ^ (2 * b) - 1) := Nat.mul_le_mul_right _ hcard
    _ < 2 ^ b * 2 ^ (2 * b) := by
        have : 0 < 2 ^ (2 * b) := by positivity
        calc m * (2 ^ (2 * b) - 1) ≤ 2 ^ b * (2 ^ (2 * b) - 1) := Nat.mul_le_mul_right _ hm2
          _ < 2 ^ b * 2 ^ (2 * b) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 2 ^ (3 * b) := by rw [← pow_add]; congr 1; ring

/-- The input `a` is the sum of its blocks. -/
theorem binVal_blocks (hnb : n ≤ b * m) (x : Fin n → Bool) :
    binVal x = ∑ i ∈ range m, 2 ^ (b * i) * blk n b x i := by
  have h1 : binVal x = bv n (ext n x) := by
    rw [bv_eq_binVal]
    congr 1
    funext i
    simp [ext, i.2]
  rw [h1, ← bv_zero_ext hnb (fun t ht _ => by simp [ext, show ¬ t < n by omega]), bv_chunks]
  rfl

/-- The value at the point given by the blocks of the coefficient `k` is `c_k`. -/
theorem eval_coeff_Xp [Fact p.Prime] (z : Fin n ⊕ Fin n → Bool) (k : ℕ) :
    MvPolynomial.eval (Xp n b m p z) (polyProdCoeff (ZMod p) m k) = (cval n b m z k : ZMod p) := by
  unfold polyProdCoeff cval
  simp only [map_sum, map_mul, MvPolynomial.eval_X, Nat.cast_sum, Nat.cast_mul]
  rfl

/-! ## The compiled circuit and the summands -/

section Spec

variable [Fact p.Prime]
  {M : BoolCircuit (Fin (3 * b + 1 + 1) ⊕ Fin (3 * b + 1 + 1)) (Fin (2 * (3 * b + 1 + 1)))}
  {gates : List (AGate (ZMod p) (Fin m ⊕ Fin m))} {jk : ℕ → ℕ}

theorem inS2_valid (i : Fin m ⊕ Fin m) (l : Fin (3 * b + 1)) : (inS2 n b m i l).Valid 0 := by
  cases i <;> simp only [inS2] <;> split_ifs <;> trivial

theorem inS2_val (hp1 : 2 ^ (3 * b) < p) (z : Fin n ⊕ Fin n → Bool) (i : Fin m ⊕ Fin m)
    (l : Fin (3 * b + 1)) :
    sv z [] (inS2 n b m i l) = encP (3 * b + 1) p (Xp n b m p z i) l := by
  have hblk : ∀ (x : Fin n → Bool) (j : ℕ), ((blk n b x j : ZMod p)).val = blk n b x j := by
    intro x j
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans (lt_of_lt_of_le (blk_lt x j)
      (Nat.pow_le_pow_right two_pos (by omega))) hp1)]
  cases i with
  | inl i =>
    show _ = ((blk n b (fun t => z (Sum.inl t)) i : ZMod p)).val.testBit l
    rw [hblk, blk, testBit_bv]
    simp only [inS2, ext]
    by_cases h1 : (l : ℕ) < b <;> by_cases h2 : b * i + l < n <;> simp [h1, h2]
  | inr i =>
    show _ = ((blk n b (fun t => z (Sum.inr t)) i : ZMod p)).val.testBit l
    rw [hblk, blk, testBit_bv]
    simp only [inS2, ext]
    by_cases h1 : (l : ℕ) < b <;> by_cases h2 : b * i + l < n <;> simp [h1, h2]

/-- The facts about the compiled circuit. -/
theorem cst_spec (hb : 1 ≤ b) (hm2 : m ≤ 2 ^ b) (hp1 : 2 ^ (3 * b) < p)
    (hp2 : p < 2 ^ (3 * b + 1)) (hM : intMulProblem.SolvedBy (3 * b + 1 + 1) 2 M)
    (hgs : ∀ (j : ℕ) (h : j < gates.length), (gates[j]'h).Valid j)
    (hjk : ∀ k < 2 * m - 1, jk k < gates.length ∧
      (evalAGates [] gates).getD (jk k) 0 = polyProdCoeff (ZMod p) m k) :
    GOK (cst n b m p M gates).1 ∧
      (cst n b m p M gates).1.length ≤ (3 * M.size + 25 * (3 * b + 1) + 50) * gates.length ∧
      (∀ k o, (cS n b m p M gates jk k o).Valid (cst n b m p M gates).1.length) ∧
      ∀ z k o, sv z (cst n b m p M gates).1 (cS n b m p M gates jk k o) =
        (cval n b m z k).testBit o := by
  have hgood := gadP_good (L := 3 * b + 1) (p := p) (by omega)
    (by rw [show 3 * b + 1 - 1 = 3 * b by omega]; exact hp1) hp2 hM
  obtain ⟨hok, hsz, hval, hcode⟩ := compile_spec (gadP (3 * b + 1) p M) hgood (inS2 n b m)
    inS2_valid (Xp n b m p) (fun z i l => inS2_val hp1 z i l) gates hgs
  refine ⟨hok, hsz, fun k o => ?_, fun z k o => ?_⟩
  · unfold cS
    split_ifs with h
    · exact hval _ (hjk k h.1).1 _
    · trivial
  · unfold cS
    split_ifs with h
    · have e := congrFun (hcode z _ (hjk k h.1).1) ⟨o, h.2⟩
      rw [avals_getD_of_eq (Xp n b m p z) (hjk k h.1).2, eval_coeff_Xp] at e
      refine e.trans ?_
      show ((cval n b m z k : ZMod p)).val.testBit o = _
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans (cval_lt z hm2 k) hp1)]
    · rcases not_and_or.1 h with h' | h'
      · rw [cval_eq_zero z (by omega)]; simp
      · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (cval_lt z hm2 k)
          (Nat.pow_le_pow_right two_pos (by omega)))).symm

/-- The value of the summand `A_r`. -/
theorem aS_bv (hb : 1 ≤ b) (hcS : ∀ z k o, sv z (cst n b m p M gates).1 (cS n b m p M gates jk k o)
      = (cval n b m z k).testBit o)
    (z : Fin n ⊕ Fin n → Bool) (r : ℕ) (hr : r ≤ 2) :
    bv (Wd b m) (fun t => sv z (cst n b m p M gates).1 (aS n b m p M gates jk r t)) =
      2 ^ (b * r) * ∑ k ∈ range (2 * m),
        2 ^ (b * k) * bv b (fun l => (cval n b m z k).testBit (b * r + l)) := by
  have hv : ∀ t, sv z (cst n b m p M gates).1 (aS n b m p M gates jk r t) =
      if b * r ≤ t then (cval n b m z ((t - b * r) / b)).testBit (b * r + (t - b * r) % b)
      else false := by
    intro t
    unfold aS
    split_ifs <;> simp [hcS]
  have hW : b * r + b * (2 * m) ≤ Wd b m := by
    unfold Wd
    have : b * r ≤ b * 2 := Nat.mul_le_mul_left b hr
    rw [mul_add]; omega
  rw [bv_zero_ext hW, bv_lead_zero, bv_chunks]
  · congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1
    refine bv_congr fun l hl => ?_
    rw [hv, ite_eq_left (by omega)]
    have e1 : (b * r + (b * k + l) - b * r) / b = k := by
      rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hl, zero_add]
    have e2 : (b * r + (b * k + l) - b * r) % b = l := by
      rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    rw [e1, e2]
  · intro t ht
    rw [hv, ite_eq_right (by omega)]
  · intro t h1 h2
    rw [hv]
    split_ifs with h
    · rw [cval_eq_zero z]
      · simp
      · have : 2 * m ≤ (t - b * r) / b := by
          rw [Nat.le_div_iff_mul_le (by omega), show 2 * m * b = b * (2 * m) by ring]
          omega
        omega
    · rfl

/-- **The circuit for integer multiplication**: correct, with at most
`(3 |M| + 25 L + 50) |gates| + 10 b (2m + 2) + 5` gates. -/
theorem intCirc_spec (hb : 1 ≤ b) (hnb : n ≤ b * m) (hm2 : m ≤ 2 ^ b) (hp1 : 2 ^ (3 * b) < p)
    (hp2 : p < 2 ^ (3 * b + 1)) (hM : intMulProblem.SolvedBy (3 * b + 1 + 1) 2 M)
    (hgs : ∀ (j : ℕ) (h : j < gates.length), (gates[j]'h).Valid j)
    (hjk : ∀ k < 2 * m - 1, jk k < gates.length ∧
      (evalAGates [] gates).getD (jk k) 0 = polyProdCoeff (ZMod p) m k) :
    intMulProblem.SolvedBy n 2 (intCirc n b m p M gates jk) ∧
      (intCirc n b m p M gates jk).size ≤
        (3 * M.size + 25 * (3 * b + 1) + 50) * gates.length + 10 * Wd b m + 5 := by
  obtain ⟨hok, hsz, hval, hcS⟩ := cst_spec hb hm2 hp1 hp2 hM hgs hjk
  have haV : ∀ r t, (aS n b m p M gates jk r t).Valid (cst n b m p M gates).1.length := by
    intro r t; unfold aS; split_ifs
    · exact hval _ _
    · trivial
  obtain ⟨hok1, hv1, hx1⟩ := addG_spec false (aS n b m p M gates jk 0) (aS n b m p M gates jk 1)
    (.const false) hok (Wd b m) (fun t _ => haV 0 t) (fun t _ => haV 1 t) trivial
  set G1 := addG false (aS n b m p M gates jk 0) (aS n b m p M gates jk 1) (.const false)
    (cst n b m p M gates).1 (Wd b m) with hG1
  have hl1 : G1.length = (cst n b m p M gates).1.length + 5 * Wd b m :=
    addG_length _ _ _ _ _ _
  obtain ⟨hok2, hv2, hx2⟩ := addG_spec false
    (sumS (cst n b m p M gates).1.length (.const false) (Wd b m)) (aS n b m p M gates jk 2)
    (.const false) hok1 (Wd b m + 1) (fun i _ => hv1 i)
    (fun t _ => vmono (haV 2 t) (by rw [hl1]; omega)) trivial
  refine ⟨⟨⟨hok2.1, fun (k : Fin (2 * n)) => hv2 k⟩, hok2.2,
    fun (z : Fin n ⊕ Fin n → Bool) _ => funext fun (k : Fin (2 * n)) => ?_⟩, ?_⟩
  · obtain ⟨hpre1, hval1⟩ := hx1 z
    obtain ⟨-, hval2⟩ := hx2 z
    have hA := fun r (hr : r ≤ 2) => aS_bv (M := M) (gates := gates) (jk := jk) hb hcS z r hr
    simp only [Bool.false_xor, sv_const, Bool.toNat_false, add_zero] at hval1 hval2
    rw [hA 0 (by omega), hA 1 (by omega)] at hval1
    rw [hval1] at hval2
    have hW2 : sv z (cst n b m p M gates).1 (aS n b m p M gates jk 2 (Wd b m)) = false := by
      unfold aS
      split_ifs with h
      · rw [hcS, cval_eq_zero z]
        · simp
        · have e : Wd b m - b * 2 = b * (2 * m) := by unfold Wd; rw [mul_add]; omega
          rw [e, Nat.mul_div_cancel_left _ (by omega)]
          omega
      · rfl
    have hA2 : bv (Wd b m + 1)
        (fun t => sv z G1 (aS n b m p M gates jk 2 t)) =
        bv (Wd b m) (fun t => sv z (cst n b m p M gates).1 (aS n b m p M gates jk 2 t)) := by
      rw [bv_succ, hpre1 _ (haV 2 _), hW2, Bool.toNat_false, zero_mul, add_zero]
      exact bv_congr fun t _ => hpre1 _ (haV 2 t)
    have hd : ∀ k, cval n b m z k =
        2 ^ (b * 0) * bv b (fun l => (cval n b m z k).testBit (b * 0 + l)) +
        2 ^ (b * 1) * bv b (fun l => (cval n b m z k).testBit (b * 1 + l)) +
        2 ^ (b * 2) * bv b (fun l => (cval n b m z k).testBit (b * 2 + l)) := by
      intro k
      have e := bv_chunks b 3 (fun i => (cval n b m z k).testBit i)
      rw [bv_testBit (by rw [mul_comm]; exact cval_lt z hm2 k)] at e
      conv_lhs => rw [e]
      simp [Finset.sum_range_succ]
    have htot : bv (Wd b m + 1 + 1) (fun i => sv z (intCirc n b m p M gates jk).gates
        (sumS G1.length (.const false) (Wd b m + 1) i)) =
        binVal (fun i => z (Sum.inl i)) * binVal (fun j => z (Sum.inr j)) := by
      change bv (Wd b m + 1 + 1) (fun i => sv z (addG false
        (sumS (cst n b m p M gates).1.length (.const false) (Wd b m)) (aS n b m p M gates jk 2)
        (.const false) G1 (Wd b m + 1))
        (sumS G1.length (.const false) (Wd b m + 1) i)) = _
      rw [hval2, hA2, hA 2 (by omega), binVal_blocks hnb, binVal_blocks hnb, ← conv_identity]
      change _ = ∑ k ∈ range (2 * m), 2 ^ (b * k) * cval n b m z k
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_rhs => rw [hd k]
      ring
    have hk : (k : ℕ) < Wd b m + 1 + 1 := by
      have e : Wd b m = 2 * (b * m) + 2 * b := by unfold Wd; ring
      have := k.2
      omega
    exact bv_val_bits htot hk
  · show (addG _ _ _ _ _ _).length ≤ _
    rw [addG_length, hl1]
    omega

end Spec

end C11Up

end EpRigidity
