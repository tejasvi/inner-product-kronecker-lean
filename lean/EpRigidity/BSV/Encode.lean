import EpRigidity.BSV.Machine

/-!
# Paper I, Appendix B: the bit encoding of records

A record is a bit string with the fields of Appendix B ("Records"): the timestamp (`ℓ` bits), the
two state codes, and for each tape the position (`ℓ` bits), the two symbol codes and the move code.
Here the bit positions form the type `RecIdx M ℓ` (a sum of the field widths), and `enc ℓ A` is the
bit string of `A`. The code of a state or a symbol is the binary numeral of its index in a fixed
enumeration (`|Q|`, resp. `|Γ|` bits); a move has a 2-bit code.

* `enc_injective`: records whose timestamp and positions are below `2^ℓ` are determined by their
  bit strings.
* `TIMEb`, `MEMb`: the predicates `TIME`, `MEM_i` on bit strings (the bit strings of two records in
  range satisfying the predicate). These are the functions that the circuits of Appendix B compute.
-/

namespace EpRigidity.BSV

open Function

/-- The `w` low bits of `v`. -/
def numBits (w v : ℕ) : Fin w → Bool := fun i => v.testBit i

theorem numBits_injective {w v v' : ℕ} (hv : v < 2 ^ w) (hv' : v' < 2 ^ w)
    (h : numBits w v = numBits w v') : v = v' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact congrFun h ⟨i, hi⟩
  · push Not at hi
    have h1 : v < 2 ^ i := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hi)
    have h2 : v' < 2 ^ i := lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by norm_num) hi)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- The code of an element of a finite type: the binary numeral of its index (`|α|` bits). -/
noncomputable def code {α : Type*} [Fintype α] (a : α) : Fin (Fintype.card α) → Bool :=
  numBits (Fintype.card α) (Fintype.equivFin α a)

theorem code_injective {α : Type*} [Fintype α] : Injective (code (α := α)) := by
  intro a b h
  have h1 := numBits_injective (lt_trans (Fintype.equivFin α a).isLt Nat.lt_two_pow_self)
    (lt_trans (Fintype.equivFin α b).isLt Nat.lt_two_pow_self) h
  exact (Fintype.equivFin α).injective (Fin.ext h1)

/-- The index of a move. -/
def Move.idx : Move → ℕ
  | .left => 0
  | .stay => 1
  | .right => 2

theorem Move.idx_lt (m : Move) : m.idx < 2 ^ 2 := by cases m <;> decide

theorem Move.idx_injective : Injective Move.idx := by
  intro a b h; cases a <;> cases b <;> simp_all [Move.idx]

/-- The bit positions of a record: the timestamp, the two state codes, and for each tape the
position, the two symbol codes and the move code. -/
abbrev RIdx (k ℓ wQ wΓ : ℕ) : Type :=
  Fin ℓ ⊕ (Fin wQ ⊕ (Fin wQ ⊕ (Fin k × (Fin ℓ ⊕ (Fin wΓ ⊕ (Fin wΓ ⊕ Fin 2))))))

variable {k : ℕ} {M : TM k}

/-- The bit positions of a record of `M` with `ℓ`-bit timestamps and positions. -/
abbrev RecIdx (M : TM k) (ℓ : ℕ) : Type := RIdx k ℓ (Fintype.card M.Q) (Fintype.card M.Γ)

/-- The bit string of a record. -/
noncomputable def enc (ℓ : ℕ) (A : Record M) : RecIdx M ℓ → Bool :=
  Sum.elim (numBits ℓ A.ts) <| Sum.elim (code A.q) <| Sum.elim (code A.q') <|
    fun p => Sum.elim (numBits ℓ (A.pos p.1)) (Sum.elim (code (A.rd p.1))
      (Sum.elim (code (A.wr p.1)) (numBits 2 (A.mv p.1).idx))) p.2

/-- The timestamp and the positions of `A` are below `2^ℓ`. -/
def InRange (ℓ : ℕ) (A : Record M) : Prop := A.ts < 2 ^ ℓ ∧ ∀ i, A.pos i < 2 ^ ℓ

theorem InRange.of_WF {ℓ : ℕ} {A : Record M} (h : Record.WF (2 ^ ℓ) A) : InRange ℓ A :=
  ⟨h.1, h.2.1⟩

theorem enc_injective {ℓ : ℕ} {A B : Record M} (hA : InRange ℓ A) (hB : InRange ℓ B)
    (h : enc ℓ A = enc ℓ B) : A = B := by
  have hf := fun j => congrFun h j
  apply Record.ext
  · exact numBits_injective hA.1 hB.1 (funext fun j => hf (Sum.inl j))
  · exact code_injective (funext fun j => hf (Sum.inr (Sum.inl j)))
  · exact code_injective (funext fun j => hf (Sum.inr (Sum.inr (Sum.inl j))))
  · funext i
    exact numBits_injective (hA.2 i) (hB.2 i)
      (funext fun j => hf (Sum.inr (Sum.inr (Sum.inr (i, Sum.inl j)))))
  · funext i
    exact code_injective (funext fun j => hf (Sum.inr (Sum.inr (Sum.inr (i, Sum.inr (Sum.inl j))))))
  · funext i
    exact code_injective
      (funext fun j => hf (Sum.inr (Sum.inr (Sum.inr (i, Sum.inr (Sum.inr (Sum.inl j)))))))
  · funext i
    exact Move.idx_injective (numBits_injective (Move.idx_lt _) (Move.idx_lt _)
      (funext fun j => hf (Sum.inr (Sum.inr (Sum.inr (i, Sum.inr (Sum.inr (Sum.inr j))))))))

/-- `TIME` on bit strings. -/
def TIMEb (ℓ : ℕ) (u v : RecIdx M ℓ → Bool) : Prop :=
  ∃ A B : Record M, u = enc ℓ A ∧ v = enc ℓ B ∧ InRange ℓ A ∧ InRange ℓ B ∧
    Record.TIME (2 ^ ℓ) A B

/-- `MEM_i` on bit strings. -/
def MEMb (ℓ : ℕ) {n : ℕ} (hk : 0 < k) (x : Fin n → Bool) (i : Fin k)
    (u v : RecIdx M ℓ → Bool) : Prop :=
  ∃ A B : Record M, u = enc ℓ A ∧ v = enc ℓ B ∧ InRange ℓ A ∧ InRange ℓ B ∧
    Record.MEM (2 ^ ℓ) hk x i A B

end EpRigidity.BSV
