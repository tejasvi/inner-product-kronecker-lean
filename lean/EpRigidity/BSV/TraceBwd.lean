import EpRigidity.BSV.TraceFwd

/-!
# Paper I, Lemma B.2 (trace lemma), direction (ii) ⇒ (i): the records

Let records `R(ξ)` and permutations `σ₀, …, σ_k` pass the checks (`TraceChecks`), `T = 2^ℓ`.
* The timestamps: `ts(R(σ₀ ξ)) ≡ ts(R(ξ)) + 1 (mod T)`, so `ts ∘ R` is a bijection onto
  `[0, T−1]` (`tsEquiv`); `rec t` is the record with timestamp `t`. `TIME` gives `WF`, `STEP` between
  consecutive records, `INIT` for `rec 0` and `q'(rec (T−1)) = q_acc`.
* The memory (`mem_struct`): for each tape `i`, every record either reads what the latest earlier
  access to its cell wrote, or is the first access to its cell and reads a symbol allowed by
  `InitAllowed`. This is the counting argument: `σ_i` increases `key_i` except at one point, so it is
  the successor in the order of `key_i` (`forced_successor`).
-/

namespace EpRigidity.BSV

open Function Record

variable {k : ℕ} {M : TM k} {n ℓ : ℕ} {hk : 0 < k} {x : Fin n → Bool}
  {R : (Fin ℓ → Bool) → Record M} {σ : Fin (k + 1) → Equiv.Perm (Fin ℓ → Bool)}

namespace TraceChecks

variable (h : TraceChecks hk x R σ)
include h

theorem ts_lt (ξ : Fin ℓ → Bool) : (R ξ).ts < 2 ^ ℓ := (h ξ).1.1.1

theorem ts_succ (ξ : Fin ℓ → Bool) :
    (R (σ 0 ξ)).ts = ((R ξ).ts + 1) % 2 ^ ℓ := by
  have hlt := h.ts_lt ξ
  rcases (h ξ).1.2.2 with ⟨hne, hts, -⟩ | ⟨heq, hts, -, -⟩
  · rw [hts, Nat.mod_eq_of_lt (by omega)]
  · rw [hts, heq, Nat.sub_add_cancel (Nat.one_le_two_pow), Nat.mod_self]

theorem ts_iter (j : ℕ) (ξ : Fin ℓ → Bool) :
    (R ((σ 0)^[j] ξ)).ts = ((R ξ).ts + j) % 2 ^ ℓ := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt (h.ts_lt ξ)]
  | succ j ih =>
    rw [iterate_succ_apply', h.ts_succ, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    ring_nf

/-- The timestamp as a map to `Fin T`. -/
def tsFin (ξ : Fin ℓ → Bool) : Fin (2 ^ ℓ) := ⟨(R ξ).ts, h.ts_lt ξ⟩

theorem tsFin_bijective : Bijective h.tsFin := by
  have hsurj : Surjective h.tsFin := by
    intro t
    -- start anywhere and shift
    let ξ₀ : Fin ℓ → Bool := fun _ => false
    let j := (t + 2 ^ ℓ - (R ξ₀).ts) % 2 ^ ℓ
    refine ⟨(σ 0)^[j] ξ₀, Fin.ext ?_⟩
    simp only [tsFin]
    rw [h.ts_iter]
    have h1 := h.ts_lt ξ₀
    have h2 := t.isLt
    simp only [j]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : (R ξ₀).ts + (t + 2 ^ ℓ - (R ξ₀).ts) = t + 2 ^ ℓ := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by simp⟩

/-- The timestamp as a bijection `{0,1}^ℓ ≃ [0, T−1]`. -/
noncomputable def tsEquiv : (Fin ℓ → Bool) ≃ Fin (2 ^ ℓ) :=
  Equiv.ofBijective h.tsFin h.tsFin_bijective

/-- The record with timestamp `t`. -/
noncomputable def rec (t : Fin (2 ^ ℓ)) : Record M := R (h.tsEquiv.symm t)

theorem rec_ts (t : Fin (2 ^ ℓ)) : (h.rec t).ts = t := by
  have := congrArg Fin.val (h.tsEquiv.apply_symm_apply t)
  exact this

theorem eq_of_ts {ξ ξ' : Fin ℓ → Bool} (he : (R ξ).ts = (R ξ').ts) : ξ = ξ' :=
  h.tsFin_bijective.1 (Fin.ext he)

theorem symm_eq_of_ts (ξ : Fin ℓ → Bool) (t : Fin (2 ^ ℓ)) (he : (R ξ).ts = t) :
    h.tsEquiv.symm t = ξ := by
  apply h.eq_of_ts
  rw [he]; exact h.rec_ts t

theorem rec_WF (t : Fin (2 ^ ℓ)) : WF (2 ^ ℓ) (h.rec t) := (h _).1.1

theorem rec_STEP (t : Fin (2 ^ ℓ)) (ht : (t : ℕ) + 1 < 2 ^ ℓ) :
    STEP (h.rec t) (h.rec ⟨t + 1, ht⟩) := by
  have hT := (h (h.tsEquiv.symm t)).1
  rcases hT.2.2 with ⟨_, hts, hstep⟩ | ⟨heq, -, -, -⟩
  · have hσ : σ 0 (h.tsEquiv.symm t) = h.tsEquiv.symm ⟨t + 1, ht⟩ := by
      symm
      apply h.symm_eq_of_ts
      rw [hts]
      show (h.rec t).ts + 1 = (t : ℕ) + 1
      rw [h.rec_ts]
    unfold rec
    rw [← hσ]
    exact hstep
  · exfalso
    have : (h.rec t).ts = 2 ^ ℓ - 1 := heq
    rw [h.rec_ts] at this
    omega

theorem rec_INIT : INIT (h.rec ⟨0, Nat.two_pow_pos ℓ⟩) := by
  have hT := (h (h.tsEquiv.symm ⟨2 ^ ℓ - 1, by have := Nat.two_pow_pos ℓ; omega⟩)).1
  have hts : (h.rec ⟨2 ^ ℓ - 1, by have := Nat.two_pow_pos ℓ; omega⟩).ts = 2 ^ ℓ - 1 := h.rec_ts _
  rcases hT.2.2 with ⟨hne, -, -⟩ | ⟨-, hts0, hinit, -⟩
  · exact absurd hts hne
  · have hσ : σ 0 (h.tsEquiv.symm ⟨2 ^ ℓ - 1, by have := Nat.two_pow_pos ℓ; omega⟩) =
        h.tsEquiv.symm ⟨0, Nat.two_pow_pos ℓ⟩ := by
      symm; apply h.symm_eq_of_ts; exact hts0
    unfold rec
    rw [← hσ]
    exact hinit

theorem rec_last_acc :
    (h.rec ⟨2 ^ ℓ - 1, by have := Nat.two_pow_pos ℓ; omega⟩).q' = M.qacc := by
  have hT := (h (h.tsEquiv.symm ⟨2 ^ ℓ - 1, by have := Nat.two_pow_pos ℓ; omega⟩)).1
  have hts : (h.rec ⟨2 ^ ℓ - 1, by have := Nat.two_pow_pos ℓ; omega⟩).ts = 2 ^ ℓ - 1 := h.rec_ts _
  rcases hT.2.2 with ⟨hne, -, -⟩ | ⟨-, -, -, hacc⟩
  · exact absurd hts hne
  · exact hacc

/-! ### The memory structure -/

/-- The key `(pos_i, ts)` of `R(ξ)`. -/
def key (i : Fin k) (ξ : Fin ℓ → Bool) : ℕ ×ₗ ℕ := toLex ((R ξ).pos i, (R ξ).ts)

theorem key_injective (i : Fin k) : Injective (key (R := R) i) := by
  intro ξ ξ' he
  have h2 := congrArg (fun z => (ofLex z).2) he
  simp only [key, ofLex_toLex] at h2
  exact h.eq_of_ts h2

/-- **The memory structure.** For every record `B = R(ξB)` and tape `i`: either some earlier record
`A` accesses the same cell, `A` is the latest such, and `rd_i(B) = wr_i(A)`; or no earlier record
accesses the cell of `B`, and `RDOK_i(B)`. -/
theorem mem_struct (i : Fin k) (ξB : Fin ℓ → Bool) :
    (∃ ξA, (R ξA).pos i = (R ξB).pos i ∧ (R ξA).ts < (R ξB).ts ∧
        (∀ ξC, (R ξC).pos i = (R ξB).pos i → (R ξC).ts < (R ξB).ts → (R ξC).ts ≤ (R ξA).ts) ∧
        (R ξB).rd i = (R ξA).wr i) ∨
      ((∀ ξC, (R ξC).pos i = (R ξB).pos i → ¬ (R ξC).ts < (R ξB).ts) ∧
        RDOK (2 ^ ℓ) hk x i (R ξB)) := by
  classical
  set s := σ i.succ with hsdef
  set ξA := s.symm ξB with hξA
  have hsA : s ξA = ξB := by simp [hξA]
  have hmem : MEM (2 ^ ℓ) hk x i (R ξA) (R ξB) := by
    have := (h ξA).2 i
    rw [← hsdef, hsA] at this
    exact this
  by_cases hB0 : (R ξB).ts = 0
  · right
    refine ⟨fun ξC _ hC => by rw [hB0] at hC; exact Nat.not_lt_zero _ hC, ?_⟩
    rcases hmem with ⟨_, hok⟩ | ⟨hne, -, -⟩
    · exact hok
    · exact absurd hB0 hne
  · -- `σ_i` increases the key except at the preimage of the record with timestamp `0`
    have hT0 : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
    set z₀ := s.symm (h.tsEquiv.symm ⟨0, hT0⟩) with hz₀
    have hinc : ∀ ξ, ξ ≠ z₀ → key (R := R) i ξ < key (R := R) i (s ξ) := by
      intro ξ hξ
      have hne : (R (s ξ)).ts ≠ 0 := by
        intro h0
        apply hξ
        rw [hz₀]
        apply s.injective
        rw [Equiv.apply_symm_apply]
        exact (h.symm_eq_of_ts (s ξ) ⟨0, hT0⟩ h0).symm
      have hm := (h ξ).2 i
      rw [← hsdef] at hm
      rcases hm with ⟨h0, -⟩ | ⟨-, hlt, -⟩
      · exact absurd h0 hne
      · simp only [key, Prod.Lex.toLex_lt_toLex]
        exact hlt
    have hA0 : ξA ≠ z₀ := by
      intro he
      apply hB0
      rw [← hsA, he, hz₀, Equiv.apply_symm_apply]
      exact h.rec_ts ⟨0, hT0⟩
    have himm := forced_successor (h.key_injective i) s z₀ hinc hA0
    rw [hsA] at himm
    have hlt := hinc ξA hA0
    rw [hsA] at hlt
    simp only [key, Prod.Lex.toLex_lt_toLex] at hlt
    rcases hmem with ⟨h0, -⟩ | ⟨-, -, hrd⟩
    · exact absurd h0 hB0
    by_cases hp : (R ξB).pos i = (R ξA).pos i
    · left
      rw [if_pos hp] at hrd
      have htsA : (R ξA).ts < (R ξB).ts := by
        rcases hlt with h1 | ⟨_, h1⟩
        · exact absurd hp (ne_of_gt h1)
        · exact h1
      refine ⟨ξA, hp.symm, htsA, fun ξC hCp hCt => ?_, hrd⟩
      by_contra hgt
      push Not at hgt
      have h1 : key (R := R) i ξA < key (R := R) i ξC := by
        simp only [key, Prod.Lex.toLex_lt_toLex]
        exact Or.inr ⟨by rw [hCp, hp], hgt⟩
      have h2 := himm ξC h1
      simp only [key, Prod.Lex.toLex_le_toLex] at h2
      rcases h2 with h3 | ⟨_, h3⟩
      · rw [hCp] at h3; exact lt_irrefl _ h3
      · exact absurd h3 (not_le.mpr hCt)
    · right
      rw [if_neg hp] at hrd
      have hpA : (R ξA).pos i < (R ξB).pos i := by
        rcases hlt with h1 | ⟨h1, _⟩
        · exact h1
        · exact absurd h1.symm hp
      refine ⟨fun ξC hCp hCt => ?_, hrd⟩
      have h1 : key (R := R) i ξA < key (R := R) i ξC := by
        simp only [key, Prod.Lex.toLex_lt_toLex]
        exact Or.inl (by rw [hCp]; exact hpA)
      have h2 := himm ξC h1
      simp only [key, Prod.Lex.toLex_le_toLex] at h2
      rcases h2 with h3 | ⟨_, h3⟩
      · rw [hCp] at h3; exact lt_irrefl _ h3
      · exact absurd h3 (not_le.mpr hCt)

end TraceChecks

end EpRigidity.BSV
