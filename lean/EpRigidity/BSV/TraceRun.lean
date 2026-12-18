import EpRigidity.BSV.TraceBwd

/-!
# Paper I, Lemma B.2 (trace lemma): the run, and the lemma

Direction (ii) ⇒ (i), continued. Choose `y_j` as the symbol read by the first access to cell
`n + 1 + j` of tape 1 (`ychoice`; `0` if the cell is never read). Then the run of `M` on `(x, y)`
agrees with the records step by step (`run_matches`, by strong induction, with the memory structure
for the symbols read), so the state after `T` steps is `q'(rec (T−1)) = q_acc`.

`trace_lemma` is Lemma B.2: `M(x, y)` accepts for some `y ∈ {0,1}^T` iff records and permutations
passing the checks exist.
-/

namespace EpRigidity.BSV

open Function Record

variable {k : ℕ} {M : TM k} {n ℓ : ℕ} {hk : 0 < k} {x : Fin n → Bool}
  {R : (Fin ℓ → Bool) → Record M} {σ : Fin (k + 1) → Equiv.Perm (Fin ℓ → Bool)}

namespace TraceChecks

/-- `y_j`: `1` iff the first access to cell `n + 1 + j` of tape 1 reads the symbol `1`. -/
noncomputable def ychoice (_h : TraceChecks hk x R σ) : Fin (2 ^ ℓ) → Bool := by
  classical
  exact fun j => decide (∃ ξ, (R ξ).pos ⟨0, hk⟩ = n + 1 + j ∧
    (∀ ξC, (R ξC).pos ⟨0, hk⟩ = n + 1 + j → ¬ (R ξC).ts < (R ξ).ts) ∧ (R ξ).rd ⟨0, hk⟩ = M.one)

variable (h : TraceChecks hk x R σ)
include h

theorem first_unique {i : Fin k} {ξ ξ' : Fin ℓ → Bool} (hp : (R ξ').pos i = (R ξ).pos i)
    (h1 : ∀ ξC, (R ξC).pos i = (R ξ).pos i → ¬ (R ξC).ts < (R ξ).ts)
    (h2 : ∀ ξC, (R ξC).pos i = (R ξ').pos i → ¬ (R ξC).ts < (R ξ').ts) : ξ' = ξ := by
  apply h.eq_of_ts
  have a := h1 ξ' hp
  have b := h2 ξ hp.symm
  omega

/-- The initial content of the cell of a first access is the symbol it reads. -/
theorem init_content (i : Fin k) (ξB : Fin ℓ → Bool)
    (hfirst : ∀ ξC, (R ξC).pos i = (R ξB).pos i → ¬ (R ξC).ts < (R ξB).ts)
    (hok : RDOK (2 ^ ℓ) hk x i (R ξB)) :
    (M.init hk x h.ychoice).tape i ((R ξB).pos i) = (R ξB).rd i := by
  classical
  unfold RDOK InitAllowed at hok
  unfold TM.init
  by_cases hi : i = ⟨0, hk⟩
  · subst hi
    simp only [ite_true] at hok ⊢
    unfold TM.tape1
    set p := (R ξB).pos ⟨0, hk⟩ with hpdef
    by_cases h1 : p < n
    · simp only [h1, dite_true] at hok ⊢
      exact hok.symm
    · simp only [h1, dite_false] at hok ⊢
      by_cases h2 : p = n
      · simp only [h2, ite_true] at hok ⊢
        exact hok.symm
      · simp only [h2, ite_false] at hok ⊢
        by_cases h3 : p ≤ n + 2 ^ ℓ
        · simp only [h3, ite_true] at hok
          have h4 : p - n - 1 < 2 ^ ℓ := by omega
          simp only [h4, dite_true]
          have hj : p = n + 1 + (p - n - 1) := by omega
          -- `y_{p-n-1}` is read off the first access, which is `ξB`
          by_cases hy : h.ychoice ⟨p - n - 1, h4⟩ = true
          · have hy' := hy
            simp only [ychoice, decide_eq_true_eq] at hy'
            obtain ⟨ξ, hξp, hξfirst, hξrd⟩ := hy'
            have hξB : ξ = ξB := by
              apply h.first_unique (i := ⟨0, hk⟩) (ξ := ξB) (ξ' := ξ)
              · rw [hξp]; show n + 1 + (p - n - 1) = p; omega
              · exact hfirst
              · intro ξC hC; exact hξfirst ξC (by rw [hC, hξp])
            subst hξB
            simp only [hy, TM.bitSym, ite_true]
            exact hξrd.symm
          · have hfalse : h.ychoice ⟨p - n - 1, h4⟩ = false := by simpa using hy
            simp only [hfalse, TM.bitSym, Bool.false_eq_true, ite_false]
            rcases hok with hz | ho
            · exact hz.symm
            · exfalso
              apply hy
              simp only [ychoice, decide_eq_true_eq]
              refine ⟨ξB, by show p = n + 1 + (p - n - 1); omega, fun ξC hC => hfirst ξC ?_, ho⟩
              rw [hC]; show n + 1 + (p - n - 1) = p; omega
        · simp only [h3, ite_false] at hok
          have h4 : ¬ p - n - 1 < 2 ^ ℓ := by omega
          simp only [h4, dite_false]
          exact hok.symm
  · simp only [hi, ite_false] at hok ⊢
    exact hok.symm

/-- The record with timestamp `t`, indexed by a natural number. -/
noncomputable def recN (t : ℕ) : Record M :=
  if ht : t < 2 ^ ℓ then h.rec ⟨t, ht⟩ else R (fun _ => false)

theorem recN_eq {t : ℕ} (ht : t < 2 ^ ℓ) : h.recN t = h.rec ⟨t, ht⟩ := by
  unfold recN; rw [dite_eq_left ht]

theorem ts_symm (t : Fin (2 ^ ℓ)) : (R (h.tsEquiv.symm t)).ts = t := h.rec_ts t

/-- The run on `(x, y)` agrees with the records: state, positions and symbols read. -/
theorem run_matches (t : ℕ) (ht : t < 2 ^ ℓ) :
    (M.run (M.init hk x h.ychoice) t).q = (h.recN t).q ∧
      (M.run (M.init hk x h.ychoice) t).pos = (h.recN t).pos ∧
      M.scan (M.run (M.init hk x h.ychoice) t) = (h.recN t).rd := by
  classical
  set c := M.init hk x h.ychoice with hc
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    -- the derived fields of the actual record at an earlier time
    have hrec : ∀ s (hs : s < t), (M.record c s).pos = (h.recN s).pos ∧
        (M.record c s).wr = (h.recN s).wr ∧ (M.record c s).mv = (h.recN s).mv ∧
        (M.record c s).q' = (h.recN s).q' := by
      intro s hs
      obtain ⟨hq, hp, hrd⟩ := ih s hs (by omega)
      have hwf := h.rec_WF ⟨s, by omega⟩
      rw [← h.recN_eq (by omega)] at hwf
      have hδ : M.δ (M.run c s).q (M.scan (M.run c s)) = ((h.recN s).q', (h.recN s).wr, (h.recN s).mv) := by
        rw [hq, hrd]; exact hwf.2.2
      refine ⟨hp, ?_, ?_, ?_⟩
      · show (M.δ (M.run c s).q (M.scan (M.run c s))).2.1 = _
        rw [hδ]
      · show (M.δ (M.run c s).q (M.scan (M.run c s))).2.2 = _
        rw [hδ]
      · show (M.δ (M.run c s).q (M.scan (M.run c s))).1 = _
        rw [hδ]
    -- state and positions
    have hqp : (M.run c t).q = (h.recN t).q ∧ (M.run c t).pos = (h.recN t).pos := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        have hinit := h.rec_INIT
        rw [← h.recN_eq] at hinit
        exact ⟨hinit.1.symm, funext fun i => (hinit.2 i).symm⟩
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        obtain ⟨hp, -, hmv, hq'⟩ := hrec s (by omega)
        have hstep := h.rec_STEP ⟨s, by omega⟩ ht
        rw [← h.recN_eq (by omega), ← h.recN_eq ht] at hstep
        refine ⟨?_, funext fun i => ?_⟩
        · rw [TM.run_succ]
          show (M.record c s).q' = _
          rw [hq', hstep.1]
        · rw [TM.run_succ]
          show ((M.record c s).mv i).apply ((M.record c s).pos i) = _
          rw [hmv, hp, hstep.2 i]
    refine ⟨hqp.1, hqp.2, funext fun i => ?_⟩
    -- the symbol read on tape `i`
    set ξB := h.tsEquiv.symm ⟨t, ht⟩ with hξB
    have hB : h.recN t = R ξB := h.recN_eq ht
    have htsB : (R ξB).ts = t := h.rec_ts ⟨t, ht⟩
    have hposB : (M.run c t).pos i = (R ξB).pos i := by rw [hqp.2, hB]
    show (M.run c t).tape i ((M.run c t).pos i) = (h.recN t).rd i
    rw [hposB, hB]
    rcases M.tape_run c i ((R ξB).pos i) t with ⟨s, hs, hsp, hlast, hval⟩ | ⟨hnone, hval⟩
    · rw [hval]
      obtain ⟨hps, hws, -, -⟩ := hrec s hs
      rcases h.mem_struct i ξB with ⟨ξA, hAp, hAt, hAlast, hrd⟩ | ⟨hfirst, -⟩
      · -- the last access is the same in the run and in the records
        set a := (R ξA).ts with ha
        have hAa : h.recN a = R ξA := by
          rw [h.recN_eq (by have := h.ts_lt ξA; omega)]
          exact congrArg R (h.symm_eq_of_ts ξA _ rfl)
        have hsa : s = a := by
          rcases lt_trichotomy s a with h1 | h1 | h1
          · exfalso
            apply hlast a h1 (by omega)
            obtain ⟨hpa, -, -, -⟩ := hrec a (by omega)
            rw [congrFun hpa i, hAa, hAp]
          · exact h1
          · exfalso
            have hsT : s < 2 ^ ℓ := by omega
            have hrs : (R (h.tsEquiv.symm ⟨s, hsT⟩)).pos i = (R ξB).pos i := by
              have : (h.recN s).pos i = (R ξB).pos i := by rw [← congrFun hps i]; exact hsp
              rwa [h.recN_eq hsT] at this
            have := hAlast _ hrs (by rw [h.ts_symm, htsB]; exact hs)
            rw [h.ts_symm] at this
            simp only at this
            omega
        subst hsa
        rw [congrFun hws i, hAa, hrd]
      · exfalso
        have hsT : s < 2 ^ ℓ := by omega
        apply hfirst (h.tsEquiv.symm ⟨s, hsT⟩)
        · have : (h.recN s).pos i = (R ξB).pos i := by rw [← congrFun hps i]; exact hsp
          rwa [h.recN_eq hsT] at this
        · rw [h.ts_symm, htsB]; exact hs
    · rw [hval]
      rcases h.mem_struct i ξB with ⟨ξA, hAp, hAt, -, -⟩ | ⟨hfirst, hok⟩
      · exfalso
        set a := (R ξA).ts with ha
        have haT : a < 2 ^ ℓ := h.ts_lt ξA
        have hAa : h.recN a = R ξA := by
          rw [h.recN_eq haT]
          exact congrArg R (h.symm_eq_of_ts ξA _ rfl)
        apply hnone a (by omega)
        obtain ⟨hpa, -, -, -⟩ := hrec a (by omega)
        show (M.record c a).pos i = _
        rw [congrFun hpa i, hAa, hAp]
      · exact h.init_content i ξB hfirst hok

/-- **The run accepts.** -/
theorem accepts : M.Accepts hk x h.ychoice := by
  have hT : 2 ^ ℓ - 1 < 2 ^ ℓ := by have := Nat.two_pow_pos ℓ; omega
  obtain ⟨hq, -, hrd⟩ := h.run_matches (2 ^ ℓ - 1) hT
  have hwf := h.rec_WF ⟨2 ^ ℓ - 1, hT⟩
  have hacc := h.rec_last_acc
  rw [← h.recN_eq hT] at hwf hacc
  unfold TM.Accepts
  have hstep : M.run (M.init hk x h.ychoice) (2 ^ ℓ) =
      M.step (M.run (M.init hk x h.ychoice) (2 ^ ℓ - 1)) := by
    rw [← TM.run_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
  rw [hstep]
  show (M.δ (M.run (M.init hk x h.ychoice) (2 ^ ℓ - 1)).q
    (M.scan (M.run (M.init hk x h.ychoice) (2 ^ ℓ - 1)))).1 = M.qacc
  rw [hq, hrd, hwf.2.2]
  exact hacc

end TraceChecks

/-- **Lemma B.2 (trace lemma).** For `x ∈ {0,1}^n` and `T = 2^ℓ`: `M(x, y)` accepts for some
`y ∈ {0,1}^T` iff there are records `R(ξ)`, `ξ ∈ {0,1}^ℓ`, and permutations `σ₀, …, σ_k` of
`{0,1}^ℓ` with `TIME(R(ξ), R(σ₀ ξ))` and `MEM_i(R(ξ), R(σ_i ξ))` for all `ξ` and `i`. -/
theorem trace_lemma {k : ℕ} (M : TM k) {n ℓ : ℕ} (hk : 0 < k) (x : Fin n → Bool) :
    (∃ y : Fin (2 ^ ℓ) → Bool, M.Accepts hk x y) ↔
      ∃ (R : (Fin ℓ → Bool) → Record M) (σ : Fin (k + 1) → Equiv.Perm (Fin ℓ → Bool)),
        TraceChecks hk x R σ := by
  constructor
  · rintro ⟨y, hy⟩
    exact trace_fwd hk x y hy
  · rintro ⟨R, σ, h⟩
    exact ⟨h.ychoice, h.accepts⟩

end EpRigidity.BSV
