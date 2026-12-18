import EpRigidity.BSV.Machine
import EpRigidity.BSV.KeyOrder

/-!
# Paper I, Lemma B.2 (trace lemma), direction (i) ⇒ (ii)

From an accepting run of `M` on `(x, y)` with `T = 2^ℓ` steps: the records of the run, `σ₀` the
cyclic shift in time, and `σ_i` the cyclic successor in the order of `key_i = (pos_i, ts)` satisfy
`TIME` and `MEM_i`. The memory checks rest on `tape_run`: the content of cell `p` of tape `i` after
`t` steps is what the last earlier access wrote, or the initial content if there was none.
-/

namespace EpRigidity.BSV

open Function

variable {k : ℕ} (M : TM k)

namespace TM

theorem run_zero (c : Config M) : M.run c 0 = c := rfl

theorem run_succ (c : Config M) (t : ℕ) : M.run c (t + 1) = M.step (M.run c t) := by
  simp only [run, iterate_succ_apply']

/-- The record of step `t` of the run from `c`. -/
def record (c : Config M) (t : ℕ) : Record M where
  ts := t
  q := (M.run c t).q
  q' := (M.δ (M.run c t).q (M.scan (M.run c t))).1
  pos := (M.run c t).pos
  rd := M.scan (M.run c t)
  wr := (M.δ (M.run c t).q (M.scan (M.run c t))).2.1
  mv := (M.δ (M.run c t).q (M.scan (M.run c t))).2.2

theorem record_q' (c : Config M) (t : ℕ) : (M.record c t).q' = (M.run c (t + 1)).q := by
  rw [run_succ]; rfl

theorem record_pos_succ (c : Config M) (t : ℕ) (i : Fin k) :
    (M.record c (t + 1)).pos i = ((M.record c t).mv i).apply ((M.record c t).pos i) := by
  simp only [record, run_succ]; rfl

/-- Positions never exceed the number of steps. -/
theorem run_pos_le (c : Config M) (hc : ∀ i, c.pos i = 0) (t : ℕ) (i : Fin k) :
    (M.run c t).pos i ≤ t := by
  induction t with
  | zero => simp [run_zero, hc]
  | succ t ih =>
    rw [run_succ]
    simp only [step]
    rcases (M.δ (M.run c t).q (M.scan (M.run c t))).2.2 i with _ | _ | _ <;>
      simp only [Move.apply] <;> omega

/-- **The content of a cell.** After `t` steps, cell `p` of tape `i` holds either what the last
access before `t` wrote, or, if there was no access before `t`, its content in `c`. -/
theorem tape_run (c : Config M) (i : Fin k) (p : ℕ) (t : ℕ) :
    (∃ s < t, (M.record c s).pos i = p ∧ (∀ s', s < s' → s' < t → (M.record c s').pos i ≠ p) ∧
        (M.run c t).tape i p = (M.record c s).wr i) ∨
      ((∀ s < t, (M.record c s).pos i ≠ p) ∧ (M.run c t).tape i p = c.tape i p) := by
  induction t with
  | zero => right; exact ⟨fun s hs => absurd hs (Nat.not_lt_zero s), rfl⟩
  | succ t ih =>
    have htape : (M.run c (t + 1)).tape i p =
        update ((M.run c t).tape i) ((M.run c t).pos i) ((M.record c t).wr i) p := by
      rw [run_succ]; rfl
    by_cases hp : (M.record c t).pos i = p
    · left
      refine ⟨t, Nat.lt_succ_self t, hp, fun s' h1 h2 => absurd h2 (by omega), ?_⟩
      rw [htape]
      have : (M.run c t).pos i = p := hp
      rw [← this, update_self]
    · have hupd : (M.run c (t + 1)).tape i p = (M.run c t).tape i p := by
        rw [htape]
        exact update_of_ne (Ne.symm hp) _ _
      rcases ih with ⟨s, hs, hsp, hlast, hval⟩ | ⟨hnone, hval⟩
      · left
        refine ⟨s, by omega, hsp, fun s' h1 h2 => ?_, by rw [hupd, hval]⟩
        rcases Nat.lt_or_ge s' t with h | h
        · exact hlast s' h1 h
        · have : s' = t := by omega
          subst this; exact hp
      · right
        refine ⟨fun s hs => ?_, by rw [hupd, hval]⟩
        rcases Nat.lt_or_ge s t with h | h
        · exact hnone s h
        · have : s = t := by omega
          subst this; exact hp

/-- The initial cell contents are allowed by `InitAllowed`. -/
theorem init_allowed {n T : ℕ} (hk : 0 < k) (x : Fin n → Bool) (y : Fin T → Bool) (i : Fin k)
    (p : ℕ) : Record.InitAllowed T hk x i p ((M.init hk x y).tape i p) := by
  unfold Record.InitAllowed init
  by_cases hi : i = ⟨0, hk⟩
  · simp only [hi, ite_true, tape1]
    by_cases h1 : p < n
    · simp [h1]
    · by_cases h2 : p = n
      · simp [h1, h2]
      · by_cases h3 : p ≤ n + T
        · have h4 : p - n - 1 < T := by omega
          simp only [h1, h2, h3, h4, dite_false, ite_false, dite_true, ite_true, bitSym]
          cases y ⟨p - n - 1, h4⟩ <;> simp
        · have h4 : ¬ p - n - 1 < T := by omega
          simp [h1, h2, h3, h4]
  · simp [hi]

end TM

/-! ### The records of an accepting run pass the checks -/

section Forward

variable {M}

open Record

theorem record_WF {n T : ℕ} (hk : 0 < k) (x : Fin n → Bool) (y : Fin T → Bool) (t : ℕ)
    (ht : t < T) : WF T (M.record (M.init hk x y) t) := by
  refine ⟨ht, fun i => lt_of_le_of_lt (M.run_pos_le _ (fun _ => rfl) t i) ht, ?_⟩
  rfl

theorem record_TIME {n T : ℕ} (hk : 0 < k) (x : Fin n → Bool) (y : Fin T → Bool)
    (hacc : M.Accepts hk x y) (t : Fin T) :
    TIME T (M.record (M.init hk x y) t) (M.record (M.init hk x y) (finRotate T t)) := by
  have hT : 0 < T := Fin.pos t
  refine ⟨record_WF hk x y t t.isLt, record_WF hk x y _ (finRotate T t).isLt, ?_⟩
  rw [show ((finRotate T t : Fin T) : ℕ) = if (t : ℕ) + 1 = T then 0 else (t : ℕ) + 1 from
    coe_finRotate_eq T t]
  by_cases hlast : (t : ℕ) + 1 = T
  · right
    simp only [hlast, ite_true]
    refine ⟨by simp [TM.record]; omega, rfl, ⟨rfl, fun _ => rfl⟩, ?_⟩
    rw [TM.record_q', hlast]
    exact hacc
  · left
    simp only [hlast, ite_false]
    refine ⟨by simp [TM.record]; omega, rfl, ?_, fun i => TM.record_pos_succ M _ t i⟩
    exact (TM.record_q' M _ t).symm

end Forward


/-! ### The memory checks: `σ_i` is the successor in the order of `key_i` -/

section ForwardMem

variable {M}

open Record

/-- The key `(pos_i, ts)` of step `t`, in the lexicographic order. -/
def runKey {n T : ℕ} (hk : 0 < k) (x : Fin n → Bool) (y : Fin T → Bool) (i : Fin k)
    (t : Fin T) : ℕ ×ₗ ℕ :=
  toLex ((M.record (M.init hk x y) t).pos i, (t : ℕ))

theorem runKey_injective {n T : ℕ} (hk : 0 < k) (x : Fin n → Bool) (y : Fin T → Bool)
    (i : Fin k) : Injective (runKey (M := M) hk x y i) := by
  intro t u h
  have h2 := congrArg (fun z => (ofLex z).2) h
  simp only [runKey, ofLex_toLex] at h2
  exact Fin.ext h2

theorem record_MEM {n T : ℕ} (hk : 0 < k) (x : Fin n → Bool) (y : Fin T → Bool) (i : Fin k)
    (t : Fin T) :
    MEM T hk x i (M.record (M.init hk x y) t)
      (M.record (M.init hk x y) (succPerm (runKey_injective (M := M) hk x y i) t)) := by
  classical
  have hT : 0 < T := Fin.pos t
  set c := M.init hk x y with hc
  set κ := runKey (M := M) hk x y i with hκdef
  have hκ : Injective κ := runKey_injective (M := M) hk x y i
  set u := succPerm hκ t with hu
  have hκ0 : κ ⟨0, hT⟩ = toLex (0, 0) := rfl
  have hκv : ∀ v : Fin T, κ v = toLex ((M.record c v).pos i, (v : ℕ)) := fun v => rfl
  by_cases hmax : rank κ t + 1 = Fintype.card (Fin T)
  · -- `u` has rank `0`, so `u` is time `0`
    left
    have hr : rank κ u = 0 := by rw [hu, succPerm_rank, ite_eq_left hmax]
    have h0rank : rank κ (⟨0, hT⟩ : Fin T) = 0 := by
      unfold rank
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hlt
      rw [hκ0, hκv, Prod.Lex.toLex_lt_toLex] at hlt
      simp at hlt
    have hu0 : u = ⟨0, hT⟩ := rank_injective hκ (hr.trans h0rank.symm)
    rw [hu0]
    exact ⟨rfl, M.init_allowed hk x y i 0⟩
  · right
    obtain ⟨hlt, himm⟩ := succPerm_immediate hκ hmax
    rw [← hu] at hlt himm
    have hlt' := hlt
    rw [hκv, hκv, Prod.Lex.toLex_lt_toLex] at hlt'
    simp only at hlt'
    -- `u` is not time `0`
    have hu0 : (u : ℕ) ≠ 0 := by
      intro h0
      have : u = ⟨0, hT⟩ := Fin.ext h0
      rw [this, hκ0] at hlt
      rw [hκv, Prod.Lex.toLex_lt_toLex] at hlt
      simp at hlt
    refine ⟨hu0, hlt', ?_⟩
    by_cases hp : (M.record c u).pos i = (M.record c t).pos i
    · rw [if_pos hp]
      have htu : (t : ℕ) < u := by
        rcases hlt' with h | ⟨_, h⟩
        · exact absurd hp (ne_of_gt h)
        · exact h
      rcases M.tape_run c i ((M.record c t).pos i) u with ⟨s, hs, hsp, hlast, hval⟩ | ⟨hnone, _⟩
      · -- the last access before `u` to this cell is `t`
        have hst : s = t := by
          rcases lt_trichotomy s t with h | h | h
          · exact absurd rfl (hlast t h htu)
          · exact h
          · exfalso
            let s' : Fin T := ⟨s, lt_trans hs u.isLt⟩
            have h1 : κ t < κ s' := by
              rw [hκv, hκv, Prod.Lex.toLex_lt_toLex]
              exact Or.inr ⟨hsp.symm, h⟩
            have h2 := himm s' h1
            rw [hκv, hκv, Prod.Lex.toLex_le_toLex] at h2
            simp only at h2
            rcases h2 with h3 | ⟨_, h3⟩
            · rw [hp] at h3; exact absurd h3 (by rw [← hsp]; exact lt_irrefl _)
            · exact absurd h3 (not_le.mpr hs)
        subst hst
        show (M.run c u).tape i ((M.run c u).pos i) = _
        have : (M.run c u).pos i = (M.record c t).pos i := hp
        rw [this, hval]
      · exact absurd rfl (hnone t htu)
    · rw [if_neg hp]
      have hpt : (M.record c t).pos i < (M.record c u).pos i := by
        rcases hlt' with h | ⟨h, _⟩
        · exact h
        · exact absurd h.symm hp
      rcases M.tape_run c i ((M.record c u).pos i) u with ⟨s, hs, hsp, _, _⟩ | ⟨_, hval⟩
      · -- an earlier access to the cell of `u` would have a key between those of `t` and `u`
        exfalso
        let s' : Fin T := ⟨s, lt_trans hs u.isLt⟩
        have h1 : κ t < κ s' := by
          rw [hκv, hκv, Prod.Lex.toLex_lt_toLex]
          left
          show (M.record c t).pos i < (M.record c s).pos i
          rw [hsp]; exact hpt
        have h2 := himm s' h1
        rw [hκv, hκv, Prod.Lex.toLex_le_toLex] at h2
        simp only at h2
        rcases h2 with h3 | ⟨_, h3⟩
        · have : (M.record c s).pos i = (M.record c u).pos i := hsp
          rw [this] at h3
          exact lt_irrefl _ h3
        · exact absurd h3 (not_le.mpr hs)
      · show InitAllowed T hk x i ((M.record c u).pos i) ((M.run c u).tape i ((M.run c u).pos i))
        have : (M.run c u).pos i = (M.record c u).pos i := rfl
        rw [this, hval]
        exact M.init_allowed hk x y i _

/-- **Lemma B.2, (i) ⇒ (ii).** -/
theorem trace_fwd {n ℓ : ℕ} (hk : 0 < k) (x : Fin n → Bool) (y : Fin (2 ^ ℓ) → Bool)
    (hacc : M.Accepts hk x y) :
    ∃ (R : (Fin ℓ → Bool) → Record M) (σ : Fin (k + 1) → Equiv.Perm (Fin ℓ → Bool)),
      TraceChecks hk x R σ := by
  classical
  have hcard : Fintype.card (Fin ℓ → Bool) = 2 ^ ℓ := by simp
  let e : (Fin ℓ → Bool) ≃ Fin (2 ^ ℓ) := Fintype.equivFinOfCardEq hcard
  let R : (Fin ℓ → Bool) → Record M := fun ξ => M.record (M.init hk x y) (e ξ)
  let σ : Fin (k + 1) → Equiv.Perm (Fin ℓ → Bool) :=
    Fin.cons (e.trans ((finRotate _).trans e.symm))
      (fun i => e.trans ((succPerm (runKey_injective (M := M) hk x y i)).trans e.symm))
  refine ⟨R, σ, fun ξ => ⟨?_, fun i => ?_⟩⟩
  · simp only [R, σ, Fin.cons_zero, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact record_TIME hk x y hacc (e ξ)
  · simp only [R, σ, Fin.cons_succ, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact record_MEM hk x y i (e ξ)

end ForwardMem

end EpRigidity.BSV
