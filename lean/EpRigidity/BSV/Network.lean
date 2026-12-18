import EpRigidity.BSV.Benes
import EpRigidity.BSV.TraceRun
import EpRigidity.BSV.Encode
import EpRigidity.BSV.Circuit

/-!
# Paper I, Appendix B: the column constraints of the 3CNF and the trace checks

Every column `ξ ∈ {0,1}^ℓ` carries the same gates (`GIdx`): the free record bits `R_p`; for each
network `m ∈ {0, …, k}` and layer `j < Λ = 2ℓ − 1` a free switch bit `W_{m,j}` and multiplexers
`U_{m,j+1,p}` (with `U_{m,0,p} = R_p`); and the gates of the circuits `C_m` computing
`TIME(R(ξ), U_{0,Λ}(ξ))` and `MEM_i(R(ξ), U_{i,Λ}(ξ))`. `ColumnOK a` says that an assignment `a` of
all gates of all columns satisfies the multiplexer equations, the switch consistency
`W_{m,j}(ξ) = W_{m,j}(ξ ⊕ e_{d_j})`, the gate equations of the circuits, and that the outputs are
`1` (the clauses of the 3CNF express exactly these conditions).

`network_fwd`: if `ColumnOK a` and the circuits compute `TIME`, `MEM_i` on bit strings, then records
and permutations passing the checks of the trace lemma exist.
-/

namespace EpRigidity.BSV

open Function

variable {k : ℕ} {M : TM k} {n ℓ : ℕ}

/-- The dimension `d_j` of layer `j` of the Beneš network on `{0,1}^ℓ`. -/
def dimB (hℓ : 1 ≤ ℓ) (j : ℕ) : Fin ℓ :=
  ⟨if j ≤ ℓ - 1 then j else 2 * ℓ - 2 - j, by split_ifs <;> omega⟩

/-- The gates of a column. -/
abbrev GIdx (M : TM k) (ℓ : ℕ) (C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)) : Type :=
  RecIdx M ℓ ⊕ ((Fin (k + 1) × Fin (2 * ℓ - 1)) ⊕
    ((Fin (k + 1) × Fin (2 * ℓ - 1) × RecIdx M ℓ) ⊕ (Σ m : Fin (k + 1), Fin (C m).size)))

variable {C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)}

/-- The record bit `R_p`. -/
def gRec (p : RecIdx M ℓ) : GIdx M ℓ C := Sum.inl p

/-- The switch `W_{m,j}`. -/
def gSw (m : Fin (k + 1)) (j : Fin (2 * ℓ - 1)) : GIdx M ℓ C := Sum.inr (Sum.inl (m, j))

/-- The multiplexer `U_{m,j+1,p}`. -/
def gMux (m : Fin (k + 1)) (j : Fin (2 * ℓ - 1)) (p : RecIdx M ℓ) : GIdx M ℓ C :=
  Sum.inr (Sum.inr (Sum.inl (m, j, p)))

/-- Gate `g` of the circuit `C_m`. -/
def gCirc (m : Fin (k + 1)) (g : Fin (C m).size) : GIdx M ℓ C :=
  Sum.inr (Sum.inr (Sum.inr ⟨m, g⟩))

/-- The gate `U_{m,j,p}`: `R_p` for `j = 0`, the multiplexer `U_{m,j,p}` otherwise. -/
def gU (m : Fin (k + 1)) (j : ℕ) (p : RecIdx M ℓ) : GIdx M ℓ C :=
  if h : j = 0 then gRec p
  else if h' : j - 1 < 2 * ℓ - 1 then gMux m ⟨j - 1, h'⟩ p else gRec p

/-- The inputs of `C_m` in column `ξ`: the record bits and the bits `U_{m,Λ}`. -/
def circIn (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool) (m : Fin (k + 1)) (ξ : Fin ℓ → Bool) :
    RecIdx M ℓ ⊕ RecIdx M ℓ → Bool :=
  Sum.elim (fun p => a ξ (gRec p)) (fun p => a ξ (gU m (2 * ℓ - 1) p))

/-- The gate values of `C_m` in column `ξ`. -/
def circVal (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool) (m : Fin (k + 1)) (ξ : Fin ℓ → Bool) :
    ℕ → Bool :=
  fun j => if h : j < (C m).size then a ξ (gCirc m ⟨j, h⟩) else false

/-- The column conditions: multiplexers, switch consistency, gate equations, outputs. -/
def ColumnOK (hℓ : 1 ≤ ℓ) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool) : Prop :=
  (∀ ξ m (j : Fin (2 * ℓ - 1)) p, a ξ (gMux m j p) =
      if a ξ (gSw m j) then a (flip (dimB hℓ j) ξ) (gU m j p) else a ξ (gU m j p)) ∧
    (∀ ξ m (j : Fin (2 * ℓ - 1)), a ξ (gSw m j) = a (flip (dimB hℓ j) ξ) (gSw m j)) ∧
    (∀ ξ m g, (C m).GateEq (circIn a m ξ) (circVal a m ξ) g) ∧
    (∀ ξ m, a ξ (gCirc m (C m).out) = true)

/-! ### The layers defined by the switches -/

/-- Layer `j` of network `m`. -/
def swLayer (hℓ : 1 ≤ ℓ) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool) (m : Fin (k + 1))
    (j : Fin (2 * ℓ - 1)) : (Fin ℓ → Bool) → (Fin ℓ → Bool) :=
  layer (dimB hℓ j) (fun ξ => a ξ (gSw m j))

/-- `τ_{m,0} ∘ ⋯ ∘ τ_{m,j−1}`. -/
def prefixComp (hℓ : 1 ≤ ℓ) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool) (m : Fin (k + 1)) :
    ℕ → (Fin ℓ → Bool) → (Fin ℓ → Bool)
  | 0 => id
  | j + 1 => fun ξ =>
      if h : j < 2 * ℓ - 1 then prefixComp hℓ a m j (swLayer hℓ a m ⟨j, h⟩ ξ)
      else prefixComp hℓ a m j ξ

theorem swLayer_involutive (hℓ : 1 ≤ ℓ) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool)
    (hsw : ∀ ξ m (j : Fin (2 * ℓ - 1)), a ξ (gSw m j) = a (flip (dimB hℓ j) ξ) (gSw m j))
    (m : Fin (k + 1)) (j : Fin (2 * ℓ - 1)) : Involutive (swLayer hℓ a m j) :=
  fun ξ => layer_layer (fun ζ => (hsw ζ m j).symm) ξ

/-- The prefix compositions are bijections when the switches are consistent. -/
theorem prefixComp_bijective (hℓ : 1 ≤ ℓ) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool)
    (hsw : ∀ ξ m (j : Fin (2 * ℓ - 1)), a ξ (gSw m j) = a (flip (dimB hℓ j) ξ) (gSw m j))
    (m : Fin (k + 1)) : ∀ j, Bijective (prefixComp hℓ a m j)
  | 0 => bijective_id
  | j + 1 => by
    by_cases h : j < 2 * ℓ - 1
    · have e : prefixComp hℓ a m (j + 1) = prefixComp hℓ a m j ∘ swLayer hℓ a m ⟨j, h⟩ := by
        funext ξ; simp only [prefixComp, dite_eq_left h, comp_apply]
      rw [e]
      exact (prefixComp_bijective hℓ a hsw m j).comp (swLayer_involutive hℓ a hsw m ⟨j, h⟩).bijective
    · have e : prefixComp hℓ a m (j + 1) = prefixComp hℓ a m j := by
        funext ξ; simp only [prefixComp, dite_eq_right h]
      rw [e]
      exact prefixComp_bijective hℓ a hsw m j

/-- The permutation `σ_m = τ_{m,0} ∘ ⋯ ∘ τ_{m,Λ−1}` routed by network `m`. -/
noncomputable def netPerm (hℓ : 1 ≤ ℓ) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool)
    (hsw : ∀ ξ m (j : Fin (2 * ℓ - 1)), a ξ (gSw m j) = a (flip (dimB hℓ j) ξ) (gSw m j))
    (m : Fin (k + 1)) : Equiv.Perm (Fin ℓ → Bool) :=
  Equiv.ofBijective (prefixComp hℓ a m (2 * ℓ - 1)) (prefixComp_bijective hℓ a hsw m _)

theorem netPerm_apply (hℓ : 1 ≤ ℓ) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool)
    (hsw : ∀ ξ m (j : Fin (2 * ℓ - 1)), a ξ (gSw m j) = a (flip (dimB hℓ j) ξ) (gSw m j))
    (m : Fin (k + 1)) (ξ : Fin ℓ → Bool) :
    netPerm hℓ a hsw m ξ = prefixComp hℓ a m (2 * ℓ - 1) ξ := rfl

/-- The multiplexers carry the record bits along the layers:
`U_{m,j}(ξ) = R(τ_{m,0} ∘ ⋯ ∘ τ_{m,j−1}(ξ))`. -/
theorem gU_eq (hℓ : 1 ≤ ℓ) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool)
    (hmux : ∀ ξ m (j : Fin (2 * ℓ - 1)) p, a ξ (gMux m j p) =
      if a ξ (gSw m j) then a (flip (dimB hℓ j) ξ) (gU m j p) else a ξ (gU m j p))
    (m : Fin (k + 1)) (j : ℕ) (hj : j ≤ 2 * ℓ - 1) (ξ : Fin ℓ → Bool) (p : RecIdx M ℓ) :
    a ξ (gU m j p) = a (prefixComp hℓ a m j ξ) (gRec p) := by
  induction j generalizing ξ with
  | zero => rfl
  | succ j ih =>
    have hjl : j < 2 * ℓ - 1 := by omega
    have hU : (gU m (j + 1) p : GIdx M ℓ C) = gMux m ⟨j, hjl⟩ p := by
      simp only [gU, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel, dite_eq_left hjl]
    rw [hU, hmux, show prefixComp hℓ a m (j + 1) ξ = prefixComp hℓ a m j (swLayer hℓ a m ⟨j, hjl⟩ ξ)
      by simp only [prefixComp, dite_eq_left hjl]]
    rw [← ih (by omega)]
    simp only [swLayer, layer]
    split_ifs <;> rfl


/-! ### From the column conditions to the trace checks -/

/-- **The circuit premise**: `C₀` computes `TIME` and `C_{i+1}` computes `MEM_i` on the bit strings
of two records (the first `r` inputs are the bits of the first record). -/
def CircuitsCompute (hk : 0 < k) (x : Fin n → Bool)
    (C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)) : Prop :=
  (C 0).Computes (fun w => TIMEb ℓ (fun p => w (Sum.inl p)) (fun p => w (Sum.inr p))) ∧
    ∀ i : Fin k, (C i.succ).Computes
      (fun w => MEMb ℓ hk x i (fun p => w (Sum.inl p)) (fun p => w (Sum.inr p)))

theorem network_fwd (hk : 0 < k) (x : Fin n → Bool) (hℓ : 1 ≤ ℓ)
    (hC : CircuitsCompute hk x C) (a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool)
    (hok : ColumnOK hℓ a) :
    ∃ (R : (Fin ℓ → Bool) → Record M) (σ : Fin (k + 1) → Equiv.Perm (Fin ℓ → Bool)),
      TraceChecks hk x R σ := by
  classical
  obtain ⟨hmux, hsw, hgate, hout⟩ := hok
  let Rb : (Fin ℓ → Bool) → RecIdx M ℓ → Bool := fun ξ p => a ξ (gRec p)
  let σ' : Fin (k + 1) → Equiv.Perm (Fin ℓ → Bool) := netPerm hℓ a hsw
  have hU : ∀ m ξ p, a ξ (gU m (2 * ℓ - 1) p) = Rb (σ' m ξ) p :=
    fun m ξ p => gU_eq hℓ a hmux m _ le_rfl ξ p
  have hin : ∀ m ξ, circIn a m ξ = Sum.elim (Rb ξ) (Rb (σ' m ξ)) := by
    intro m ξ; funext w
    cases w with
    | inl p => rfl
    | inr p => exact hU m ξ p
  have hpred : ∀ m ξ, (C m).val (circIn a m ξ) (C m).out = true := by
    intro m ξ
    have hv := ((C m).gateEq_iff_val (circIn a m ξ) (circVal a m ξ)).mp (hgate ξ m)
    have h1 := hv (C m).out
    have h2 : circVal a m ξ (C m).out = a ξ (gCirc m (C m).out) := by
      simp only [circVal, dite_eq_left (C m).out.isLt]
    rw [← h1, h2]
    exact hout ξ m
  have hTb : ∀ ξ, TIMEb ℓ (Rb ξ) (Rb (σ' 0 ξ)) := by
    intro ξ
    have h1 := (hC.1 (circIn a 0 ξ)).mp (hpred 0 ξ)
    rw [hin] at h1
    exact h1
  have hMb : ∀ (i : Fin k) ξ, MEMb ℓ hk x i (Rb ξ) (Rb (σ' i.succ ξ)) := by
    intro i ξ
    have h1 := (hC.2 i (circIn a i.succ ξ)).mp (hpred i.succ ξ)
    rw [hin] at h1
    exact h1
  have hdec : ∀ ξ, ∃ A : Record M, Rb ξ = enc ℓ A ∧ InRange ℓ A := by
    intro ξ
    obtain ⟨A, _, hA, _, hAr, _, _⟩ := hTb ξ
    exact ⟨A, hA, hAr⟩
  choose R' hR'enc hR'r using hdec
  refine ⟨R', σ', fun ξ => ⟨?_, fun i => ?_⟩⟩
  · obtain ⟨A, B, hA, hB, hAr, hBr, hT⟩ := hTb ξ
    have h1 : A = R' ξ := enc_injective hAr (hR'r ξ) (hA.symm.trans (hR'enc ξ))
    have h2 : B = R' (σ' 0 ξ) := enc_injective hBr (hR'r _) (hB.symm.trans (hR'enc _))
    rw [← h1, ← h2]
    exact hT
  · obtain ⟨A, B, hA, hB, hAr, hBr, hM⟩ := hMb i ξ
    have h1 : A = R' ξ := enc_injective hAr (hR'r ξ) (hA.symm.trans (hR'enc ξ))
    have h2 : B = R' (σ' i.succ ξ) := enc_injective hBr (hR'r _) (hB.symm.trans (hR'enc _))
    rw [← h1, ← h2]
    exact hM


/-! ### From the trace checks to the column conditions -/

theorem prefixComp_congr (hℓ : 1 ≤ ℓ) {a a' : (Fin ℓ → Bool) → GIdx M ℓ C → Bool}
    (h : ∀ ξ m (j : Fin (2 * ℓ - 1)), a ξ (gSw m j) = a' ξ (gSw m j)) (m : Fin (k + 1)) :
    ∀ j, prefixComp hℓ a m j = prefixComp hℓ a' m j
  | 0 => rfl
  | j + 1 => by
    funext ξ
    simp only [prefixComp]
    split_ifs with hj
    · rw [prefixComp_congr hℓ h m j]
      congr 1
      simp only [swLayer, layer, h]
    · rw [prefixComp_congr hℓ h m j]

theorem network_bwd (hk : 0 < k) (x : Fin n → Bool) (hℓ : 1 ≤ ℓ)
    (hC : CircuitsCompute hk x C) (R : (Fin ℓ → Bool) → Record M)
    (σ : Fin (k + 1) → Equiv.Perm (Fin ℓ → Bool)) (h : TraceChecks hk x R σ) :
    ∃ a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool, ColumnOK hℓ a := by
  classical
  choose L hlen hdim hcons hcomp using fun m => benes_routing hℓ (σ m)
  have hjL : ∀ m (j : Fin (2 * ℓ - 1)), (j : ℕ) < (L m).length := fun m j => by
    rw [hlen m]; exact j.isLt
  let sw : Fin (k + 1) → Fin (2 * ℓ - 1) → (Fin ℓ → Bool) → Bool :=
    fun m j => ((L m)[(j : ℕ)]'(hjL m j)).2
  have hdimj : ∀ m (j : Fin (2 * ℓ - 1)), ((L m)[(j : ℕ)]'(hjL m j)).1 = dimB hℓ j := by
    intro m j; apply Fin.ext; rw [hdim m j (hjL m j)]; rfl
  -- the switches alone, and their prefix compositions
  let a₀ : (Fin ℓ → Bool) → GIdx M ℓ C → Bool := fun ξ g =>
    match g with
    | Sum.inr (Sum.inl (m, j)) => sw m j ξ
    | _ => false
  let P := prefixComp hℓ a₀
  let a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool := fun ξ g =>
    match g with
    | Sum.inl p => enc ℓ (R ξ) p
    | Sum.inr (Sum.inl (m, j)) => sw m j ξ
    | Sum.inr (Sum.inr (Sum.inl (m, j, p))) => enc ℓ (R (P m (j + 1) ξ)) p
    | Sum.inr (Sum.inr (Sum.inr ⟨m, g⟩)) =>
        (C m).val (Sum.elim (enc ℓ (R ξ)) (enc ℓ (R (P m (2 * ℓ - 1) ξ)))) g
  -- `P m Λ = σ m`
  have hPL : ∀ m (j : ℕ), j ≤ 2 * ℓ - 1 → P m j = composeLayers ((L m).take j) := by
    intro m j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < 2 * ℓ - 1 := by omega
      funext ξ
      have hstep : P m (j + 1) ξ = P m j (swLayer hℓ a₀ m ⟨j, hj'⟩ ξ) := by
        show prefixComp hℓ a₀ m (j + 1) ξ = prefixComp hℓ a₀ m j _
        simp only [prefixComp, dite_eq_left hj']
      rw [hstep, ih (by omega), List.take_succ,
        List.getElem?_eq_getElem (by rw [hlen m]; exact hj'), Option.toList_some,
        composeLayers_append]
      simp only [composeLayers, comp_apply, id]
      congr 1
      have hd := hdimj m ⟨j, hj'⟩
      simp only at hd
      simp only [swLayer, layer, a₀, gSw, sw, hd]
      try rfl
  have hPσ : ∀ m ξ, P m (2 * ℓ - 1) ξ = σ m ξ := by
    intro m ξ
    rw [hPL m _ le_rfl, ← hlen m, List.take_length, hcomp m ξ]
  -- `U_{m,j}` in column `ξ` is the record of `P m j ξ`
  have hU : ∀ m (j : ℕ), j ≤ 2 * ℓ - 1 → ∀ ξ p, a ξ (gU m j p) = enc ℓ (R (P m j ξ)) p := by
    intro m j hj ξ p
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; rfl
    · have hj1 : j - 1 < 2 * ℓ - 1 := by omega
      have hgU : (gU m j p : GIdx M ℓ C) = gMux m ⟨j - 1, hj1⟩ p := by
        simp only [gU, Nat.pos_iff_ne_zero.mp hpos, dite_false, dite_eq_left hj1]
      rw [hgU]
      show enc ℓ (R (P m (j - 1 + 1) ξ)) p = _
      rw [Nat.sub_add_cancel hpos]
  have hin : ∀ m ξ, circIn a m ξ = Sum.elim (enc ℓ (R ξ)) (enc ℓ (R (P m (2 * ℓ - 1) ξ))) := by
    intro m ξ; funext w
    cases w with
    | inl p => rfl
    | inr p => exact hU m _ le_rfl ξ p
  -- the records are in range
  have hrange : ∀ ξ, InRange ℓ (R ξ) := fun ξ => InRange.of_WF (h ξ).1.1
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · -- multiplexers
    intro ξ m j p
    show enc ℓ (R (P m (j + 1) ξ)) p =
      if sw m j ξ then a (flip (dimB hℓ j) ξ) (gU m j p) else a ξ (gU m j p)
    rw [hU m j (by omega) ξ p, hU m j (by omega) _ p]
    have hstep : P m (j + 1) ξ = P m j (swLayer hℓ a₀ m j ξ) := by
      show prefixComp hℓ a₀ m (j + 1) ξ = prefixComp hℓ a₀ m j _
      simp only [prefixComp, dite_eq_left j.isLt]
    rw [hstep]
    simp only [swLayer, layer, a₀, gSw]
    by_cases hs : sw m j ξ = true
    · simp only [hs, ite_true]
    · simp only [hs, ite_false, Bool.false_eq_true]
  · -- switch consistency
    intro ξ m j
    show sw m j ξ = sw m j (flip (dimB hℓ j) ξ)
    have hc := hcons m _ (List.getElem_mem (hjL m j))
    rw [hdimj m j] at hc
    exact (hc ξ).symm
  · -- gate equations
    intro ξ m g
    have hval : ∀ g' : Fin (C m).size, circVal a m ξ g' = (C m).val (circIn a m ξ) g' := by
      intro g'
      simp only [circVal, dite_eq_left g'.isLt, hin]
      rfl
    exact ((C m).gateEq_iff_val (circIn a m ξ) (circVal a m ξ)).mpr hval g
  · -- outputs
    intro ξ m
    show (C m).val (Sum.elim (enc ℓ (R ξ)) (enc ℓ (R (P m (2 * ℓ - 1) ξ)))) (C m).out = true
    rw [hPσ m ξ]
    refine Fin.cases ?_ (fun i => ?_) m
    · refine (hC.1 _).mpr ?_
      exact ⟨R ξ, R (σ 0 ξ), rfl, rfl, hrange ξ, hrange _, (h ξ).1⟩
    · refine (hC.2 i _).mpr ?_
      exact ⟨R ξ, R (σ i.succ ξ), rfl, rfl, hrange ξ, hrange _, (h ξ).2 i⟩


/-- **The column conditions and acceptance.** If the circuits compute `TIME` and `MEM_i` on bit
strings, then an assignment of the gates of all columns satisfying the column conditions exists iff
`M(x, y)` accepts for some `y ∈ {0,1}^T`, `T = 2^ℓ`. -/
theorem column_iff_accepts (hk : 0 < k) (x : Fin n → Bool) (hℓ : 1 ≤ ℓ)
    (hC : CircuitsCompute hk x C) :
    (∃ a : (Fin ℓ → Bool) → GIdx M ℓ C → Bool, ColumnOK hℓ a) ↔
      ∃ y : Fin (2 ^ ℓ) → Bool, M.Accepts hk x y := by
  rw [trace_lemma M hk x]
  constructor
  · rintro ⟨a, ha⟩
    exact network_fwd hk x hℓ hC a ha
  · rintro ⟨R, σ, h⟩
    exact network_bwd hk x hℓ hC R σ h

end EpRigidity.BSV
