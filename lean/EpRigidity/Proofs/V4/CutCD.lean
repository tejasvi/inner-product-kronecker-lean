import EpRigidity.Proofs.V4.CutGate

/-!
# Lemma 7.48: the rank of the pair intervals

For the rows `i₀, i₁` with independent fresh values, the pair interval of the gate `l` is
`P_l = X_l(z₀(l)) Δ X_l(z₁(l))`, independent over `l`, with law `q_l`, and `D = {P_l : l ∈ A^C} ∖ {∅}`.
Let `σ_l(g) = 1 − e^{−2c* pairMass_l(· = g)} = 1 − e^{−c* q_l(g)}` (`g ≠ ∅`). For every set `T` of
nonempty vectors, `x = Pr[P_l ∈ T] ≤ 1 − q_l(∅) ≤ n/(n+1)`, so `x ≤ 1 − e^{−c* x} =
1 − ∏_{g∈T}(1 − σ_l(g))`. By the domination lemma, `Pr[rank D ≥ r] ≤ Pr[rank K' ≥ r]` where `K'`
contains each `g` independently with probability `1 − ∏_l(1 − σ_l(g)) = 1 − e^{−2c*W_g} =
1 − (1 − t_g)^{c*}`, which is the law of `K_1 ∪ ⋯ ∪ K_{c*}`; and `rank(⋃_j K_j) ≤ ∑_j rank K_j`.
For the tail, if `∑_j rank K_j ≥ c*(μ + λ)` then some `rank K_j ≥ μ + λ`, which has probability at
most `e^{−3λ/8}` for `λ ≥ μ`.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace Cut

open TP Classical

variable {k : ℕ}

theorem cStar_ge (k : ℕ) : max (2 * Real.log ((k : ℝ) + 1)) 2 ≤ (cStar k : ℝ) :=
  Nat.le_ceil _

theorem cStar_pos (k : ℕ) : 0 < cStar k := by
  have h := cStar_ge k
  have : (2 : ℝ) ≤ cStar k := le_trans (le_max_right _ _) h
  have : (0 : ℝ) < cStar k := by linarith
  exact_mod_cast this

theorem cStar_ge_log (k n : ℕ) (hn : n ≤ k) : 2 * Real.log ((n : ℝ) + 1) ≤ (cStar k : ℝ) := by
  refine le_trans ?_ (le_trans (le_max_left _ _) (cStar_ge k))
  have hn' : (n : ℝ) ≤ k := by exact_mod_cast hn
  have : Real.log ((n : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

theorem rk2_sup_le {m : ℕ} (Ks : Fin m → Finset (Finset (Fin k))) (s : Finset (Fin m)) :
    rk2 (s.sup Ks) ≤ ∑ j ∈ s, rk2 (Ks j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (rk2_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- The dominating probabilities of one gate. -/
noncomputable def sigG (α : ℝ) {N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (cs : ℕ) (l : Fin N) (g : Finset (Fin k)) : ℝ :=
  1 - Real.exp (-(2 * cs * pairMass α (u l) (colSet x) (θ.γ l) fun g' => g' = g))

theorem sigG_isProb (α : ℝ) {N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k)
    (cs : ℕ) (l : Fin N) : IsProb (sigG α u θ x cs l) := by
  intro g
  unfold sigG
  have h0 := pairMass_nonneg α (u l) (colSet x) (θ.γ l) (fun g' => g' = g)
  have h1 : Real.exp (-(2 * cs * pairMass α (u l) (colSet x) (θ.γ l) fun g' => g' = g)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ 2 * cs * pairMass α (u l) (colSet x) (θ.γ l) (fun g' => g' = g) := by
        positivity
      linarith)
  have h2 := Real.exp_pos (-(2 * cs * pairMass α (u l) (colSet x) (θ.γ l) fun g' => g' = g))
  constructor <;> linarith

/-- The one-gate domination hypothesis. -/
theorem gate_dom (α : ℝ) {N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k) (l : Fin N)
    (T : Finset (Finset (Fin k))) (hT0 : ∅ ∉ T) :
    ∑ b ∈ T, qlaw (sufMap α (u l) (colSet x) (θ.γ l)) b ≤
      1 - ∏ b ∈ T, (1 - sigG α u θ x (cStar k) l b) := by
  set f := sufMap α (u l) (colSet x) (θ.γ l) with hf_def
  have hf := sufMap_meas α (u l) (colSet x) (θ.γ l)
  have hchain := sufMap_chain α (u l) (colSet x) (θ.γ l)
  have hC : ∀ U, f U ⊆ colSet x := fun U => xsuf_subset _ _ _ _
  -- `1 − σ = e^{−c* q}` on `T`
  have h1 : ∀ b ∈ T, 1 - sigG α u θ x (cStar k) l b = Real.exp (-((cStar k : ℝ) * qlaw f b)) := by
    intro b hb
    have hb0 : b ≠ ∅ := fun h => hT0 (h ▸ hb)
    unfold sigG
    rw [qlaw_eq_two f hf hchain b hb0]
    have : pairMass α (u l) (colSet x) (θ.γ l) (fun g' => g' = b) =
        (unif01.prod unif01).real {p : ℝ × ℝ | f p.2 ⊂ f p.1 ∧ f p.1 \ f p.2 = b} := rfl
    rw [this]
    ring_nf
  rw [Finset.prod_congr rfl h1, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  -- `x ≤ n/(n+1)`
  set xT := ∑ b ∈ T, qlaw f b with hxT
  have hx0 : 0 ≤ xT := Finset.sum_nonneg fun b _ => qlaw_nonneg f b
  have hx1 : xT ≤ ((colSet x).card : ℝ) / ((colSet x).card + 1) := by
    have hsub : T ⊆ univ.erase ∅ := fun b hb => Finset.mem_erase.2 ⟨fun h => hT0 (h ▸ hb),
      Finset.mem_univ _⟩
    have e1 : xT ≤ ∑ b ∈ univ.erase ∅, qlaw f b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => qlaw_nonneg f b
    have e2 : ∑ b ∈ univ.erase ∅, qlaw f b = 1 - qlaw f ∅ := by
      rw [← qlaw_sum f hf, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
      ring
    have e3 := qlaw_empty_ge f hf (colSet x) hC hchain
    have hpos : (0 : ℝ) < (colSet x).card + 1 := by positivity
    have e4 : 1 - 1 / ((colSet x).card + 1 : ℝ) = ((colSet x).card : ℝ) / ((colSet x).card + 1) := by
      field_simp; ring
    linarith
  have hcs := cStar_ge_log k (colSet x).card
    ((Finset.card_le_univ _).trans (by simp))
  exact scalar_dom hcs hx0 hx1

/-- `1 − ∏_{l∈A^C}(1 − σ_l(g)) = 1 − (1 − t_g)^{c*}`. -/
theorem sig_prod_eq (α : ℝ) {N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k) (cs : ℕ) :
    (fun g => 1 - ∏ l ∈ θ.AC, (1 - sigG α u θ x cs l g)) =
      fun g => 1 - (1 - tg α u θ x g) ^ cs := by
  funext g
  congr 1
  unfold sigG tg Wg
  simp only [sub_sub_cancel]
  rw [← Real.exp_sum, ← Real.exp_nat_mul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The domination part of Lemma 7.48. -/
theorem cd_part1 (α : ℝ) {N : ℕ} (u : Fin N → Fin k → ℝ) (θ : Config N) (x : BVec k) (r : ℝ) :
    (weightLaw (Fin N × Fin 2)).real {z | r ≤ (rk2 (Dpair u θ x
          (fun l => rpW α k (z (l, 0))) (fun l => rpW α k (z (l, 1)))) : ℝ)} ≤
        ∑ Ks ∈ Fintype.piFinset (fun _ : Fin (cStar k) => (colSet x).powerset.powerset),
          (∏ j, lawK (tg α u θ x) (colSet x).powerset (Ks j)) *
            if r ≤ ∑ j, (rk2 (Ks j) : ℝ) then 1 else 0 := by
  set C := colSet x with hC
  set G := C.powerset with hG
  set f : Fin N → ℝ → Finset (Fin k) := fun l => sufMap α (u l) C (θ.γ l) with hf_def
  have hf : ∀ l b, MeasurableSet {U | f l U = b} := fun l b => sufMap_meas α (u l) C (θ.γ l) b
  set U : Finset (Finset (Fin k)) → Prop := fun S => r ≤ (rk2 S : ℝ) with hU_def
  have hU : ∀ S S', S ⊆ S' → U S → U S' := fun S S' h hS =>
    le_trans hS (by exact_mod_cast rk2_mono h)
  -- finite reduction over the pairs of cells
  have hA := pi2_real_eq_sum f hf
    (fun b => U (Dimg θ.AC (fun l => symmDiff (b l).1 (b l).2)))
  -- the law of the pair intervals
  have hB := sum_pushforward
    (fun l (AB : Finset (Fin k) × Finset (Fin k)) =>
      unif01.real {U | f l U = AB.1} * unif01.real {U | f l U = AB.2})
    (fun AB : Finset (Fin k) × Finset (Fin k) => symmDiff AB.1 AB.2)
    (fun c => if U (Dimg θ.AC c) then (1 : ℝ) else 0)
  have hD := domination N (fun l => qlaw (f l)) (sigG α u θ x (cStar k)) G
    (fun l b => qlaw_nonneg (f l) b) (fun l => qlaw_sum (f l) (hf l))
    (fun l => sigG_isProb α u θ x (cStar k) l)
    (fun l b h _ => qlaw_supp (f l) C (fun U => xsuf_subset _ _ _ _) b h)
    (fun l T _ hT0 => gate_dom α u θ x l T hT0) θ.AC U hU
  rw [sig_prod_eq, ← EK_union_pow] at hD
  have htp := tg_isProb α u θ x
  calc (weightLaw (Fin N × Fin 2)).real {z | r ≤ (rk2 (Dpair u θ x
          (fun l => rpW α k (z (l, 0))) (fun l => rpW α k (z (l, 1)))) : ℝ)}
      = ∑ a : Fin N → Finset (Fin k) × Finset (Fin k),
          if U (Dimg θ.AC (fun l => symmDiff (a l).1 (a l).2)) then
            ∏ l, (unif01.real {U | f l U = (a l).1} * unif01.real {U | f l U = (a l).2})
          else 0 := hA
    _ = ∑ a : Fin N → Finset (Fin k) × Finset (Fin k),
          (∏ l, (unif01.real {U | f l U = (a l).1} * unif01.real {U | f l U = (a l).2})) *
            (if U (Dimg θ.AC (fun l => symmDiff (a l).1 (a l).2)) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    _ = ∑ c : Fin N → Finset (Fin k), (∏ l, qlaw (f l) (c l)) *
          (if U (Dimg θ.AC c) then (1 : ℝ) else 0) := hB
    _ ≤ ∑ Ks ∈ Fintype.piFinset (fun _ : Fin (cStar k) => G.powerset),
          (∏ j, lawK (tg α u θ x) G (Ks j)) * (if U (univ.sup Ks) then (1 : ℝ) else 0) := hD
    _ ≤ _ := by
        refine Finset.sum_le_sum fun Ks _ => ?_
        refine mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun j _ => lawK_nonneg htp G (Ks j))
        by_cases h1 : U (univ.sup Ks)
        · have h2 : r ≤ ∑ j, (rk2 (Ks j) : ℝ) := by
            refine le_trans h1 ?_
            have := rk2_sup_le Ks univ
            exact_mod_cast this
          rw [if_pos h1, if_pos h2]
        · rw [if_neg h1]; split_ifs <;> norm_num

/-- **Lemma 7.48.** -/
theorem tp_lem_cd_holds : tp_lem_cd := by
  intro α C₁ k N u θ x _ _
  refine ⟨fun r => cd_part1 α u θ x r, ?_⟩
  intro lam hlam
  set G := (colSet x).powerset with hG
  set t := tg α u θ x with ht
  have htp : IsProb t := tg_isProb α u θ x
  set μ := muθ α u θ x with hμ
  have hμE : μ = EK t G (fun K => (rk2 K : ℝ)) := rfl
  refine (cd_part1 α u θ x _).trans ?_
  have hne : (univ : Finset (Fin (cStar k))).Nonempty := ⟨⟨0, cStar_pos k⟩, Finset.mem_univ _⟩
  have hpt : ∀ Ks : Fin (cStar k) → Finset (Finset (Fin k)),
      (if (cStar k : ℝ) * (μ + lam) ≤ ∑ j, (rk2 (Ks j) : ℝ) then (1 : ℝ) else 0) ≤
        ∑ j, (if μ + lam ≤ (rk2 (Ks j) : ℝ) then (1 : ℝ) else 0) := by
    intro Ks
    split_ifs with h
    · have h' : ∑ _j : Fin (cStar k), (μ + lam) ≤ ∑ j, (rk2 (Ks j) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact h
      obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hne h'
      calc (1 : ℝ) = if μ + lam ≤ (rk2 (Ks j) : ℝ) then (1 : ℝ) else 0 := by rw [if_pos hj]
        _ ≤ _ := Finset.single_le_sum (f := fun j => if μ + lam ≤ (rk2 (Ks j) : ℝ) then (1 : ℝ)
            else 0) (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  calc ∑ Ks ∈ Fintype.piFinset (fun _ : Fin (cStar k) => G.powerset),
        (∏ j, lawK t G (Ks j)) *
          (if (cStar k : ℝ) * (μ + lam) ≤ ∑ j, (rk2 (Ks j) : ℝ) then (1 : ℝ) else 0)
      ≤ ∑ Ks ∈ Fintype.piFinset (fun _ : Fin (cStar k) => G.powerset),
          (∏ j, lawK t G (Ks j)) * ∑ j, (if μ + lam ≤ (rk2 (Ks j) : ℝ) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun Ks _ => mul_le_mul_of_nonneg_left (hpt Ks)
          (Finset.prod_nonneg fun j _ => lawK_nonneg htp G (Ks j))
    _ = ∑ j : Fin (cStar k), ∑ Ks ∈ Fintype.piFinset (fun _ : Fin (cStar k) => G.powerset),
          (∏ j', lawK t G (Ks j')) * (if μ + lam ≤ (rk2 (Ks j) : ℝ) then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ _j : Fin (cStar k), EK t G (fun K => if μ + lam ≤ (rk2 K : ℝ) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact sum_piFinset_marginal t G j (fun K => if μ + lam ≤ (rk2 K : ℝ) then (1 : ℝ) else 0)
    _ = (cStar k : ℝ) * EK t G (fun K => if μ + lam ≤ (rk2 K : ℝ) then (1 : ℝ) else 0) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (cStar k : ℝ) * Real.exp (-(3 * lam / 8)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have := rank_tail htp G lam (by rw [← hμE]; exact hlam)
        rw [← hμE] at this
        exact this

end Cut

end EpRigidity
