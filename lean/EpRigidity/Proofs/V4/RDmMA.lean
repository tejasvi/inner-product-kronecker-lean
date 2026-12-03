import EpRigidity.Proofs.V4.RDmMAGauss
import EpRigidity.Proofs.V4.RandFourier

/-!
# Lemma 7.84

Fix `x` with `n = |x|`, `n' = |x̄|` in `[k/3, 2k/3]`, a configuration `θ` with multiplicities `c_l ≢ 0`, and
condition on the gates outside `A₀` and on the column multisets of the gates of `A₀` (`condProbG`). For each
assignment `σ` of the column values, the union bound over `R₀`, `β` and the boxes of prefix lengths gives
`Pr[W_θ ∈ 𝓡_m] ≤ ∑_{R₀, β} ∏_{i∈R''} Q_i(β)` with `|R''| = n'' = ⌈n'/4⌉`, at most `2^{n'} m^n` terms.

(b) If `b ≥ 1`, fix `l* ∈ A₀`: given the other prefix lengths, at most `m` lengths of `l*` put a row in
`κ𝟙 + β` (`c_{l*} 1_T` determines `T`), so `Q_i(β) ≤ m max_c μ_{l*}(c) ≤ m √(C₀ ln n/n)`.

(a) By Fourier expansion `Q_i(β) ≤ m X(σ)` with `X(σ) = m^{−n} ∑_χ ∏_{l∈A₀} |φ_l(χ; σ_l)|`. Minkowski's
inequality in `L^{n''}` and the independence of the `σ_l` give
`𝔼_σ X^{n''} ≤ (m^{−n} ∑_χ ∏_l M_l(χ))^{n''}`, `M_l(χ) = ‖φ_l(χ; ·)‖_{L^{n''}} ≤ 1`. Let `c*` be a most
frequent multiplicity on `A₀` (at least `⌈b/(m − 1)⌉` gates). For a middle `χ` and a gate with multiplicity
`c*`, `φ_l(χ; τ)` is the walk of the uniform arrangement of the values `c*χ_j`, so `M_l(χ) ≤ ϱ_m`
(`core_bound`); the other characters number at most `m 2^{H(δ)n} m^n 2^{−(1−δ)n}`.
-/

open Finset MeasureTheory

namespace EpRigidity

namespace RDmMA

open RDmWalk RDmFourier RDmGauss RDmCore RandPerm Classical

variable {k N m : ℕ}

theorem measurableSet_cnt (v : Fin k → ℝ) (P : Finset (Fin k)) (d : ℝ) (c : ℕ) :
    MeasurableSet {t : ℝ | (P.filter fun j => v j < t - d).card = c} := by
  have hm : Measurable fun t : ℝ => (P.filter fun j => v j < t - d).card := by
    have : (fun t : ℝ => (P.filter fun j => v j < t - d).card) =
        fun t => ∑ j ∈ P, if v j < t - d then 1 else 0 := by
      ext t; rw [card_filter]
    rw [this]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_const (measurable_id.sub measurable_const)
  exact hm (measurableSet_singleton c)

/-- The prefix law sums to one. -/
theorem sum_muPref' (v : Fin k → ℝ) (x : BVec k) (d : ℝ) :
    ∑ c ∈ range ((colSet x).card + 1), muPref v x d c = 1 := by
  set P := colSet x
  set Q : ℝ → ℕ := fun t => (P.filter fun j => v j < t - d).card
  have hmeas : ∀ c, MeasurableSet {t : ℝ | Q t = c} := fun c => measurableSet_cnt v P d c
  have hpt : ∀ t, ∑ c ∈ range (P.card + 1), {t' : ℝ | Q t' = c}.indicator (fun _ => (1 : ℝ)) t =
      1 := by
    intro t
    have hc : Q t ∈ range (P.card + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
    rw [sum_eq_single_of_mem _ hc]
    · simp
    · intro c _ hne
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq]
      exact fun h => hne h.symm
  have h1 : ∫ t, (1 : ℝ) ∂ProbabilityTheory.gaussianReal 0 1 = 1 := by simp
  rw [← h1, ← integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finset_sum _ fun c _ => (integrable_const _).indicator (hmeas c)]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_indicator_const _ (hmeas c), smul_eq_mul, mul_one]
  rfl

theorem condProbG_le (A₀ : Finset (Fin N)) (P : Finset (Fin k)) (V : Fin N × Fin k → ℝ)
    (E : (Fin N × Fin k → ℝ) → Prop) (B : (Fin N → PermOn P) → ℝ)
    (h : ∀ σ, (gaussLaw (Fin N × Fin k)).real {G | E (assignG A₀ P V σ G)} ≤ B σ) :
    condProbG A₀ P V E ≤ (∑ σ, B σ) / (Fintype.card (Fin N → PermOn P) : ℝ) := by
  unfold condProbG
  have hK : (0 : ℝ) < Fintype.card (Fin N → PermOn P) := by exact_mod_cast Fintype.card_pos
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) hK.le

theorem card_RSet (x : BVec k) : ((RSet x).card : ℝ) ≤ 2 ^ (rowSet x).card := by
  have := card_le_card (filter_subset (fun R₀ => ⌈((rowSet x).card : ℝ) / 4⌉₊ ≤ R₀.card)
    (rowSet x).powerset)
  rw [card_powerset] at this
  exact_mod_cast this

variable [NeZero m]

/-- From the bound for one row to the bound for one assignment. -/
theorem perSigma_of_row (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m)
    (V : Fin N × Fin k → ℝ) (σ : Fin N → PermOn (colSet x)) (Y : ℝ) (hY : 0 ≤ Y)
    (hrow : ∀ i β, Qrow (colSet x) θ.A0 (fun l c => muPref (gdir V l) x (θ.d l) c) (Ffix θ cm V i)
      (patS (colSet x) V σ cm) β ≤ Y) :
    (gaussLaw (Fin N × Fin k)).real
        {G | InRm m x (WθRDm m (gdir (assignG θ.A0 (colSet x) V σ G)) θ cm)} ≤
      (2 : ℝ) ^ (rowSet x).card * (m : ℝ) ^ (colSet x).card *
        Y ^ ⌈((rowSet x).card : ℝ) / 4⌉₊ := by
  refine (perSigma_le x θ cm V σ).trans ?_
  set n'' := ⌈((rowSet x).card : ℝ) / 4⌉₊
  have hQ0 : ∀ i β, 0 ≤ Qrow (colSet x) θ.A0 (fun l c => muPref (gdir V l) x (θ.d l) c)
      (Ffix θ cm V i) (patS (colSet x) V σ cm) β := by
    intro i β
    unfold Qrow
    exact sum_nonneg fun t _ => mul_nonneg (prod_nonneg fun l _ => measureReal_nonneg)
      (by split_ifs <;> norm_num)
  calc ∑ R₀ ∈ RSet x, ∑ β ∈ chiSet (m := m) (colSet x), ∏ i ∈ R2 n'' R₀,
        Qrow (colSet x) θ.A0 (fun l c => muPref (gdir V l) x (θ.d l) c) (Ffix θ cm V i)
          (patS (colSet x) V σ cm) β
      ≤ ∑ _R₀ ∈ RSet x, ∑ _β ∈ chiSet (m := m) (colSet x), Y ^ n'' := by
        refine sum_le_sum fun R₀ hR₀ => sum_le_sum fun β _ => ?_
        have hc : (R2 n'' R₀).card = n'' := by
          apply R2_card
          simp only [RSet, mem_filter] at hR₀
          exact hR₀.2
        calc ∏ i ∈ R2 n'' R₀, Qrow (colSet x) θ.A0 (fun l c => muPref (gdir V l) x (θ.d l) c)
              (Ffix θ cm V i) (patS (colSet x) V σ cm) β
            ≤ ∏ _i ∈ R2 n'' R₀, Y := Finset.prod_le_prod₀ (fun i _ => hQ0 i β) fun i _ => hrow i β
          _ = Y ^ n'' := by rw [prod_const, hc]
    _ = (RSet x).card * ((m : ℝ) ^ (colSet x).card * Y ^ n'') := by
        rw [sum_const, sum_const, card_chiSet, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (2 : ℝ) ^ (rowSet x).card * ((m : ℝ) ^ (colSet x).card * Y ^ n'') :=
        mul_le_mul_of_nonneg_right (card_RSet x) (by positivity)
    _ = _ := by ring

/-! ## Part (b) -/

theorem muPref_eq_zero (v : Fin k → ℝ) (x : BVec k) (d : ℝ) {c : ℕ} (hc : (colSet x).card < c) :
    muPref v x d c = 0 := by
  unfold muPref
  have : {z : ℝ | ((colSet x).filter fun j => v j < z - d).card = c} = ∅ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have := card_le_card (filter_subset (fun j => v j < z - d) (colSet x))
    omega
  rw [this, measureReal_empty]

theorem muPref_le_sqrt (v : Fin k → ℝ) (x : BVec k) (d : ℝ) (htyp : TypicalPair v x d) (c : ℕ) :
    muPref v x d c ≤ Real.sqrt (C0RD * Real.log (colSet x).card / (colSet x).card) := by
  by_cases hc : c < (colSet x).card + 1
  · have h1 : muPref v x d c ^ 2 ≤ collPref v x d :=
      single_le_sum (f := fun c => muPref v x d c ^ 2) (fun c _ => sq_nonneg _) (mem_range.mpr hc)
    calc muPref v x d c = Real.sqrt (muPref v x d c ^ 2) :=
          (Real.sqrt_sq measureReal_nonneg).symm
      _ ≤ Real.sqrt (collPref v x d) := Real.sqrt_le_sqrt h1
      _ ≤ _ := Real.sqrt_le_sqrt htyp
  · rw [muPref_eq_zero v x d (by omega)]
    exact Real.sqrt_nonneg _

theorem part_b (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (hcm : ∀ l ∈ θ.A, cm l ≠ 0) (hinj : ∀ l ∈ θ.A0, Set.InjOn (gdir V l) (colSet x))
    (htyp : ∀ l ∈ θ.A0, TypicalPair (gdir V l) x (θ.d l)) (hb : 1 ≤ θ.b) :
    condProbG θ.A0 (colSet x) V (fun V' => InRm m x (WθRDm m (gdir V') θ cm)) ≤
      (2 : ℝ) ^ (rowSet x).card * (m : ℝ) ^ (colSet x).card *
        ((m : ℝ) * Real.sqrt (C0RD * Real.log (colSet x).card / (colSet x).card)) ^
          ⌈((rowSet x).card : ℝ) / 4⌉₊ := by
  obtain ⟨ls, hls⟩ : θ.A0.Nonempty := card_pos.mp (by unfold RDConfig.b at hb; omega)
  have hlsA : ls ∈ θ.A := mem_of_mem_filter ls hls
  set M := Real.sqrt (C0RD * Real.log (colSet x).card / (colSet x).card)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hK : (0 : ℝ) < Fintype.card (Fin N → PermOn (colSet x)) := by exact_mod_cast Fintype.card_pos
  refine (condProbG_le _ _ _ _ (fun _ => (2 : ℝ) ^ (rowSet x).card * (m : ℝ) ^ (colSet x).card *
    ((m : ℝ) * M) ^ ⌈((rowSet x).card : ℝ) / 4⌉₊) fun σ => ?_).trans (le_of_eq ?_)
  · refine perSigma_of_row x θ cm V σ ((m : ℝ) * M) (by positivity) fun i β => ?_
    exact Qrow_le_max (colSet x) θ.A0 _ (fun l c => measureReal_nonneg)
      (fun l _ => sum_muPref' (gdir V l) x (θ.d l)) _ _ β hls
      (patS_inj x V σ cm (hcm ls hlsA) (hinj ls hls)) M
      (fun c => muPref_le_sqrt _ x _ (htyp ls hls) c)
  · rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-! ## Part (a) -/

/-- `φ_l(χ; τ) = ∑_c μ_l(c) ψ(∑_{j∈P} χ_j c_l [rank_l(j) < c])` for the assignment `τ` of the column values
of gate `l`. -/
noncomputable def phiT (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (l : Fin N) (χ : Fin k → ZMod m) (τ : PermOn (colSet x)) : ℂ :=
  ∑ c ∈ range ((colSet x).card + 1), (muPref (gdir V l) x (θ.d l) c : ℂ) *
    ZMod.stdAddChar (∑ j ∈ colSet x, χ j *
      (cm l * if rankU (fun j => V (l, τ.1 j)) (colSet x) j < c then 1 else 0))

/-- `M_l(χ) = (𝔼_τ |φ_l(χ; τ)|^q)^{1/q}`. -/
noncomputable def Mf (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (q : ℕ) (l : Fin N) (χ : Fin k → ZMod m) : ℝ :=
  ((∑ τ : PermOn (colSet x), ‖phiT x θ cm V l χ τ‖ ^ q) /
    (Fintype.card (PermOn (colSet x)) : ℝ)) ^ (1 / (q : ℝ))

theorem norm_phiT_le (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (l : Fin N) (χ : Fin k → ZMod m) (τ : PermOn (colSet x)) : ‖phiT x θ cm V l χ τ‖ ≤ 1 := by
  unfold phiT
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [← sum_muPref' (gdir V l) x (θ.d l)]
  refine sum_congr rfl fun c _ => ?_
  rw [norm_mul, norm_psi, mul_one, Complex.norm_real]
  exact Real.norm_of_nonneg measureReal_nonneg

theorem Mf_nonneg (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (q : ℕ) (l : Fin N) (χ : Fin k → ZMod m) : 0 ≤ Mf x θ cm V q l χ := by
  unfold Mf
  exact Real.rpow_nonneg (div_nonneg (sum_nonneg fun τ _ => by positivity) (Nat.cast_nonneg _)) _

theorem Mf_le_one (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (q : ℕ) (l : Fin N) (χ : Fin k → ZMod m) : Mf x θ cm V q l χ ≤ 1 := by
  unfold Mf
  have hK : (0 : ℝ) < Fintype.card (PermOn (colSet x)) := by exact_mod_cast Fintype.card_pos
  apply Real.rpow_le_one (div_nonneg (sum_nonneg fun τ _ => by positivity) hK.le) _
    (by positivity)
  rw [div_le_one hK]
  calc ∑ τ : PermOn (colSet x), ‖phiT x θ cm V l χ τ‖ ^ q ≤ ∑ _τ : PermOn (colSet x), (1 : ℝ) :=
        sum_le_sum fun τ _ => pow_le_one₀ (norm_nonneg _) (norm_phiT_le x θ cm V l χ τ)
    _ = Fintype.card (PermOn (colSet x)) := by simp

theorem phiT_eq_wphi (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (l : Fin N) (χ : Fin k → ZMod m) (a : Fin (colSet x).card → ZMod m)
    (Φ : PermOn (colSet x) ≃ Equiv.Perm (Fin (colSet x).card))
    (hΦ : ∀ (τ : PermOn (colSet x)) (c : ℕ),
      ∑ j ∈ colSet x with rankU (fun j => gdir V l (τ.1 j)) (colSet x) j < c, cm l * χ j =
        psum (a ∘ Φ τ) c) (τ : PermOn (colSet x)) :
    phiT x θ cm V l χ τ =
      wphi (colSet x).card (fun c => (muPref (gdir V l) x (θ.d l) c : ℂ)) (a ∘ Φ τ) := by
  unfold phiT wphi
  refine sum_congr rfl fun c _ => ?_
  congr 2
  rw [← hΦ τ c, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [gdir]
  by_cases h : rankU (fun j => V (l, τ.1 j)) (colSet x) j < c
  · simp only [h, if_true]; ring
  · simp only [h, if_false]; ring

theorem Mf_le_rho (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hm : 2 ≤ m) (n₁ : ℕ)
    (hn₁ : ∀ (n q : ℕ), n₁ ≤ n → (n : ℝ) / 8 ≤ q → (q : ℝ) ≤ n / 2 + 1 →
      ∀ μ : ℕ → ℝ, (∀ c, 0 ≤ μ c) → ∑ c ∈ range (n + 1), μ c = 1 →
        ∑ c ∈ range (n + 1), μ c ^ 2 ≤ C0RD * Real.log n / n →
      ∀ a : Fin n → ZMod m, (∀ b, ((univ.filter fun r => a r = b).card : ℝ) ≤ (1 - δ) * n) →
        (∑ p : Equiv.Perm (Fin n), ‖wphi n (fun c => (μ c : ℂ)) (a ∘ p)‖ ^ q) /
            (Nat.factorial n : ℝ) ≤
          Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log n))) ^ q)
    (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ) (q : ℕ)
    (hq0 : 1 ≤ q) (hn : n₁ ≤ (colSet x).card) (hq1 : ((colSet x).card : ℝ) / 8 ≤ q)
    (hq2 : (q : ℝ) ≤ (colSet x).card / 2 + 1) (l : Fin N)
    (hinj : Set.InjOn (gdir V l) (colSet x)) (htyp : TypicalPair (gdir V l) x (θ.d l))
    (χ : Fin k → ZMod m) (hmid : ¬ NotMiddle (colSet x) δ (cm l) χ) :
    Mf x θ cm V q l χ ≤
      Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log (colSet x).card))) := by
  set n := (colSet x).card
  set ρ := Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log n)))
  obtain ⟨a, Φ, hcount, hΦ⟩ := RDmPois.permOn_transport (gdir V l) (colSet x) hinj
    (fun j => cm l * χ j)
  have hcard : (Fintype.card (PermOn (colSet x)) : ℝ) = (Nat.factorial n : ℝ) := by
    rw [Fintype.card_congr Φ, Fintype.card_perm, Fintype.card_fin]
  have hmid' : ∀ b, ((univ.filter fun r => a r = b).card : ℝ) ≤ (1 - δ) * n := by
    intro b
    rw [hcount b]
    unfold NotMiddle at hmid
    push Not at hmid
    exact hmid b
  have hcore := hn₁ n q hn hq1 hq2 (fun c => muPref (gdir V l) x (θ.d l) c)
    (fun c => measureReal_nonneg) (sum_muPref' _ x _) htyp a hmid'
  have hsum : ∑ τ : PermOn (colSet x), ‖phiT x θ cm V l χ τ‖ ^ q =
      ∑ p : Equiv.Perm (Fin n),
        ‖wphi n (fun c => (muPref (gdir V l) x (θ.d l) c : ℂ)) (a ∘ p)‖ ^ q := by
    rw [← Φ.sum_comp (fun p => ‖wphi n (fun c => (muPref (gdir V l) x (θ.d l) c : ℂ)) (a ∘ p)‖ ^ q)]
    exact sum_congr rfl fun τ _ => by rw [phiT_eq_wphi x θ cm V l χ a Φ hΦ τ]
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  unfold Mf
  rw [hsum, hcard]
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  calc ((∑ p : Equiv.Perm (Fin n),
        ‖wphi n (fun c => (muPref (gdir V l) x (θ.d l) c : ℂ)) (a ∘ p)‖ ^ q) /
          (Nat.factorial n : ℝ)) ^ (1 / (q : ℝ))
      ≤ (ρ ^ q) ^ (1 / (q : ℝ)) :=
        Real.rpow_le_rpow (div_nonneg (sum_nonneg fun p _ => by positivity) (Nat.cast_nonneg _))
          hcore (by positivity)
    _ = ρ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Minkowski's inequality and the independence of the assignments. -/
theorem avg_X_le (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (q : ℕ) (hq : 1 ≤ q) :
    (∑ σ : Fin N → PermOn (colSet x), ((∑ χ ∈ chiSet (m := m) (colSet x),
        ∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ (colSet x).card) ^ q) /
          (Fintype.card (Fin N → PermOn (colSet x)) : ℝ) ≤
      (∑ χ ∈ chiSet (m := m) (colSet x),
        (∏ l ∈ θ.A0, Mf x θ cm V q l χ) / (m : ℝ) ^ (colSet x).card) ^ q := by
  set n := (colSet x).card
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hM := RandFourier.minkowski_avg (chiSet (m := m) (colSet x))
    (fun χ (σ : Fin N → PermOn (colSet x)) => (∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ n)
    (fun χ σ => div_nonneg (prod_nonneg fun l _ => norm_nonneg _) hmn.le) q hq
  have e1 : ∀ σ : Fin N → PermOn (colSet x), (∑ χ ∈ chiSet (m := m) (colSet x),
      ∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ n =
      ∑ χ ∈ chiSet (m := m) (colSet x), (∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ n :=
    fun σ => sum_div _ _ _
  simp_rw [e1]
  refine hM.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun χ _ => ?_
  have e2 : ∀ σ : Fin N → PermOn (colSet x),
      ((∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ n) ^ q =
        (∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖ ^ q) / ((m : ℝ) ^ n) ^ q :=
    fun σ => by rw [div_pow, prod_pow]
  simp_rw [e2]
  rw [← sum_div, div_right_comm,
    RandFourier.avg_prod θ.A0 (fun l τ => ‖phiT x θ cm V l χ τ‖ ^ q)]
  have hY : 0 ≤ ∏ l ∈ θ.A0, (∑ τ : PermOn (colSet x), ‖phiT x θ cm V l χ τ‖ ^ q) /
      (Fintype.card (PermOn (colSet x)) : ℝ) :=
    prod_nonneg fun l _ => div_nonneg (sum_nonneg fun τ _ => by positivity) (Nat.cast_nonneg _)
  rw [Real.div_rpow hY (by positivity), ← Real.finsetProd_rpow _ _
    (fun l _ => div_nonneg (sum_nonneg fun τ _ => by positivity) (Nat.cast_nonneg _))]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hmn.le, mul_one_div_cancel hq0.ne', Real.rpow_one]

/-- The sum over the characters. -/
theorem char_sum_le (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hm : 2 ≤ m) (n₁ : ℕ)
    (hn₁ : ∀ (n q : ℕ), n₁ ≤ n → (n : ℝ) / 8 ≤ q → (q : ℝ) ≤ n / 2 + 1 →
      ∀ μ : ℕ → ℝ, (∀ c, 0 ≤ μ c) → ∑ c ∈ range (n + 1), μ c = 1 →
        ∑ c ∈ range (n + 1), μ c ^ 2 ≤ C0RD * Real.log n / n →
      ∀ a : Fin n → ZMod m, (∀ b, ((univ.filter fun r => a r = b).card : ℝ) ≤ (1 - δ) * n) →
        (∑ p : Equiv.Perm (Fin n), ‖wphi n (fun c => (μ c : ℂ)) (a ∘ p)‖ ^ q) /
            (Nat.factorial n : ℝ) ≤
          Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log n))) ^ q)
    (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ) (q : ℕ)
    (hq0 : 1 ≤ q) (hn : n₁ ≤ (colSet x).card) (hq1 : ((colSet x).card : ℝ) / 8 ≤ q)
    (hq2 : (q : ℝ) ≤ (colSet x).card / 2 + 1) (hcm : ∀ l ∈ θ.A, cm l ≠ 0)
    (hinj : ∀ l ∈ θ.A0, Set.InjOn (gdir V l) (colSet x))
    (htyp : ∀ l ∈ θ.A0, TypicalPair (gdir V l) x (θ.d l)) :
    ∑ χ ∈ chiSet (m := m) (colSet x), (∏ l ∈ θ.A0, Mf x θ cm V q l χ) / (m : ℝ) ^ (colSet x).card ≤
      Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log (colSet x).card))) ^
          ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ +
        (m : ℝ) * (2 : ℝ) ^ (-(((colSet x).card : ℝ) * (1 - δ - entropy2 δ))) := by
  set n := (colSet x).card
  set ρ := Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log n)))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    have := C0RD_ge_two
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    positivity
  have hE : 0 ≤ (m : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (1 - δ - entropy2 δ))) := by positivity
  have hcardχ : ((chiSet (m := m) (colSet x)).card : ℝ) = (m : ℝ) ^ n := by
    rw [card_chiSet]; push_cast; rfl
  by_cases hA : θ.A0 = ∅
  · have hb : θ.b = 0 := by unfold RDConfig.b; rw [hA, card_empty]
    rw [hb]
    simp only [hA, prod_empty, Nat.cast_zero, zero_div, Nat.ceil_zero, pow_zero]
    rw [sum_const, nsmul_eq_mul, hcardχ, mul_one_div_cancel hmn.ne']
    linarith
  · obtain ⟨cs, hcs, hB⟩ := exists_frequent hm θ.A0 cm
      (fun l hl => hcm l (mem_of_mem_filter l hl))
    have hbB : ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ ≤ (θ.A0.filter fun l => cm l = cs).card := hB
    have hmid : ∀ χ ∈ chiSet (m := m) (colSet x), ¬ NotMiddle (colSet x) δ cs χ →
        ∏ l ∈ θ.A0, Mf x θ cm V q l χ ≤ ρ ^ ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ := by
      intro χ _ hχ
      rw [← prod_filter_mul_prod_filter_not θ.A0 (fun l => cm l = cs)]
      calc (∏ l ∈ θ.A0.filter fun l => cm l = cs, Mf x θ cm V q l χ) *
            ∏ l ∈ θ.A0.filter fun l => ¬ cm l = cs, Mf x θ cm V q l χ
          ≤ (∏ _l ∈ θ.A0.filter fun l => cm l = cs, ρ) * 1 := by
            apply mul_le_mul _ _ (prod_nonneg fun l _ => Mf_nonneg _ _ _ _ _ _ _)
              (prod_nonneg fun l _ => hρ0)
            · refine Finset.prod_le_prod₀ (fun l _ => Mf_nonneg _ _ _ _ _ _ _) fun l hl => ?_
              have hl' := mem_filter.mp hl
              apply Mf_le_rho δ hδ0 hδ1 hm n₁ hn₁ x θ cm V q hq0 hn hq1 hq2 l (hinj l hl'.1)
                (htyp l hl'.1) χ
              rw [hl'.2]
              exact hχ
            · exact prod_le_one₀ (fun l _ => Mf_nonneg _ _ _ _ _ _ _)
                fun l _ => Mf_le_one _ _ _ _ _ _ _
        _ = ρ ^ (θ.A0.filter fun l => cm l = cs).card := by rw [prod_const, mul_one]
        _ ≤ ρ ^ ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ := pow_le_pow_of_le_one hρ0 hρ1 hbB
    have hnm := card_nonmiddle_le (m := m) (colSet x) δ hδ0 (by linarith) cs hcs
    rw [← sum_filter_not_add_sum_filter (chiSet (m := m) (colSet x)) (NotMiddle (colSet x) δ cs)]
    apply add_le_add
    · calc ∑ χ ∈ (chiSet (m := m) (colSet x)).filter (fun χ => ¬ NotMiddle (colSet x) δ cs χ),
            (∏ l ∈ θ.A0, Mf x θ cm V q l χ) / (m : ℝ) ^ n
          ≤ ∑ _χ ∈ chiSet (m := m) (colSet x), ρ ^ ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ / (m : ℝ) ^ n := by
            refine (sum_le_sum fun χ hχ => div_le_div_of_nonneg_right
              (hmid χ (mem_filter.mp hχ).1 (mem_filter.mp hχ).2) hmn.le).trans ?_
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun χ _ _ => by positivity
        _ = ρ ^ ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ := by
            rw [sum_const, nsmul_eq_mul, hcardχ]
            field_simp
    · calc ∑ χ ∈ (chiSet (m := m) (colSet x)).filter (fun χ => NotMiddle (colSet x) δ cs χ),
            (∏ l ∈ θ.A0, Mf x θ cm V q l χ) / (m : ℝ) ^ n
          ≤ ∑ _χ ∈ (chiSet (m := m) (colSet x)).filter (fun χ => NotMiddle (colSet x) δ cs χ),
              1 / (m : ℝ) ^ n := by
            refine sum_le_sum fun χ _ => div_le_div_of_nonneg_right ?_ hmn.le
            exact prod_le_one₀ (fun l _ => Mf_nonneg _ _ _ _ _ _ _) fun l _ => Mf_le_one _ _ _ _ _ _ _
        _ = (((chiSet (m := m) (colSet x)).filter
              (fun χ => NotMiddle (colSet x) δ cs χ)).card : ℝ) / (m : ℝ) ^ n := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (m : ℝ) * ((2 : ℝ) ^ (entropy2 δ * n) * ((m : ℝ) ^ n * 2 ^ (-((1 - δ) * n)))) /
              (m : ℝ) ^ n := div_le_div_of_nonneg_right hnm hmn.le
        _ = (m : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (1 - δ - entropy2 δ))) := by
            have e : (2 : ℝ) ^ (entropy2 δ * n) * 2 ^ (-((1 - δ) * n)) =
                (2 : ℝ) ^ (-((n : ℝ) * (1 - δ - entropy2 δ))) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1
              ring
            rw [← e]
            field_simp

theorem q_bounds (x : BVec k) (hmid : MidSizes x) (hn : 1 ≤ (colSet x).card) :
    1 ≤ ⌈((rowSet x).card : ℝ) / 4⌉₊ ∧
      ((colSet x).card : ℝ) / 8 ≤ ⌈((rowSet x).card : ℝ) / 4⌉₊ ∧
      (⌈((rowSet x).card : ℝ) / 4⌉₊ : ℝ) ≤ (colSet x).card / 2 + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hmid
  have hn' : (1 : ℝ) ≤ (colSet x).card := by exact_mod_cast hn
  have hle := Nat.le_ceil (((rowSet x).card : ℝ) / 4)
  have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ((rowSet x).card : ℝ) / 4 by positivity)
  refine ⟨?_, by linarith, by linarith⟩
  have : (0 : ℝ) < ((rowSet x).card : ℝ) / 4 := by linarith
  have : (0 : ℝ) < ⌈((rowSet x).card : ℝ) / 4⌉₊ := lt_of_lt_of_le this hle
  exact_mod_cast this

theorem part_a (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hm : 2 ≤ m) (n₁ : ℕ)
    (hn₁ : ∀ (n q : ℕ), n₁ ≤ n → (n : ℝ) / 8 ≤ q → (q : ℝ) ≤ n / 2 + 1 →
      ∀ μ : ℕ → ℝ, (∀ c, 0 ≤ μ c) → ∑ c ∈ range (n + 1), μ c = 1 →
        ∑ c ∈ range (n + 1), μ c ^ 2 ≤ C0RD * Real.log n / n →
      ∀ a : Fin n → ZMod m, (∀ b, ((univ.filter fun r => a r = b).card : ℝ) ≤ (1 - δ) * n) →
        (∑ p : Equiv.Perm (Fin n), ‖wphi n (fun c => (μ c : ℂ)) (a ∘ p)‖ ^ q) /
            (Nat.factorial n : ℝ) ≤
          Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log n))) ^ q)
    (x : BVec k) (θ : RDConfig N) (cm : Fin N → ZMod m) (V : Fin N × Fin k → ℝ)
    (hcm : ∀ l ∈ θ.A, cm l ≠ 0) (hmid : MidSizes x) (hn : n₁ ≤ (colSet x).card)
    (hn1 : 1 ≤ (colSet x).card) (hinj : ∀ l ∈ θ.A0, Set.InjOn (gdir V l) (colSet x))
    (htyp : ∀ l ∈ θ.A0, TypicalPair (gdir V l) x (θ.d l)) :
    condProbG θ.A0 (colSet x) V (fun V' => InRm m x (WθRDm m (gdir V') θ cm)) ≤
      (2 : ℝ) ^ (rowSet x).card * (m : ℝ) ^ (colSet x).card *
        ((m : ℝ) * Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log (colSet x).card))) ^
            ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ +
          (m : ℝ) ^ 2 * (2 : ℝ) ^ (-(((colSet x).card : ℝ) * (1 - δ - entropy2 δ)))) ^
          ⌈((rowSet x).card : ℝ) / 4⌉₊ := by
  set n := (colSet x).card
  set n' := (rowSet x).card
  set q := ⌈(n' : ℝ) / 4⌉₊ with hqdef
  obtain ⟨hq0, hq1, hq2⟩ := q_bounds x hmid hn1
  set ρ := Real.exp (-(deltaM δ m ^ 2 / (150 * C0RD * Real.log n)))
  set E := (2 : ℝ) ^ (-((n : ℝ) * (1 - δ - entropy2 δ)))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  set X : (Fin N → PermOn (colSet x)) → ℝ := fun σ =>
    (∑ χ ∈ chiSet (m := m) (colSet x), ∏ l ∈ θ.A0, ‖phiT x θ cm V l χ (σ l)‖) / (m : ℝ) ^ n
    with hX
  have hX0 : ∀ σ, 0 ≤ X σ := fun σ =>
    div_nonneg (sum_nonneg fun χ _ => prod_nonneg fun l _ => norm_nonneg _) hmn.le
  have hA1 : ∀ σ, (gaussLaw (Fin N × Fin k)).real
      {G | InRm m x (WθRDm m (gdir (assignG θ.A0 (colSet x) V σ G)) θ cm)} ≤
        (2 : ℝ) ^ n' * (m : ℝ) ^ n * ((m : ℝ) * X σ) ^ q := by
    intro σ
    refine perSigma_of_row x θ cm V σ ((m : ℝ) * X σ) (mul_nonneg hm0.le (hX0 σ)) fun i β => ?_
    exact Qrow_le_fourier (colSet x) θ.A0 _ (fun l c => measureReal_nonneg) _ _ β
  have hK : (0 : ℝ) < Fintype.card (Fin N → PermOn (colSet x)) := by exact_mod_cast Fintype.card_pos
  have hchar := char_sum_le δ hδ0 hδ1 hm n₁ hn₁ x θ cm V q hq0 hn hq1 hq2 hcm hinj htyp
  have havg := avg_X_le x θ cm V q hq0
  refine (condProbG_le _ _ _ _ _ hA1).trans ?_
  have e1 : (∑ σ : Fin N → PermOn (colSet x), (2 : ℝ) ^ n' * (m : ℝ) ^ n * ((m : ℝ) * X σ) ^ q) /
      (Fintype.card (Fin N → PermOn (colSet x)) : ℝ) =
      (2 : ℝ) ^ n' * (m : ℝ) ^ n * (m : ℝ) ^ q *
        ((∑ σ : Fin N → PermOn (colSet x), X σ ^ q) /
          (Fintype.card (Fin N → PermOn (colSet x)) : ℝ)) := by
    simp_rw [mul_pow]
    rw [← mul_sum, ← mul_sum]
    ring
  rw [e1]
  have hS0 : 0 ≤ ∑ χ ∈ chiSet (m := m) (colSet x),
      (∏ l ∈ θ.A0, Mf x θ cm V q l χ) / (m : ℝ) ^ n :=
    sum_nonneg fun χ _ => div_nonneg (prod_nonneg fun l _ => Mf_nonneg _ _ _ _ _ _ _) hmn.le
  calc (2 : ℝ) ^ n' * (m : ℝ) ^ n * (m : ℝ) ^ q *
        ((∑ σ : Fin N → PermOn (colSet x), X σ ^ q) /
          (Fintype.card (Fin N → PermOn (colSet x)) : ℝ))
      ≤ (2 : ℝ) ^ n' * (m : ℝ) ^ n * (m : ℝ) ^ q * (ρ ^ ⌈(θ.b : ℝ) / ((m : ℝ) - 1)⌉₊ +
          (m : ℝ) * E) ^ q := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact havg.trans (pow_le_pow_left₀ hS0 hchar q)
    _ = _ := by
        rw [mul_assoc ((2 : ℝ) ^ n' * (m : ℝ) ^ n), ← mul_pow]
        congr 2
        ring

/-- **Lemma 7.84.** -/
theorem _root_.EpRigidity.ncm_lem_MA_holds : ncm_lem_MA := by
  intro δ m hδ0 hδ1 hm
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨n₁, hn₁⟩ := core_bound δ m hδ0 hδ1 hm
  refine ⟨max n₁ 1, fun k N x θ cm V _ hcm hmid hn hinj htyp => ?_⟩
  have hn1 : n₁ ≤ (colSet x).card := (le_max_left _ _).trans hn
  have hn2 : 1 ≤ (colSet x).card := (le_max_right _ _).trans hn
  exact ⟨part_a δ hδ0 hδ1 hm n₁ hn₁ x θ cm V hcm hmid hn1 hn2 hinj htyp,
    fun hb => part_b x θ cm V hcm hinj htyp hb⟩

end RDmMA

end EpRigidity
