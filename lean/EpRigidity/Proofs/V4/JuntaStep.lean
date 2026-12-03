import EpRigidity.Proofs.V4.JuntaInvol

/-!
# Good points and the reverse-move coupling (Steps 2 and 3 of Lemma 7.19)

Fix `G' ⊆ G`, a level set `L = L_b` of the fiber over `G`, `1 ≤ h`, a sign `σ` and `v`.

* `Psi cJ σ I J y`: for `σ = +` it is `∑_{i∈I} c_i y_i + ∑_{j∈J} c_j (1 − y_j)`, for `σ = −` it is
  `−∑_{i∈I} c_i (1 − y_i) − ∑_{j∈J} c_j y_j` (the right side of (7.9)).
* `GoodPt`: there is `V` with `|V| ≤ v` such that `F(x^ω, y) = Ψ_σ(ω, y)` for every `h`-move `ω`
  inside `G' ∖ V` applicable at `x`. `Typ`: all four quarters of `G'` have at least `|G'|/8` elements.
* At a good point `x'` the reverse `(J, I)` of a level-preserving move `(I, J)` with `x'` its image
  gives `F(x, y) = ∑_{j∈J} c_j` (`σ = +`) or `−∑_{i∈I} c_i` (`σ = −`) (`F_eq_of_good`).
* `beta z`: the fraction of level-preserving moves `ω` at `z` whose image pair `(z^ω, ω^{-1})` is
  bad (the image is not good, not typical, or `ω^{-1}` meets `V(z^ω)`). By the involution,
  `∑_{z∈L} β(z) ≤ #{z ∈ L not good or not typical} + |L| · 16hv/|G'|` (`sum_beta_le`).
* `card_Fne_le`: if `c_i = γ` on `G' ∖ S₀` and `16h|S₀| ≤ |G'|`, then every typical `z ∈ L` with
  `F(z) ≠ σhγ` has `β(z) ≥ 1/2`, so there are at most `2∑β` of them.
* `card_badj_le` (`h = 1`, `σ = +`): `#{j ∈ Q₁₁ : c_j ≠ F(z)} ≤ β(z) n₁₁` at typical `z`.
-/

open Finset

namespace EpRigidity

namespace JuntaStep

open TP Classical JuntaCount JuntaInvol

variable {k : ℕ}

/-- `Ψ_σ(ω, y)`, the value of `F(x^ω, y)` at a good point (equation (7.9)). -/
def Psi {p : ℕ} (cJ : Fin k → ZMod p) (σ : Bool) (I J : Finset (Fin k)) (y : BVec k) : ZMod p :=
  if σ then ∑ i ∈ I, cJ i * ((y i : ℕ) : ZMod p) + ∑ j ∈ J, cJ j * (1 - ((y j : ℕ) : ZMod p))
  else -(∑ i ∈ I, cJ i * (1 - ((y i : ℕ) : ZMod p))) - ∑ j ∈ J, cJ j * ((y j : ℕ) : ZMod p)

/-- `z` is good for `(h, σ)`: some `V` with `|V| ≤ v` has `F(x^ω, y) = Ψ_σ(ω, y)` for every
`h`-move inside `G' ∖ V` applicable at `x`. -/
def GoodPt {p : ℕ} (G' : Finset (Fin k)) (F : BVec k → BVec k → ZMod p) (cJ : Fin k → ZMod p)
    (h v : ℕ) (σ : Bool) (z : BVec k × BVec k) : Prop :=
  ∃ V : Finset (Fin k), V.card ≤ v ∧ ∀ I J, IsMove h I J → I ∪ J ⊆ G' \ V →
    Applicable I J z.1 → F (moveApply I J z.1) z.2 = Psi cJ σ I J z.2

/-- All four quarters of `G'` have at least `|G'|/8` elements. -/
def Typ (G' : Finset (Fin k)) (z : BVec k × BVec k) : Prop :=
  ∀ a b : Fin 2, G'.card ≤ 8 * (quarter G' z.1 z.2 a b).card

/-- `σ h γ`. -/
def sval {p : ℕ} (σ : Bool) (h : ℕ) (γ : ZMod p) : ZMod p :=
  if σ then (h : ZMod p) * γ else -((h : ZMod p) * γ)

/-- The bad pairs `(z', ω')`. -/
def BadPair {p : ℕ} (G' : Finset (Fin k)) (F : BVec k → BVec k → ZMod p) (cJ : Fin k → ZMod p)
    (h v : ℕ) (σ : Bool) (Vf : BVec k × BVec k → Finset (Fin k)) (z : BVec k × BVec k)
    (ω : Finset (Fin k) × Finset (Fin k)) : Prop :=
  ¬ (GoodPt G' F cJ h v σ z ∧ Typ G' z ∧ Disjoint (ω.1 ∪ ω.2) (Vf z))

/-- `β(z)`: the fraction of level-preserving moves at `z` whose image pair is bad. -/
noncomputable def beta (G' : Finset (Fin k)) (h : ℕ)
    (Bd : BVec k × BVec k → Finset (Fin k) × Finset (Fin k) → Prop) (z : BVec k × BVec k) : ℝ :=
  (((lpSet h G' z.1 z.2).filter fun ω => Bd (moveApply ω.1 ω.2 z.1, z.2) (ω.2, ω.1)).card : ℝ) /
    (lpSet h G' z.1 z.2).card

theorem beta_nonneg (G' : Finset (Fin k)) (h : ℕ)
    (Bd : BVec k × BVec k → Finset (Fin k) × Finset (Fin k) → Prop) (z : BVec k × BVec k) :
    0 ≤ beta G' h Bd z := by
  unfold beta
  positivity

theorem psi_lp_reverse {p h : ℕ} {G' : Finset (Fin k)} {x y : BVec k} {I J : Finset (Fin k)}
    (hω : (I, J) ∈ lpSet h G' x y) (cJ : Fin k → ZMod p) (σ : Bool) :
    Psi cJ σ J I y = if σ then ∑ j ∈ J, cJ j else -(∑ i ∈ I, cJ i) := by
  have hI := lp_yI hω
  have hJ := lp_yJ hω
  have a1 : ∑ i ∈ J, cJ i * ((y i : ℕ) : ZMod p) = ∑ j ∈ J, cJ j :=
    sum_congr rfl fun i hi => by rw [hJ i hi]; simp
  have a2 : ∑ j ∈ I, cJ j * (1 - ((y j : ℕ) : ZMod p)) = 0 :=
    sum_eq_zero fun j hj => by rw [hI j hj]; simp
  have a3 : ∑ i ∈ J, cJ i * (1 - ((y i : ℕ) : ZMod p)) = 0 :=
    sum_eq_zero fun i hi => by rw [hJ i hi]; simp
  have a4 : ∑ j ∈ I, cJ j * ((y j : ℕ) : ZMod p) = ∑ i ∈ I, cJ i :=
    sum_congr rfl fun j hj => by rw [hI j hj]; simp
  cases σ
  · simp only [Psi, Bool.false_eq_true, if_false, a3, a4]
    ring
  · simp only [Psi, if_true, a1, a2]
    ring

/-- The reverse identity (7.10). -/
theorem F_eq_of_good {p h : ℕ} {G' : Finset (Fin k)} {F : BVec k → BVec k → ZMod p}
    {cJ : Fin k → ZMod p} {σ : Bool} {z : BVec k × BVec k} {I J : Finset (Fin k)}
    (hω : (I, J) ∈ lpSet h G' z.1 z.2) {V : Finset (Fin k)}
    (hV : ∀ I' J', IsMove h I' J' → I' ∪ J' ⊆ G' \ V → Applicable I' J' (moveApply I J z.1) →
      F (moveApply I' J' (moveApply I J z.1)) z.2 = Psi cJ σ I' J' z.2)
    (hdisj : Disjoint (J ∪ I) V) :
    F z.1 z.2 = if σ then ∑ j ∈ J, cJ j else -(∑ i ∈ I, cJ i) := by
  have hrev := lp_reverse hω
  have h1 := hV J I (lp_isMove hrev) (subset_sdiff.mpr ⟨lp_subset hrev, hdisj⟩)
    (lp_applicable hrev)
  rw [lp_back hω, psi_lp_reverse hω] at h1
  exact h1

theorem typ_pos {G' : Finset (Fin k)} {z : BVec k × BVec k} (hz : Typ G' z) (hg : 1 ≤ G'.card)
    (a b : Fin 2) : 0 < (quarter G' z.1 z.2 a b).card := by
  have := hz a b
  omega

theorem typ_ge {G' : Finset (Fin k)} {z : BVec k × BVec k} (hz : Typ G' z) (a b : Fin 2) :
    (G'.card : ℝ) / 8 ≤ (quarter G' z.1 z.2 a b).card := by
  have : (G'.card : ℝ) ≤ 8 * (quarter G' z.1 z.2 a b).card := by exact_mod_cast hz a b
  linarith

theorem lp_card_pos {h : ℕ} {G' : Finset (Fin k)} {z : BVec k × BVec k} (hz : Typ G' z)
    (hgh : 8 * h ≤ G'.card) : 0 < (lpSet h G' z.1 z.2).card := by
  rw [card_lpSet]
  have h1 := hz 0 1
  have h2 := hz 1 1
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

section Main

variable {q p : ℕ} {G G' : Finset (Fin k)} {x₀ y₀ : BVec k} {b : ZMod q}
  {F : BVec k → BVec k → ZMod p} {cJ : Fin k → ZMod p} {h v : ℕ} {σ : Bool}
  {Vf : BVec k × BVec k → Finset (Fin k)}

/-- The involution bound: `∑_{z∈L} β(z) ≤ #{z ∈ L not good or not typical} + |L| · 16hv/|G'|`. -/
theorem sum_beta_le (hG' : G' ⊆ G) (hg : 1 ≤ G'.card)
    (hVf : ∀ z, GoodPt G' F cJ h v σ z → (Vf z).card ≤ v ∧ ∀ I J, IsMove h I J →
      I ∪ J ⊆ G' \ Vf z → Applicable I J z.1 → F (moveApply I J z.1) z.2 = Psi cJ σ I J z.2) :
    ∑ z ∈ levelSet q b G x₀ y₀, beta G' h (BadPair G' F cJ h v σ Vf) z ≤
      (((levelSet q b G x₀ y₀).filter fun z => ¬ (GoodPt G' F cJ h v σ z ∧ Typ G' z)).card : ℝ) +
        (levelSet q b G x₀ y₀).card * (16 * h * v / G'.card) := by
  set L := levelSet q b G x₀ y₀ with hL
  have hclosed : ∀ z ∈ L, ∀ ω ∈ lpSet h G' z.1 z.2, (moveApply ω.1 ω.2 z.1, z.2) ∈ L := by
    rintro ⟨x, y⟩ hz ⟨I, J⟩ hω
    exact lp_levelSet hG' hz hω
  unfold beta
  rw [sum_lp_invol L hclosed]
  have hgR : (0 : ℝ) < G'.card := by exact_mod_cast hg
  have hterm : ∀ z ∈ L, (((lpSet h G' z.1 z.2).filter fun ω =>
      BadPair G' F cJ h v σ Vf z ω).card : ℝ) / (lpSet h G' z.1 z.2).card ≤
      (if ¬ (GoodPt G' F cJ h v σ z ∧ Typ G' z) then 1 else 0) + 16 * h * v / G'.card := by
    intro z _
    have hc0 : (0 : ℝ) ≤ 16 * h * v / G'.card := by positivity
    by_cases hgt : GoodPt G' F cJ h v σ z ∧ Typ G' z
    · rw [if_neg (not_not.mpr hgt), zero_add]
      rcases Nat.eq_zero_or_pos (lpSet h G' z.1 z.2).card with h0 | hpos
      · rw [h0, Nat.cast_zero, div_zero]
        exact hc0
      have hpos' : (0 : ℝ) < (lpSet h G' z.1 z.2).card := by exact_mod_cast hpos
      rw [div_le_iff₀ hpos']
      have he : (lpSet h G' z.1 z.2).filter (fun ω => BadPair G' F cJ h v σ Vf z ω) =
          (lpSet h G' z.1 z.2).filter (fun ω => ¬ Disjoint (ω.1 ∪ ω.2) (Vf z)) := by
        refine filter_congr fun ω _ => ?_
        simp only [BadPair]
        tauto
      rw [he]
      have h01 := typ_pos hgt.2 hg 0 1
      have h11 := typ_pos hgt.2 hg 1 1
      refine (card_lp_meet_le G' z.1 z.2 (Vf z) h01 h11).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hpos'.le
      have hV : ((Vf z).card : ℝ) ≤ v := by exact_mod_cast (hVf z hgt.1).1
      have e1 := typ_ge hgt.2 0 1
      have e2 := typ_ge hgt.2 1 1
      have hq1 : (0 : ℝ) < (quarter G' z.1 z.2 0 1).card := by exact_mod_cast h01
      have hq2 : (0 : ℝ) < (quarter G' z.1 z.2 1 1).card := by exact_mod_cast h11
      have hhv : (0 : ℝ) ≤ h * (Vf z).card := by positivity
      have b1 : (h : ℝ) * (Vf z).card / (quarter G' z.1 z.2 0 1).card ≤ 8 * h * v / G'.card := by
        rw [div_le_div_iff₀ hq1 hgR]
        have : (h : ℝ) * (Vf z).card ≤ h * v := by gcongr
        nlinarith
      have b2 : (h : ℝ) * (Vf z).card / (quarter G' z.1 z.2 1 1).card ≤ 8 * h * v / G'.card := by
        rw [div_le_div_iff₀ hq2 hgR]
        have : (h : ℝ) * (Vf z).card ≤ h * v := by gcongr
        nlinarith
      calc _ ≤ (8 : ℝ) * h * v / G'.card + 8 * h * v / G'.card := add_le_add b1 b2
        _ = 16 * h * v / G'.card := by ring
    · rw [if_pos hgt]
      have h1 : (((lpSet h G' z.1 z.2).filter fun ω => BadPair G' F cJ h v σ Vf z ω).card : ℝ) /
          (lpSet h G' z.1 z.2).card ≤ 1 := by
        rcases Nat.eq_zero_or_pos (lpSet h G' z.1 z.2).card with h0 | hpos
        · rw [h0, Nat.cast_zero, div_zero]
          exact zero_le_one
        rw [div_le_one (by exact_mod_cast hpos)]
        exact_mod_cast card_filter_le _ _
      linarith
  calc _ ≤ ∑ z ∈ L, ((if ¬ (GoodPt G' F cJ h v σ z ∧ Typ G' z) then (1 : ℝ) else 0) +
        16 * h * v / G'.card) := sum_le_sum hterm
    _ = _ := by
        rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]

/-- Typical points with `F ≠ σhγ` have `β ≥ 1/2`. -/
theorem beta_ge_half (hg : 1 ≤ G'.card) (hgh : 8 * h ≤ G'.card)
    (hVf : ∀ z, GoodPt G' F cJ h v σ z → (Vf z).card ≤ v ∧ ∀ I J, IsMove h I J →
      I ∪ J ⊆ G' \ Vf z → Applicable I J z.1 → F (moveApply I J z.1) z.2 = Psi cJ σ I J z.2)
    (S₀ : Finset (Fin k)) (γ : ZMod p) (hγ : ∀ i ∈ G', i ∉ S₀ → cJ i = γ)
    (hS₀ : 16 * h * S₀.card ≤ G'.card) {z : BVec k × BVec k} (hz : Typ G' z)
    (hF : F z.1 z.2 ≠ sval σ h γ) :
    1 / 2 ≤ beta G' h (BadPair G' F cJ h v σ Vf) z := by
  set lp := lpSet h G' z.1 z.2 with hlp
  set rel : Finset (Fin k) × Finset (Fin k) → Finset (Fin k) :=
    fun ω => if σ then ω.2 else ω.1 with hrel
  have hpos := lp_card_pos hz hgh
  have hposR : (0 : ℝ) < lp.card := by exact_mod_cast hpos
  -- moves whose relevant part avoids `S₀` have a bad image pair
  have hsub : lp.filter (fun ω => Disjoint (rel ω) S₀) ⊆
      lp.filter (fun ω => BadPair G' F cJ h v σ Vf (moveApply ω.1 ω.2 z.1, z.2) (ω.2, ω.1)) := by
    rintro ⟨I, J⟩ hω
    rw [mem_filter] at hω ⊢
    refine ⟨hω.1, fun hgood => ?_⟩
    obtain ⟨hG, -, hdisj⟩ := hgood
    have hV := (hVf _ hG).2
    have h1 := F_eq_of_good hω.1 hV hdisj
    apply hF
    rw [h1]
    obtain ⟨hI, hIc, hJ, hJc⟩ := lp_props hω.1
    cases σ
    · simp only [hrel, Bool.false_eq_true, if_false] at hω
      simp only [sval, Bool.false_eq_true, if_false]
      rw [sum_congr rfl fun i hi => hγ i ((mem_quarter.mp (hI hi)).1)
        (disjoint_left.mp hω.2 hi), sum_const, hIc, nsmul_eq_mul]
    · simp only [hrel, if_true] at hω
      simp only [sval, if_true]
      rw [sum_congr rfl fun j hj => hγ j ((mem_quarter.mp (hJ hj)).1)
        (disjoint_left.mp hω.2 hj), sum_const, hJc, nsmul_eq_mul]
  -- few moves have the relevant part meeting `S₀`
  have hmeet : ((lp.filter fun ω => ¬ Disjoint (rel ω) S₀).card : ℝ) ≤ lp.card / 2 := by
    have hgR : (0 : ℝ) < G'.card := by exact_mod_cast hg
    have hS : (16 : ℝ) * h * S₀.card ≤ G'.card := by exact_mod_cast hS₀
    cases σ
    · simp only [hrel, Bool.false_eq_true, if_false]
      have h01 := typ_pos hz hg 0 1
      have hq : (0 : ℝ) < (quarter G' z.1 z.2 0 1).card := by exact_mod_cast h01
      refine (card_lp_meet1_le G' z.1 z.2 S₀ h01).trans ?_
      have e := typ_ge hz 0 1
      have : (h : ℝ) * S₀.card / (quarter G' z.1 z.2 0 1).card ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hq (by norm_num)]
        nlinarith
      nlinarith
    · simp only [hrel, if_true]
      have h11 := typ_pos hz hg 1 1
      have hq : (0 : ℝ) < (quarter G' z.1 z.2 1 1).card := by exact_mod_cast h11
      refine (card_lp_meet2_le G' z.1 z.2 S₀ h11).trans ?_
      have e := typ_ge hz 1 1
      have : (h : ℝ) * S₀.card / (quarter G' z.1 z.2 1 1).card ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hq (by norm_num)]
        nlinarith
      nlinarith
  have hsplit := card_filter_add_card_filter_not (s := lp) (fun ω => Disjoint (rel ω) S₀)
  have h1 : (lp.card : ℝ) / 2 ≤ (lp.filter fun ω => Disjoint (rel ω) S₀).card := by
    have : (lp.card : ℝ) = (lp.filter fun ω => Disjoint (rel ω) S₀).card +
        (lp.filter fun ω => ¬ Disjoint (rel ω) S₀).card := by exact_mod_cast hsplit.symm
    linarith
  have h2 := card_le_card hsub
  unfold beta
  rw [← hlp, le_div_iff₀ hposR]
  have : ((lp.filter fun ω => Disjoint (rel ω) S₀).card : ℝ) ≤
      (lp.filter fun ω => BadPair G' F cJ h v σ Vf (moveApply ω.1 ω.2 z.1, z.2)
        (ω.2, ω.1)).card := by exact_mod_cast h2
  linarith

/-- (7.11): typical points of `L` with `F ≠ σhγ` number at most `2∑β`. -/
theorem card_Fne_le (hG' : G' ⊆ G) (hg : 1 ≤ G'.card) (hgh : 8 * h ≤ G'.card)
    (hVf : ∀ z, GoodPt G' F cJ h v σ z → (Vf z).card ≤ v ∧ ∀ I J, IsMove h I J →
      I ∪ J ⊆ G' \ Vf z → Applicable I J z.1 → F (moveApply I J z.1) z.2 = Psi cJ σ I J z.2)
    (S₀ : Finset (Fin k)) (γ : ZMod p) (hγ : ∀ i ∈ G', i ∉ S₀ → cJ i = γ)
    (hS₀ : 16 * h * S₀.card ≤ G'.card) :
    (((levelSet q b G x₀ y₀).filter fun z => Typ G' z ∧ F z.1 z.2 ≠ sval σ h γ).card : ℝ) ≤
      2 * ((((levelSet q b G x₀ y₀).filter fun z =>
          ¬ (GoodPt G' F cJ h v σ z ∧ Typ G' z)).card : ℝ) +
        (levelSet q b G x₀ y₀).card * (16 * h * v / G'.card)) := by
  set L := levelSet q b G x₀ y₀
  have hA := sum_beta_le (q := q) (b := b) (x₀ := x₀) (y₀ := y₀) hG' hg hVf
  have h1 : (((L.filter fun z => Typ G' z ∧ F z.1 z.2 ≠ sval σ h γ).card : ℝ)) * (1 / 2) ≤
      ∑ z ∈ L, beta G' h (BadPair G' F cJ h v σ Vf) z := by
    calc (((L.filter fun z => Typ G' z ∧ F z.1 z.2 ≠ sval σ h γ).card : ℝ)) * (1 / 2)
        = ∑ _z ∈ L.filter (fun z => Typ G' z ∧ F z.1 z.2 ≠ sval σ h γ), (1 / 2 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ L.filter (fun z => Typ G' z ∧ F z.1 z.2 ≠ sval σ h γ),
            beta G' h (BadPair G' F cJ h v σ Vf) z := by
          refine sum_le_sum fun z hz => ?_
          rw [mem_filter] at hz
          exact beta_ge_half hg hgh hVf S₀ γ hγ hS₀ hz.2.1 hz.2.2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ =>
          beta_nonneg _ _ _ z
  linarith

/-- For `h = 1`, `σ = +`: at a typical point, `#{j ∈ Q₁₁ : c_j ≠ F(z)} ≤ β(z) n₁₁`. -/
theorem card_badj_le (hg : 8 ≤ G'.card)
    (hVf : ∀ z, GoodPt G' F cJ 1 v true z → (Vf z).card ≤ v ∧ ∀ I J, IsMove 1 I J →
      I ∪ J ⊆ G' \ Vf z → Applicable I J z.1 → F (moveApply I J z.1) z.2 = Psi cJ true I J z.2)
    {z : BVec k × BVec k} (hz : Typ G' z) :
    (((quarter G' z.1 z.2 1 1).filter fun j => cJ j ≠ F z.1 z.2).card : ℝ) ≤
      beta G' 1 (BadPair G' F cJ 1 v true Vf) z * (quarter G' z.1 z.2 1 1).card := by
  set A := quarter G' z.1 z.2 0 1
  set B := quarter G' z.1 z.2 1 1
  set D := B.filter fun j => cJ j ≠ F z.1 z.2
  have hsub : A.powersetCard 1 ×ˢ D.powersetCard 1 ⊆ (lpSet 1 G' z.1 z.2).filter
      (fun ω => BadPair G' F cJ 1 v true Vf (moveApply ω.1 ω.2 z.1, z.2) (ω.2, ω.1)) := by
    rintro ⟨I, J⟩ hω
    simp only [mem_product, mem_powersetCard] at hω
    have hω' : (I, J) ∈ lpSet 1 G' z.1 z.2 := by
      simp only [lpSet, mem_product, mem_powersetCard]
      exact ⟨hω.1, hω.2.1.trans (filter_subset _ _), hω.2.2⟩
    rw [mem_filter]
    refine ⟨hω', fun hgood => ?_⟩
    obtain ⟨hG, -, hdisj⟩ := hgood
    have h1 := F_eq_of_good hω' (hVf _ hG).2 hdisj
    simp only [if_true] at h1
    obtain ⟨j, hj⟩ := card_eq_one.mp hω.2.2
    rw [hj, sum_singleton] at h1
    have hjD : j ∈ D := hω.2.1 (by rw [hj]; exact mem_singleton_self j)
    exact (mem_filter.mp hjD).2 h1.symm
  have hc := card_le_card hsub
  rw [card_product, card_powersetCard, card_powersetCard, Nat.choose_one_right,
    Nat.choose_one_right] at hc
  have hpos := lp_card_pos (h := 1) hz (by omega)
  have hlp : (lpSet 1 G' z.1 z.2).card = A.card * B.card := by
    rw [card_lpSet, Nat.choose_one_right, Nat.choose_one_right]
  have hA : (0 : ℝ) < A.card := by exact_mod_cast typ_pos hz (by omega) 0 1
  unfold beta
  rw [hlp]
  push_cast
  have hc' : (A.card : ℝ) * D.card ≤ ((lpSet 1 G' z.1 z.2).filter fun ω =>
      BadPair G' F cJ 1 v true Vf (moveApply ω.1 ω.2 z.1, z.2) (ω.2, ω.1)).card := by
    exact_mod_cast hc
  rcases Nat.eq_zero_or_pos B.card with hB | hB
  · have hD0 : D.card = 0 := by
      have h1 : D.card ≤ B.card := card_le_card (filter_subset _ _)
      rw [hB] at h1
      exact Nat.le_zero.mp h1
    rw [hD0, hB]
    simp
  have hBr : (0 : ℝ) < B.card := by exact_mod_cast hB
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

end Main

end JuntaStep

end EpRigidity
