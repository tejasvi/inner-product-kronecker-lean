import EpRigidity.Proofs.V6.WPNetBounds
import Mathlib.SetTheory.Cardinal.Finite
import EpRigidity.Proofs.V6.WPLevels

/-!
# The value of the network of a circuit-CSP

Let `σ(Φ) ≥ 1` and `g ≥ 2`, so that every constraint is placed. A choice of settings `z = (z_a)_a`
of `𝒩_g(Φ)` is the same as a bit `Z(o)` for every occurrence `o` (`settingsEquiv`). The term of `z`
in the value is `1` if every constraint is satisfied by the bits at its occurrences and the two bits
of every test agree, and `0` otherwise: a test inside a cluster is checked by `W_a`, a test between
clusters `a < b` by `Ψ_{a,b}`. The tests of a variable join its consecutive occurrences, so all
tests agree exactly when `Z` is constant on the occurrences of every variable (`testsOK_iff`), that
is, `Z(o) = y(var(o))`; then `Z` satisfies the constraints exactly when `y` satisfies `Φ`. The
assignments `y` of the variables that occur in no constraint are free, which gives `#Φ = 2^{n'} Z`.

* `wp_lem_network_holds`: the statement `wp_lem_network`.
* `wp_anet_correct_holds`: the statement `wp_anet_correct`.
-/

open Finset

namespace EpRigidity

namespace WP

namespace CircuitCSP

variable (Φ : CircuitCSP)

/-- Every constraint is satisfied by the bits at its occurrences. -/
abbrev ConsOK (Z : Φ.Occ → Bool) : Prop :=
  ∀ j : Fin Φ.numCons, (Φ.con j).table (fun k => Z ⟨j, k⟩) = true

/-- The two bits of every test agree. -/
abbrev TestsOK (Z : Φ.Occ → Bool) : Prop :=
  ∀ o o' : Φ.Occ, Φ.IsTest o o' → Z o = Z o'

/-! ### Tests join the occurrences of a variable -/

theorem occLT_iff_key (o o' : Φ.Occ) :
    Φ.OccLT o o' ↔ toLex ((o.1 : ℕ), (o.2 : ℕ)) < toLex ((o'.1 : ℕ), (o'.2 : ℕ)) := by
  rw [Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨congrArg Fin.val h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Fin.ext h1, h2⟩

theorem testsOK_iff (Z : Φ.Occ → Bool) :
    Φ.TestsOK Z ↔ ∀ o o' : Φ.Occ, Φ.occVar o = Φ.occVar o' → Z o = Z o' := by
  constructor
  · intro hA
    let key : Φ.Occ → ℕ ×ₗ ℕ := fun o => toLex ((o.1 : ℕ), (o.2 : ℕ))
    have main : ∀ o', ∀ o, Φ.occVar o = Φ.occVar o' → Φ.OccLT o o' → Z o = Z o' := by
      intro o'
      induction o' using (InvImage.wf key wellFounded_lt).induction with
      | _ o' ih =>
        intro o hv hlt
        have hP : (univ.filter fun o'' : Φ.Occ =>
            Φ.occVar o'' = Φ.occVar o' ∧ Φ.OccLT o'' o').Nonempty :=
          ⟨o, mem_filter.2 ⟨mem_univ _, hv, hlt⟩⟩
        obtain ⟨o₁, ho₁, hmax⟩ := exists_max_image _ key hP
        simp only [mem_filter, mem_univ, true_and] at ho₁
        have htest : Φ.IsTest o₁ o' := by
          refine ⟨ho₁.1, ho₁.2, fun o'' hv'' h => ?_⟩
          have hm := hmax o'' (mem_filter.2 ⟨mem_univ _, hv''.trans ho₁.1, h.2⟩)
          exact absurd hm (not_le.2 ((Φ.occLT_iff_key _ _).1 h.1))
        rw [← hA o₁ o' htest]
        by_cases he : o = o₁
        · rw [he]
        · have hle := hmax o (mem_filter.2 ⟨mem_univ _, hv, hlt⟩)
          have hlt' : Φ.OccLT o o₁ := by
            rcases Φ.occLT_total he with h | h
            · exact h
            · exact absurd hle (not_le.2 ((Φ.occLT_iff_key _ _).1 h))
          exact ih o₁ ((Φ.occLT_iff_key _ _).1 ho₁.2) o (hv.trans ho₁.1.symm) hlt'
    intro o o' hv
    by_cases he : o = o'
    · rw [he]
    · rcases Φ.occLT_total he with h | h
      · exact main o' o hv h
      · exact (main o o' hv.symm h).symm
  · intro h o o' ht
    exact h o o' ht.1

/-! ### Settings and bits -/

section Value

variable {g : ℕ} (hpl : ∀ j, Φ.clusterOf g j < g)

/-- The bit of the occurrence `o` in a choice of settings `z`. -/
noncomputable def readBit (z : ∀ a : Fin g, Fin ((Φ.netOf g).slen a) → Bool) (o : Φ.Occ) :
    Bool :=
  z ⟨Φ.clusterOf g o.1, hpl o.1⟩ (Φ.clusterEnum g (Φ.clusterOf g o.1) ⟨o, rfl⟩)

omit hpl in
theorem enum_transport (z : ∀ a : Fin g, Fin ((Φ.netOf g).slen a) → Bool) (a a' : Fin g)
    (o : Φ.Occ) (h : Φ.clusterOf g o.1 = a) (h' : Φ.clusterOf g o.1 = a') :
    z a (Φ.clusterEnum g a ⟨o, h⟩) = z a' (Φ.clusterEnum g a' ⟨o, h'⟩) := by
  obtain rfl : a = a' := Fin.ext (h.symm.trans h')
  rfl

theorem bitAt_eq (z : ∀ a : Fin g, Fin ((Φ.netOf g).slen a) → Bool) (a : Fin g) (o : Φ.Occ)
    (h : Φ.clusterOf g o.1 = a) : Φ.bitAt g a (z a) o = Φ.readBit hpl z o := by
  unfold bitAt readBit
  rw [dite_eq_left h]
  exact Φ.enum_transport z a _ o h rfl

/-- Settings of all nodes are bits at all occurrences. -/
noncomputable def settingsEquiv :
    (∀ a : Fin g, Fin ((Φ.netOf g).slen a) → Bool) ≃ (Φ.Occ → Bool) where
  toFun z := Φ.readBit hpl z
  invFun Z a i := Z ((Φ.clusterEnum g a).symm i).1
  left_inv z := by
    funext a i
    have h := ((Φ.clusterEnum g a).symm i).2
    show Φ.readBit hpl z ((Φ.clusterEnum g a).symm i).1 = z a i
    unfold readBit
    rw [Φ.enum_transport z _ a _ rfl h, Subtype.coe_eta]
    exact congrArg (z a) ((Φ.clusterEnum g a).apply_symm_apply i)
  right_inv Z := by
    funext o
    show Z ((Φ.clusterEnum g _).symm (Φ.clusterEnum g (Φ.clusterOf g o.1) ⟨o, rfl⟩)).1 = Z o
    rw [Equiv.symm_apply_apply]

omit hpl in
theorem netOf_W (a : Fin g) (za : Fin ((Φ.netOf g).slen a) → Bool) :
    (Φ.netOf g).W a za =
      if (∀ j : Fin Φ.numCons, Φ.clusterOf g j = a →
            (Φ.con j).table (fun k => Φ.bitAt g a za ⟨j, k⟩) = true) ∧
          (∀ o o' : Φ.Occ, Φ.IsTest o o' → Φ.clusterOf g o.1 = a → Φ.clusterOf g o'.1 = a →
            Φ.bitAt g a za o = Φ.bitAt g a za o')
      then 1 else 0 :=
  rfl

omit hpl in
theorem netOf_Ψ (a b : Fin g) (za : Fin ((Φ.netOf g).slen a) → Bool)
    (zb : Fin ((Φ.netOf g).slen b) → Bool) :
    (Φ.netOf g).Ψ a b za zb = if Φ.restr g a b za = Φ.restr' g a b zb then 1 else 0 :=
  rfl

theorem W_eq_one (z : ∀ a : Fin g, Fin ((Φ.netOf g).slen a) → Bool) (a : Fin g)
    (hC : Φ.ConsOK (Φ.readBit hpl z)) (hA : Φ.TestsOK (Φ.readBit hpl z)) :
    (Φ.netOf g).W a (z a) = 1 := by
  rw [netOf_W]
  refine ite_eq_left ⟨fun j hj => ?_, fun o o' ht ho ho' => ?_⟩
  · have hfun : (fun k => Φ.bitAt g a (z a) ⟨j, k⟩) = fun k => Φ.readBit hpl z ⟨j, k⟩ :=
      funext fun k => Φ.bitAt_eq hpl z a ⟨j, k⟩ hj
    rw [hfun]; exact hC j
  · rw [Φ.bitAt_eq hpl z a o ho, Φ.bitAt_eq hpl z a o' ho']
    exact hA o o' ht

/-- The occurrences of a test between clusters `a ≠ b`, in clusters `a` and `b`. -/
theorem endIn_cases {a b : ℕ} (hab : a ≠ b) (t : Φ.Occ × Φ.Occ)
    (h : (Φ.clusterOf g t.1.1 = a ∧ Φ.clusterOf g t.2.1 = b) ∨
      (Φ.clusterOf g t.1.1 = b ∧ Φ.clusterOf g t.2.1 = a)) :
    Φ.clusterOf g (Φ.endIn g a t).1 = a ∧ Φ.clusterOf g (Φ.endIn g b t).1 = b ∧
      ((Φ.endIn g a t = t.1 ∧ Φ.endIn g b t = t.2) ∨
        (Φ.endIn g a t = t.2 ∧ Φ.endIn g b t = t.1)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ea : Φ.endIn g a t = t.1 := by unfold endIn; rw [ite_eq_left h1]
    have eb : Φ.endIn g b t = t.2 := by unfold endIn; rw [ite_eq_right (by omega)]
    rw [ea, eb]
    exact ⟨h1, h2, Or.inl ⟨rfl, rfl⟩⟩
  · have ea : Φ.endIn g a t = t.2 := by unfold endIn; rw [ite_eq_right (by omega)]
    have eb : Φ.endIn g b t = t.1 := by unfold endIn; rw [ite_eq_left h1]
    rw [ea, eb]
    exact ⟨h2, h1, Or.inr ⟨rfl, rfl⟩⟩

theorem restr_eq (z : ∀ a : Fin g, Fin ((Φ.netOf g).slen a) → Bool) (a b : Fin g) (hab : a < b)
    (s : Fin (Fintype.card (Φ.Cross g a b))) :
    (Φ.restr g a b (z a) s = Φ.restr' g a b (z b) s) ↔
      Φ.readBit hpl z (Φ.crossEnum g a b s).1.1 = Φ.readBit hpl z (Φ.crossEnum g a b s).1.2 := by
  have hne : (a : ℕ) ≠ b := Fin.val_ne_of_ne (ne_of_lt hab)
  obtain ⟨h1, h2, h3⟩ := Φ.endIn_cases hne _ (Φ.crossEnum g a b s).2.2
  unfold restr restr'
  rw [Φ.bitAt_eq hpl z a _ h1, Φ.bitAt_eq hpl z b _ h2]
  rcases h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2]; exact eq_comm

theorem Ψ_eq_one (z : ∀ a : Fin g, Fin ((Φ.netOf g).slen a) → Bool) (a b : Fin g) (hab : a < b)
    (hA : Φ.TestsOK (Φ.readBit hpl z)) : (Φ.netOf g).Ψ a b (z a) (z b) = 1 := by
  rw [netOf_Ψ]
  refine ite_eq_left (funext fun s => (Φ.restr_eq hpl z a b hab s).2 ?_)
  exact hA _ _ (Φ.crossEnum g a b s).2.1

theorem summand_eq (z : ∀ a : Fin g, Fin ((Φ.netOf g).slen a) → Bool) :
    (∏ a, (Φ.netOf g).W a (z a)) * ∏ p ∈ pairsLT g, (Φ.netOf g).Ψ p.1 p.2 (z p.1) (z p.2) =
      if Φ.ConsOK (Φ.readBit hpl z) ∧ Φ.TestsOK (Φ.readBit hpl z) then 1 else 0 := by
  by_cases hgood : Φ.ConsOK (Φ.readBit hpl z) ∧ Φ.TestsOK (Φ.readBit hpl z)
  · have h1 : ∏ a, (Φ.netOf g).W a (z a) = 1 :=
      prod_eq_one fun a _ => Φ.W_eq_one hpl z a hgood.1 hgood.2
    have h2 : ∏ p ∈ pairsLT g, (Φ.netOf g).Ψ p.1 p.2 (z p.1) (z p.2) = 1 :=
      prod_eq_one fun (p : Fin g × Fin g) hp =>
        Φ.Ψ_eq_one hpl z p.1 p.2 (by simp only [pairsLT, mem_filter] at hp; exact hp.2) hgood.2
    rw [ite_eq_left hgood, h1, h2, one_mul]
  · rw [ite_eq_right hgood]
    rcases not_and_or.1 hgood with hC | hA
    · obtain ⟨j, hj⟩ := not_forall.1 hC
      have hW : (Φ.netOf g).W ⟨Φ.clusterOf g j, hpl j⟩ (z _) = 0 := by
        rw [netOf_W]
        refine ite_eq_right fun hc => hj ?_
        have hfun : (fun k => Φ.bitAt g (Φ.clusterOf g j) (z ⟨Φ.clusterOf g j, hpl j⟩) ⟨j, k⟩) =
            fun k => Φ.readBit hpl z ⟨j, k⟩ :=
          funext fun k => Φ.bitAt_eq hpl z ⟨Φ.clusterOf g j, hpl j⟩ ⟨j, k⟩ rfl
        have := hc.1 j rfl
        rw [hfun] at this
        exact this
      rw [prod_eq_zero (f := fun a => (Φ.netOf g).W a (z a)) (mem_univ _) hW, zero_mul]
    · obtain ⟨o, o', ht, hne⟩ : ∃ o o', Φ.IsTest o o' ∧
          Φ.readBit hpl z o ≠ Φ.readBit hpl z o' := by
        by_contra hcon
        exact hA fun o o' ht => by_contra fun hne => hcon ⟨o, o', ht, hne⟩
      by_cases hcl : Φ.clusterOf g o.1 = Φ.clusterOf g o'.1
      · have hW : (Φ.netOf g).W ⟨Φ.clusterOf g o.1, hpl o.1⟩ (z _) = 0 := by
          rw [netOf_W]
          refine ite_eq_right fun hc => hne ?_
          have := hc.2 o o' ht rfl hcl.symm
          rwa [Φ.bitAt_eq hpl z _ o rfl, Φ.bitAt_eq hpl z _ o' hcl.symm] at this
        rw [prod_eq_zero (f := fun a => (Φ.netOf g).W a (z a)) (mem_univ _) hW, zero_mul]
      · let a : Fin g := ⟨Φ.clusterOf g o.1, hpl o.1⟩
        let b : Fin g := ⟨Φ.clusterOf g o'.1, hpl o'.1⟩
        rcases lt_or_gt_of_ne hcl with hlt | hgt
        · have hab : a < b := hlt
          have hΨ : (Φ.netOf g).Ψ a b (z a) (z b) = 0 := by
            rw [netOf_Ψ]
            refine ite_eq_right fun heq => hne ?_
            let s := (Φ.crossEnum g a b).symm ⟨(o, o'), ht, Or.inl ⟨rfl, rfl⟩⟩
            have := (Φ.restr_eq hpl z a b hab s).1 (congrFun heq s)
            simpa [s] using this
          have hmem : (a, b) ∈ pairsLT g := by
            simp only [pairsLT, mem_filter, mem_univ, true_and]; exact hab
          rw [prod_eq_zero (s := pairsLT g)
            (f := fun p : Fin g × Fin g => (Φ.netOf g).Ψ p.1 p.2 (z p.1) (z p.2)) hmem hΨ,
            mul_zero]
        · have hba : b < a := hgt
          have hΨ : (Φ.netOf g).Ψ b a (z b) (z a) = 0 := by
            rw [netOf_Ψ]
            refine ite_eq_right fun heq => hne ?_
            let s := (Φ.crossEnum g b a).symm ⟨(o, o'), ht, Or.inr ⟨rfl, rfl⟩⟩
            have := (Φ.restr_eq hpl z b a hba s).1 (congrFun heq s)
            simpa [s] using this
          have hmem : (b, a) ∈ pairsLT g := by
            simp only [pairsLT, mem_filter, mem_univ, true_and]; exact hba
          rw [prod_eq_zero (s := pairsLT g)
            (f := fun p : Fin g × Fin g => (Φ.netOf g).Ψ p.1 p.2 (z p.1) (z p.2)) hmem hΨ,
            mul_zero]

include hpl in
theorem value_eq :
    (Φ.netOf g).value = ((univ.filter fun Z : Φ.Occ → Bool => Φ.ConsOK Z ∧ Φ.TestsOK Z).card :
      ℤ) := by
  unfold Network.value
  have hS : Fintype.piFinset (Φ.netOf g).S = univ := Fintype.piFinset_univ
  rw [hS, sum_congr rfl fun z _ => Φ.summand_eq hpl z, ← sum_boole]
  exact Fintype.sum_equiv (Φ.settingsEquiv hpl) _ _ (fun z => rfl)

end Value

/-! ### Satisfying assignments -/

theorem sat_iff (y : Fin Φ.n → Bool) : Φ.Sat y ↔ Φ.ConsOK fun o => y (Φ.occVar o) := by
  constructor
  · intro h j
    exact h _ (List.get_mem _ _)
  · intro h c hc
    obtain ⟨j, rfl⟩ := List.get_of_mem hc
    exact h j

/-- An assignment from bits at the occurrences and values of the free variables. -/
noncomputable def extend (Z : Φ.Occ → Bool) (f : {v : Fin Φ.n // ∀ o, Φ.occVar o ≠ v} → Bool)
    (v : Fin Φ.n) : Bool :=
  if h : ∃ o, Φ.occVar o = v then Z h.choose else f ⟨v, fun o ho => h ⟨o, ho⟩⟩

theorem extend_occVar {Z : Φ.Occ → Bool} (hZ : Φ.TestsOK Z)
    (f : {v : Fin Φ.n // ∀ o, Φ.occVar o ≠ v} → Bool) (o : Φ.Occ) :
    Φ.extend Z f (Φ.occVar o) = Z o := by
  have h : ∃ o', Φ.occVar o' = Φ.occVar o := ⟨o, rfl⟩
  unfold extend
  rw [dite_eq_left h]
  exact (Φ.testsOK_iff Z).1 hZ _ _ h.choose_spec

/-- Satisfying assignments are the bits at the occurrences that pass, with free values on the
variables that occur in no constraint. -/
noncomputable def satEquiv :
    {y : Fin Φ.n → Bool // Φ.Sat y} ≃
      {Z : Φ.Occ → Bool // Φ.ConsOK Z ∧ Φ.TestsOK Z} ×
        ({v : Fin Φ.n // ∀ o, Φ.occVar o ≠ v} → Bool) where
  toFun y := (⟨fun o => y.1 (Φ.occVar o), (Φ.sat_iff y.1).1 y.2,
      (Φ.testsOK_iff _).2 fun o o' h => by simp only [h]⟩, fun v => y.1 v.1)
  invFun p := ⟨Φ.extend p.1.1 p.2, by
    rw [sat_iff]
    have hfun : (fun o => Φ.extend p.1.1 p.2 (Φ.occVar o)) = p.1.1 :=
      funext fun o => Φ.extend_occVar p.1.2.2 p.2 o
    rw [hfun]; exact p.1.2.1⟩
  left_inv y := by
    apply Subtype.ext
    funext v
    show Φ.extend (fun o => y.1 (Φ.occVar o)) (fun v => y.1 v.1) v = y.1 v
    unfold extend
    by_cases h : ∃ o, Φ.occVar o = v
    · rw [dite_eq_left h]
      exact congrArg y.1 h.choose_spec
    · rw [dite_eq_right h]
  right_inv p := by
    rcases p with ⟨⟨Z, hZ⟩, f⟩
    refine Prod.ext (Subtype.ext (funext fun o => Φ.extend_occVar hZ.2 f o)) (funext fun v => ?_)
    show Φ.extend Z f v.1 = f v
    unfold extend
    have h : ¬ ∃ o, Φ.occVar o = v.1 := fun ⟨o, ho⟩ => v.2 o ho
    rw [dite_eq_right h]

theorem numSat_eq :
    Φ.numSat = (univ.filter fun Z : Φ.Occ → Bool => Φ.ConsOK Z ∧ Φ.TestsOK Z).card *
      2 ^ Φ.numFree := by
  unfold numSat numFree
  rw [Nat.card_congr Φ.satEquiv, Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun Z => Z ∈ univ.filter fun Z : Φ.Occ → Bool => Φ.ConsOK Z ∧ Φ.TestsOK Z)
    fun Z => by simp), Nat.card_eq_finsetCard]

end CircuitCSP

/-- **Lemma 8.11**, its combinatorial claims. -/
theorem wp_lem_network_holds : wp_lem_network := by
  intro Φ g hσ hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := Φ.netOf_bounds hσ hg
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [Φ.numSat_eq, Φ.value_eq h1]
  push_cast
  ring

/-- **Correctness of the network algorithm.** -/
theorem wp_anet_correct_holds : wp_anet_correct := by
  intro x₀ M C₁ Aτ k hx₀ hAτ h8 hτ hA ℓ Φ hσ
  have hK : 2 ≤ netG (levelK x₀ ℓ) := by
    have : 1 ≤ levelK x₀ ℓ := by
      rw [levelK_eq]; exact Nat.one_le_two_pow
    have : 1 ≤ levelK x₀ ℓ ^ 8 := Nat.one_le_pow _ _ this
    unfold netG; omega
  obtain ⟨hpl, -, hpar, -, -⟩ := Φ.netOf_bounds hσ hK
  have hnet : M.IsNet (Φ.netOf (netG (levelK x₀ ℓ))) (netP (netG (levelK x₀ ℓ)) Φ.sigma Φ.maxArity)
      1 (Aτ * M.len Φ) :=
    ⟨hpar, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := M.len_pos Φ; omega)),
      hτ _ Φ hK hσ⟩
  have hout := (h8 ℓ _ _ 1 (Aτ * M.len Φ) _ hnet le_rfl).2
  rw [(hA ℓ Φ hσ).2, hout]
  have hv := (wp_lem_network_holds Φ _ hσ hK).2.2.2.2.2
  rw [hv]

end WP

end EpRigidity
