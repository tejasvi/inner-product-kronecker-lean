import EpRigidity.Statements.V2

/-!
# Corollary 3.6 (`M_cor_cc0`) from Theorem M

Reducing the weights of a `MOD_{m'}` gate `[⟨u,x⟩ + ⟨v,y⟩ mod m' ∈ B]` into `{0, …, m'-1}` does not
change the gate, which is then the `SYM_{m'-1}` gate `G(⟨u',x⟩ + ⟨v',y⟩)` with
`G(z) = [z mod m' ∈ B]`.  Theorem M with `w = m' - 1` (`c = (2m'-1)^D`) applies.
-/

namespace EpRigidity

theorem modTop_congr (m : ℕ) (A : Set (ZMod m)) {s : ℕ} (a : Fin s → ℤ) {P Q : Fin s → Prop}
    (h : ∀ j, P j ↔ Q j) : modTop m A a P ↔ modTop m A a Q := by
  have : P = Q := funext fun j => propext (h j)
  subst this
  rfl

theorem emod_abs_le (z : ℤ) (m' : ℕ) (hm' : 2 ≤ m') : |z % (m' : ℤ)| ≤ ((m' - 1 : ℕ) : ℤ) := by
  have hpos : (0 : ℤ) < m' := by exact_mod_cast (show 0 < m' by omega)
  have h0 : 0 ≤ z % (m' : ℤ) := Int.emod_nonneg z hpos.ne'
  have h1 : z % (m' : ℤ) < m' := Int.emod_lt_of_pos z hpos
  rw [abs_of_nonneg h0, Nat.cast_sub (by omega : 1 ≤ m'), Nat.cast_one]
  omega

/-- A `MOD_{m'}` gate as a `SYM_{m'-1}` gate. -/
noncomputable def modGateAsSym (m' : ℕ) (hm' : 2 ≤ m') {k : ℕ} (u v : Fin k → ℤ)
    (B : Set (ZMod m')) : SymGate k (m' - 1) := by
  classical
  exact
    { u := fun i => u i % (m' : ℤ)
      v := fun i => v i % (m' : ℤ)
      G := fun z => decide (((z : ℤ) : ZMod m') ∈ B)
      hu := fun i => emod_abs_le (u i) m' hm'
      hv := fun i => emod_abs_le (v i) m' hm' }

theorem linZ_emod_cast (m' : ℕ) {k : ℕ} (u v : Fin k → ℤ) (x y : BVec k) :
    ((linZ (fun i => u i % (m' : ℤ)) (fun i => v i % (m' : ℤ)) x y : ℤ) : ZMod m') =
      ((linZ u v x y : ℤ) : ZMod m') := by
  unfold linZ
  push_cast
  simp only [ZMod.intCast_mod]

theorem modGateAsSym_fires (m' : ℕ) (hm' : 2 ≤ m') {k : ℕ} (u v : Fin k → ℤ)
    (B : Set (ZMod m')) (x y : BVec k) :
    (modGateAsSym m' hm' u v B).fires x y ↔ modGateFires m' u v B x y := by
  classical
  unfold SymGate.fires modGateAsSym modGateFires
  simp only [decide_eq_true_eq]
  rw [linZ_emod_cast]

/-- **Corollary 3.6 from Theorem M.** -/
theorem M_cor_cc0_of (hM : M_thm) : M_cor_cc0 := by
  intro q m m' hq hm hcop hm'
  obtain ⟨k₁, hk₁⟩ := hM q m (m' - 1) hq hm hcop (by omega)
  refine ⟨k₁, fun k s hk hcomp => ?_⟩
  have hc : 2 * (m' - 1) + 1 = 2 * m' - 1 := by omega
  rw [← hc]
  apply hk₁ k s hk
  obtain ⟨a, A, u, v, B, hA, hf⟩ := hcomp
  refine ⟨a, A, fun j => modGateAsSym m' hm' (u j) (v j) (B j), hA, ?_⟩
  have hfire : ∀ x y : BVec k,
      modTop m A a (fun j => (modGateAsSym m' hm' (u j) (v j) (B j)).fires x y) ↔
        modTop m A a (fun j => modGateFires m' (u j) (v j) (B j) x y) :=
    fun x y => modTop_congr m A a fun j => modGateAsSym_fires m' hm' (u j) (v j) (B j) x y
  rcases hf with hf | hf
  · exact Or.inl fun x y => (hfire x y).trans (hf x y)
  · exact Or.inr fun x y => (hfire x y).trans (hf x y)

end EpRigidity
