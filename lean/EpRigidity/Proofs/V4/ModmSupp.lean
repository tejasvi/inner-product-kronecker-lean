import EpRigidity.Proofs.V4.RampsRF
import EpRigidity.Proofs.V3.DTSwap
import EpRigidity.Statements.S7Modm

/-!
# Proposition 7.77 and Lemma 7.78 (swap answers modulo `m`)

The swap `x^{ij}` (`i ∈ x̄`, `j ∈ x`) has `⟨x^{ij}, y⟩ = ⟨x, y⟩ + y_i − y_j`; we write `ℓ` for the level
`⟨x, y⟩ mod q`.

* **Proposition 7.77** (convention `(≡)`, `m ≥ 3`): the swap answers `IP_q(x^{ij}, y)` are the zero
  pattern of a matrix `α(y_i) + β(y_j)` over `ℤ_m`. The zero set of `(y_i, y_j) ↦ ℓ + y_i − y_j` is
  `{(0,1)}` if `ℓ = 1`, `{(1,0)}` if `ℓ = −1` (`q ≥ 3`), the diagonal if `ℓ = 0`, the off-diagonal if
  `q = 2` and `ℓ = 1`, and empty otherwise; explicit `α, β` with values in `{0, ±1, 2}` realize these
  patterns because `m ≥ 3`.
* **Lemma 7.78**: for any `Ξ` with `[Ξ ≢ 0] = IP_q` at a level-one input and its swaps (`q ≥ 3`),
  `Ξ(x, y) = 0` and the swap differences are nonzero exactly where `y_i = 0`, `y_j = 1`; after the
  flip `y' = y ⊕ e_i` (`i ∈ x̄`), the row differences `Ξ(x^{ij}, y') − Ξ(x^{ij}, y)` are nonzero
  exactly where `y_j = 1`.
-/

open Finset

namespace EpRigidity

namespace TP

variable {k : ℕ}

/-- The level of a swap, in `ℤ_q`. -/
theorem IPq_bswap_iff_zmod {q : ℕ} {x y : BVec k} {i j : Fin k} (hi : x i = 0) (hj : x j = 1) :
    IPq q (bswap x i j) y ↔
      ((ip x y : ℕ) : ZMod q) + ((y i : ℕ) : ZMod q) - ((y j : ℕ) : ZMod q) = 0 := by
  have h := DT.ip_bswap (y := y) hi hj
  have hc : ((ip (bswap x i j) y : ℕ) : ZMod q) =
      ((ip x y : ℕ) : ZMod q) + ((y i : ℕ) : ZMod q) - ((y j : ℕ) : ZMod q) := by
    have := congrArg (fun n : ℕ => (n : ZMod q)) h
    push_cast at this
    linear_combination this
  rw [← hc]
  unfold IPq
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

theorem IPq_iff_zmod {q : ℕ} {x y : BVec k} : IPq q x y ↔ ((ip x y : ℕ) : ZMod q) = 0 := by
  unfold IPq
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

theorem natCast_ne_zero_of_lt {n m : ℕ} (h0 : 0 < n) (hn : n < m) : ((n : ℕ) : ZMod m) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd h0 h
  omega

theorem one_ne_zero_zmod {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have := natCast_ne_zero_of_lt (m := m) (n := 1) one_pos (by omega)
  simpa using this

theorem two_ne_zero_zmod {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := by
  have := natCast_ne_zero_of_lt (m := m) (n := 2) two_pos (by omega)
  simpa using this

theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- **Proposition 7.77.** -/
theorem _root_.EpRigidity.ncm_prop_B_holds : ncm_prop_B := by
  intro m q k hm hq x y s₀ hs₀
  set L := ((ip x y : ℕ) : ZMod q) with hL
  have hm1 := one_ne_zero_zmod (m := m) (by omega)
  have hm2 := two_ne_zero_zmod (m := m) hm
  have hq1 := one_ne_zero_zmod (m := q) hq
  suffices h : ∃ α β : Fin 2 → ZMod m, ∀ a b : Fin 2,
      (α a + β b = 0 ↔ L + ((a : ℕ) : ZMod q) - ((b : ℕ) : ZMod q) = 0) by
    obtain ⟨α, β, hαβ⟩ := h
    refine ⟨α, β, fun i j hi hj => ?_⟩
    rw [IPq_bswap_iff_zmod hi hj, ← hαβ]
    constructor <;> intro h <;> linear_combination h
  by_cases h0 : L = 0
  · refine ⟨![0, 1], ![0, -1], fun a b => ?_⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      simp [h0, hm1, hq1]
  by_cases hq3 : 3 ≤ q
  · have hq2 := two_ne_zero_zmod (m := q) hq3
    by_cases h1 : L = 1
    · refine ⟨![0, 1], ![1, 0], fun a b => ?_⟩
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
        simp [h1, hm1, hq1]
      · norm_num [hm2, hq2]
    by_cases h2 : L = -1
    · refine ⟨![1, 0], ![0, 1], fun a b => ?_⟩
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
        simp [h2, hm1, hq1]
      · constructor
        · intro h; exact absurd h (by norm_num [hm2])
        · intro h
          exfalso
          apply hq2
          linear_combination -h
    · have hs : s₀ ≠ 0 := fun h => h0 (IPq_iff_zmod.mp (hs₀.mp h))
      refine ⟨fun _ => s₀, fun _ => 0, fun a b => ?_⟩
      simp only [add_zero]
      constructor
      · intro h; exact absurd h hs
      · intro h
        exfalso
        rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
          simp at h
        · exact h0 h
        · exact h1 (by linear_combination h)
        · exact h2 (by linear_combination h)
        · exact h0 h
  · have hq2 : q = 2 := by omega
    subst hq2
    have h1 : L = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this L h0
    refine ⟨![0, 1], ![-1, 0], fun a b => ?_⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      simp [h1, hm1]
    · decide

/-! ## Lemma 7.78 -/

theorem swap_level_one {q : ℕ} (hq : 3 ≤ q) {x y : BVec k} (hlev : OnLevel q 1 x y) {a b : Fin k}
    (ha : x a = 0) (hb : x b = 1) : IPq q (bswap x a b) y ↔ y a = 0 ∧ y b = 1 := by
  rw [IPq_bswap_iff_zmod ha hb]
  unfold OnLevel at hlev
  rw [hlev]
  have hq1 := one_ne_zero_zmod (m := q) (by omega)
  have hq2 := two_ne_zero_zmod (m := q) hq
  rcases fin2_cases (y a) with h | h <;> rcases fin2_cases (y b) with h' | h' <;>
    simp [h, h', hq1]
  · norm_num [hq2]

/-- The support identity for any `Ξ` with `[Ξ ≢ 0] = IP_q`. -/
theorem supp_generic {m q : ℕ} (Ξ : BVec k → BVec k → ZMod m) (hq : 3 ≤ q) {x y : BVec k}
    (hlev : OnLevel q 1 x y) (h0 : Ξ x y ≠ 0 ↔ IPq q x y)
    (hsw : ∀ a b, x a = 0 → x b = 1 → (Ξ (bswap x a b) y ≠ 0 ↔ IPq q (bswap x a b) y)) :
    Ξ x y = 0 ∧ ∀ a b, x a = 0 → x b = 1 →
      (Ξ (bswap x a b) y - Ξ x y ≠ 0 ↔ y a = 0 ∧ y b = 1) := by
  have hx : Ξ x y = 0 := by
    by_contra h
    exact not_IPq_of_level_one hq hlev (h0.mp h)
  refine ⟨hx, fun a b ha hb => ?_⟩
  rw [hx, sub_zero, hsw a b ha hb, swap_level_one hq hlev ha hb]

theorem supp_flip_generic {m q : ℕ} (Ξ : BVec k → BVec k → ZMod m) (hq : 3 ≤ q)
    {x y : BVec k} (hlev : OnLevel q 1 x y) (h0 : Ξ x y ≠ 0 ↔ IPq q x y)
    (hsw : ∀ a b, x a = 0 → x b = 1 → (Ξ (bswap x a b) y ≠ 0 ↔ IPq q (bswap x a b) y))
    {i : Fin k} (hi : x i = 0)
    (h0' : Ξ x (Function.update y i (1 - y i)) ≠ 0 ↔ IPq q x (Function.update y i (1 - y i)))
    (hsw' : ∀ a b, x a = 0 → x b = 1 → (Ξ (bswap x a b) (Function.update y i (1 - y i)) ≠ 0 ↔
      IPq q (bswap x a b) (Function.update y i (1 - y i)))) :
    Ξ x (Function.update y i (1 - y i)) = 0 ∧ ∀ j, x j = 1 →
      (Ξ (bswap x i j) (Function.update y i (1 - y i)) - Ξ (bswap x i j) y ≠ 0 ↔ y j = 1) := by
  set y' := Function.update y i (1 - y i)
  have hlev' : OnLevel q 1 x y' := by
    unfold OnLevel at hlev ⊢
    rw [ip_update_of_zero x y hi]
    exact hlev
  obtain ⟨hx, hs⟩ := supp_generic Ξ hq hlev h0 hsw
  obtain ⟨hx', hs'⟩ := supp_generic Ξ hq hlev' h0' hsw'
  refine ⟨hx', fun j hj => ?_⟩
  have e1 := hs i j hi hj
  have e2 := hs' i j hi hj
  rw [hx, sub_zero] at e1
  rw [hx', sub_zero] at e2
  have hji : j ≠ i := fun h => by rw [h, hi] at hj; exact absurd hj (by decide)
  have hyj : y' j = y j := Function.update_of_ne hji _ _
  have hyi : y' i = 1 - y i := Function.update_self _ _ _
  rw [hyj, hyi] at e2
  rcases fin2_cases (y i) with h | h <;> rcases fin2_cases (y j) with h' | h'
  · -- y i = 0, y j = 0
    have a1 : Ξ (bswap x i j) y = 0 := by
      by_contra hc; have := e1.mp hc; rw [h'] at this; exact absurd this.2 (by decide)
    have a2 : Ξ (bswap x i j) y' = 0 := by
      by_contra hc; have := e2.mp hc; rw [h'] at this; exact absurd this.2 (by decide)
    rw [a1, a2, h']
    simp
  · -- y i = 0, y j = 1
    have a1 : Ξ (bswap x i j) y ≠ 0 := e1.mpr ⟨h, h'⟩
    have a2 : Ξ (bswap x i j) y' = 0 := by
      by_contra hc; have := e2.mp hc; rw [h] at this; exact absurd this.1 (by decide)
    rw [a2, h']
    simp [a1]
  · -- y i = 1, y j = 0
    have a1 : Ξ (bswap x i j) y = 0 := by
      by_contra hc; have := e1.mp hc; rw [h'] at this; exact absurd this.2 (by decide)
    have a2 : Ξ (bswap x i j) y' = 0 := by
      by_contra hc; have := e2.mp hc; rw [h'] at this; exact absurd this.2 (by decide)
    rw [a1, a2, h']
    simp
  · -- y i = 1, y j = 1
    have a1 : Ξ (bswap x i j) y = 0 := by
      by_contra hc; have := e1.mp hc; rw [h] at this; exact absurd this.1 (by decide)
    have a2 : Ξ (bswap x i j) y' ≠ 0 := e2.mpr ⟨by rw [h]; decide, h'⟩
    rw [a1, h']
    simp [a2]

/-- **Lemma 7.78.** -/
theorem _root_.EpRigidity.ncm_lem_supp_holds : ncm_lem_supp := by
  intro m q k N c g x y hq hlev h0 hsw
  exact ⟨supp_generic (xiM c g) hq hlev h0 hsw, fun i hi h0' hsw' =>
    supp_flip_generic (xiM c g) hq hlev h0 hsw hi h0' hsw'⟩

end TP

end EpRigidity
