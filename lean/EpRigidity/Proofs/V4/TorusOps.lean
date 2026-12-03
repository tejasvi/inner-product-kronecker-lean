import EpRigidity.Defs.Torus

/-!
# Shift operators on the torus `ℤ_p × ℤ_p`

Generic facts about the shifts `𝒮_{(α,β)}`, the operators `E_s = I − 𝒮_{(s,s)}`,
`D_s = (I − 𝒮_{(s,0)})(I − 𝒮_{(0,s)})` and `Φ = ∏_{s∈Γ} D_s E_s`, over an arbitrary commutative ring.

* `D_s E_s = ∑_{a,b ∈ {0,1,2}} c(a,b) 𝒮_{(as,bs)}` with the coefficient matrix
  `c = [[1,−1,0],[−1,0,1],[0,1,−1]]` (`opDE_apply`); expanding the product,
  `(ΦX)[i,j] = ∑_{α,β ∈ {0,1,2}^Γ} ∏_t c(α_t,β_t) X[i + α·s, j + β·s]` (`phiOp_apply`).
* Hence `(ΦX)[i,j]` depends only on `X` on `(i+O) × (j+O)` (`phiOp_congr`), and only on the
  diagonals `(i − j) + (α − β)·s` with `α − β ∈ {−1,0,1}^Γ` (`phiOp_congr_diag`).
* `Φ` is additive, the factors commute, and `Φ` may be computed with any factor first
  (`phiOp_erase`).
* For `Γ ≠ []`, `Φ` annihilates every matrix `α(i) + β(j)` (`phiOp_additive`), and therefore
  `(ΦX)[i,j] = 0` whenever `X` agrees with such a matrix on `(i+O) × (j+O)`.
* Each factor `D_sE_s` multiplies the number of nonzero entries by at most `6` and the number of
  occupied cyclic diagonals by at most `3`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

variable {p : ℕ} [NeZero p] {R : Type*} [CommRing R]

/-! ## Coordinates -/

theorem ofZ_val (i : ZMod p) : ((ofZ i : Fin p) : ℕ) = i.val := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos p)).symm⟩
  rfl

theorem cast_ofZ (i : ZMod p) : (((ofZ i : Fin p) : ℕ) : ZMod p) = i := by
  rw [ofZ_val, ZMod.natCast_zmod_val]

theorem ofZ_injective : Function.Injective (ofZ (p := p)) := (ZMod.finEquiv p).symm.injective

theorem ofZ_cast (k : Fin p) : ofZ ((k : ℕ) : ZMod p) = k := by
  apply Fin.ext
  rw [ofZ_val, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]

theorem ofZ_surjective : Function.Surjective (ofZ (p := p)) := fun k => ⟨_, ofZ_cast k⟩

theorem ramp_ofZ (a b i : ZMod p) : ramp a b (ofZ i) = rampZ a b i := by
  simp only [ramp, rampZ, cast_ofZ]

/-! ## The operators -/

@[simp] theorem shift_apply (α β : ZMod p) (X : TMat p R) (i j : ZMod p) :
    shift α β X i j = X (i + α) (j + β) := rfl

theorem opE_apply (s : ZMod p) (X : TMat p R) (i j : ZMod p) :
    opE s X i j = X i j - X (i + s) (j + s) := rfl

theorem opD_apply (s : ZMod p) (X : TMat p R) (i j : ZMod p) :
    opD s X i j = X i j - X i (j + s) - X (i + s) j + X (i + s) (j + s) := by
  simp only [opD, shift, Matrix.sub_apply, add_zero, zero_add]
  ring

@[simp] theorem phiOp_nil (X : TMat p R) : phiOp [] X = X := rfl

theorem phiOp_cons (s : ZMod p) (Γ : List (ZMod p)) (X : TMat p R) :
    phiOp (s :: Γ) X = opD s (opE s (phiOp Γ X)) := rfl

theorem opE_add (s : ZMod p) (X Y : TMat p R) : opE s (X + Y) = opE s X + opE s Y := by
  ext i j
  simp only [opE_apply, Matrix.add_apply]
  ring

theorem opD_add (s : ZMod p) (X Y : TMat p R) : opD s (X + Y) = opD s X + opD s Y := by
  ext i j
  simp only [opD_apply, Matrix.add_apply]
  ring

theorem opE_zero (s : ZMod p) : opE s (0 : TMat p R) = 0 := by
  ext i j
  simp [opE_apply]

theorem opD_zero (s : ZMod p) : opD s (0 : TMat p R) = 0 := by
  ext i j
  simp [opD_apply]

theorem phiOp_add (Γ : List (ZMod p)) (X Y : TMat p R) :
    phiOp Γ (X + Y) = phiOp Γ X + phiOp Γ Y := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih => rw [phiOp_cons, phiOp_cons, phiOp_cons, ih, opE_add, opD_add]

theorem phiOp_zero (Γ : List (ZMod p)) : phiOp Γ (0 : TMat p R) = 0 := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih => rw [phiOp_cons, ih, opE_zero, opD_zero]

/-- `Φ` as an additive map. -/
def phiHom (Γ : List (ZMod p)) : TMat p R →+ TMat p R where
  toFun := phiOp Γ
  map_zero' := phiOp_zero Γ
  map_add' := phiOp_add Γ

theorem phiOp_sum {ι : Type*} (Γ : List (ZMod p)) (s : Finset ι) (X : ι → TMat p R) :
    phiOp Γ (∑ l ∈ s, X l) = ∑ l ∈ s, phiOp Γ (X l) :=
  map_sum (phiHom (R := R) Γ) X s

theorem phiOp_neg (Γ : List (ZMod p)) (X : TMat p R) : phiOp Γ (-X) = -phiOp Γ X :=
  map_neg (phiHom (R := R) Γ) X

theorem phiOp_sub (Γ : List (ZMod p)) (X Y : TMat p R) :
    phiOp Γ (X - Y) = phiOp Γ X - phiOp Γ Y :=
  map_sub (phiHom (R := R) Γ) X Y

/-! ## Expansion -/

/-- The coefficients of `D_s E_s = ∑_{a,b ∈ {0,1,2}} c(a,b) 𝒮_{(as,bs)}`. -/
def cD : Fin 3 → Fin 3 → ℤ := ![![1, -1, 0], ![-1, 0, 1], ![0, 1, -1]]

@[simp] theorem cD_00 : cD 0 0 = 1 := rfl
@[simp] theorem cD_01 : cD 0 1 = -1 := rfl
@[simp] theorem cD_02 : cD 0 2 = 0 := rfl
@[simp] theorem cD_10 : cD 1 0 = -1 := rfl
@[simp] theorem cD_11 : cD 1 1 = 0 := rfl
@[simp] theorem cD_12 : cD 1 2 = 1 := rfl
@[simp] theorem cD_20 : cD 2 0 = 0 := rfl
@[simp] theorem cD_21 : cD 2 1 = 1 := rfl
@[simp] theorem cD_22 : cD 2 2 = -1 := rfl

/-- The offset `α · s = ∑_t α_t s_t`. -/
def off (Γ : List (ZMod p)) (α : Fin Γ.length → Fin 3) : ZMod p :=
  ∑ t, ((α t : ℕ) : ZMod p) * Γ.get t

theorem off_mem_offsets (Γ : List (ZMod p)) (α : Fin Γ.length → Fin 3) : off Γ α ∈ offsets Γ :=
  mem_image.mpr ⟨α, mem_univ _, rfl⟩

theorem mem_offsets {Γ : List (ZMod p)} {o : ZMod p} : o ∈ offsets Γ ↔ ∃ α, off Γ α = o := by
  simp [offsets, off]

/-- One factor: `(D_s E_s Y)[i,j] = ∑_{a,b} c(a,b) Y[i+as, j+bs]`. -/
theorem opDE_apply (s : ZMod p) (Y : TMat p R) (i j : ZMod p) :
    opD s (opE s Y) i j = ∑ a : Fin 3, ∑ b : Fin 3,
      (cD a b : R) * Y (i + ((a : ℕ) : ZMod p) * s) (j + ((b : ℕ) : ZMod p) * s) := by
  simp only [opD_apply, opE_apply, Fin.sum_univ_three, cD_00, cD_01, cD_02, cD_10, cD_11, cD_12,
    cD_20, cD_21, cD_22, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_mul, one_mul, add_zero, Int.cast_one, Int.cast_neg, Int.cast_zero, neg_mul]
  have h2 : ∀ x : ZMod p, x + s + s = x + 2 * s := fun x => by ring
  simp only [h2]
  ring

theorem off_cons (s : ZMod p) (Γ : List (ZMod p)) (a : Fin 3) (α : Fin Γ.length → Fin 3) :
    off (s :: Γ) (Fin.cons a α : Fin (Γ.length + 1) → Fin 3) =
      ((a : ℕ) : ZMod p) * s + off Γ α := by
  simp only [off, List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

/-- **Expansion of `Φ`**: `(ΦX)[i,j] = ∑_{α,β} ∏_t c(α_t,β_t) X[i + α·s, j + β·s]`. -/
theorem phiOp_apply (Γ : List (ZMod p)) (X : TMat p R) (i j : ZMod p) :
    phiOp Γ X i j = ∑ α : Fin Γ.length → Fin 3, ∑ β : Fin Γ.length → Fin 3,
      (∏ t, (cD (α t) (β t) : R)) * X (i + off Γ α) (j + off Γ β) := by
  induction Γ generalizing i j with
  | nil =>
    simp [off]
  | cons s Γ ih =>
    rw [phiOp_cons, opDE_apply]
    simp_rw [ih, Finset.mul_sum]
    have e : ∀ F : (Fin (Γ.length + 1) → Fin 3) → R,
        ∑ α, F α = ∑ a : Fin 3, ∑ α : Fin Γ.length → Fin 3, F (Fin.cons a α) := by
      intro F
      rw [← (Fin.consEquiv fun _ : Fin (Γ.length + 1) => Fin 3).sum_comp, Fintype.sum_prod_type]
      rfl
    change _ = ∑ α : Fin (Γ.length + 1) → Fin 3, ∑ β : Fin (Γ.length + 1) → Fin 3,
      (∏ t, (cD (α t) (β t) : R)) * X (i + off (s :: Γ) α) (j + off (s :: Γ) β)
    rw [e]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun α _ => ?_
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Fin.prod_univ_succ, off_cons, off_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [add_assoc, add_assoc]
    ring

/-- `(ΦX)[i,j]` depends only on `X` on `(i+O) × (j+O)`. -/
theorem phiOp_congr (Γ : List (ZMod p)) {X Y : TMat p R} {i j : ZMod p}
    (h : ∀ o ∈ offsets Γ, ∀ o' ∈ offsets Γ, X (i + o) (j + o') = Y (i + o) (j + o')) :
    phiOp Γ X i j = phiOp Γ Y i j := by
  rw [phiOp_apply, phiOp_apply]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [h _ (off_mem_offsets Γ α) _ (off_mem_offsets Γ β)]

/-- A nonzero entry of `ΦX` comes from a nonzero entry of `X` at an admissible offset pair. -/
theorem phiOp_ne_zero {Γ : List (ZMod p)} {X : TMat p R} {i j : ZMod p}
    (h : phiOp Γ X i j ≠ 0) :
    ∃ α β : Fin Γ.length → Fin 3, (∀ t, cD (α t) (β t) ≠ 0) ∧
      X (i + off Γ α) (j + off Γ β) ≠ 0 := by
  rw [phiOp_apply] at h
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  refine ⟨α, β, fun t ht => ?_, fun h0 => hβ (by rw [h0, mul_zero])⟩
  apply hβ
  rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht, Int.cast_zero]), zero_mul]

/-- The diagonal shifts `(α − β)·s` of the admissible offset pairs. -/
def diagShifts (Γ : List (ZMod p)) : Finset (ZMod p) :=
  (univ : Finset (Fin Γ.length → Fin 3)).image fun ε => ∑ t, (((ε t : ℕ) : ZMod p) - 1) * Γ.get t

theorem card_diagShifts (Γ : List (ZMod p)) : (diagShifts Γ).card ≤ 3 ^ Γ.length := by
  refine (Finset.card_image_le).trans ?_
  simp

theorem cD_ne_zero_cases' {a b : Fin 3} (h : cD a b ≠ 0) :
    ((a : ℕ) : ZMod p) - ((b : ℕ) : ZMod p) = -1 ∨
    ((a : ℕ) : ZMod p) - ((b : ℕ) : ZMod p) = 0 ∨
    ((a : ℕ) : ZMod p) - ((b : ℕ) : ZMod p) = 1 := by
  fin_cases a <;> fin_cases b <;> simp [cD] at h ⊢
  · left; norm_num
  · right; right; norm_num

theorem cD_ne_zero_cases {a b : Fin 3} (h : cD a b ≠ 0) :
    ∃ e : Fin 3, ((a : ℕ) : ZMod p) - ((b : ℕ) : ZMod p) = ((e : ℕ) : ZMod p) - 1 := by
  rcases cD_ne_zero_cases' (p := p) h with h1 | h1 | h1
  · exact ⟨0, by rw [h1]; simp⟩
  · exact ⟨1, by rw [h1]; simp⟩
  · exact ⟨2, by rw [h1]; norm_num⟩

theorem off_sub_mem_diagShifts {Γ : List (ZMod p)} {α β : Fin Γ.length → Fin 3}
    (h : ∀ t, cD (α t) (β t) ≠ 0) : off Γ α - off Γ β ∈ diagShifts Γ := by
  choose e he using fun t => cD_ne_zero_cases (p := p) (h t)
  refine mem_image.mpr ⟨e, mem_univ _, ?_⟩
  simp only [off, ← Finset.sum_sub_distrib, ← sub_mul]
  exact Finset.sum_congr rfl fun t _ => by rw [he t]

/-- `(ΦX)[i,j]` depends only on the diagonals `(i − j) + (α − β)·s` of `X`. -/
theorem phiOp_congr_diag (Γ : List (ZMod p)) {X Y : TMat p R} {i j : ZMod p}
    (h : ∀ a b, a - b - (i - j) ∈ diagShifts Γ → X a b = Y a b) :
    phiOp Γ X i j = phiOp Γ Y i j := by
  rw [phiOp_apply, phiOp_apply]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  by_cases hc : ∀ t, cD (α t) (β t) ≠ 0
  · rw [h]
    have := off_sub_mem_diagShifts hc
    convert this using 1
    ring
  · push Not at hc
    obtain ⟨t, ht⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht, Int.cast_zero]), zero_mul, zero_mul]

/-! ## Commutation -/

theorem opDE_comm (s s' : ZMod p) (X : TMat p R) :
    opD s (opE s (opD s' (opE s' X))) = opD s' (opE s' (opD s (opE s X))) := by
  refine Matrix.ext fun i j => ?_
  rw [opDE_apply, opDE_apply]
  simp_rw [opDE_apply, Finset.mul_sum]
  have key : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R,
      ∑ a, ∑ b, ∑ a', ∑ b', F a b a' b' = ∑ a', ∑ b', ∑ a, ∑ b, F a b a' b' := by
    intro F
    calc ∑ a, ∑ b, ∑ a', ∑ b', F a b a' b' = ∑ a, ∑ a', ∑ b, ∑ b', F a b a' b' :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a', ∑ a, ∑ b, ∑ b', F a b a' b' := Finset.sum_comm
      _ = ∑ a', ∑ a, ∑ b', ∑ b, F a b a' b' :=
          Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a', ∑ b', ∑ a, ∑ b, F a b a' b' := Finset.sum_congr rfl fun a' _ => Finset.sum_comm
  rw [key]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [add_right_comm i, add_right_comm j]
  ring

theorem phiOp_perm {Γ Γ' : List (ZMod p)} (h : Γ.Perm Γ') (X : TMat p R) :
    phiOp Γ X = phiOp Γ' X := by
  unfold phiOp
  exact h.foldr_eq' (fun x _ y _ z => opDE_comm y x z) X

/-- `Φ` may be computed with the factor `D_s E_s` applied first. -/
theorem phiOp_erase {Γ : List (ZMod p)} {s : ZMod p} (hs : s ∈ Γ) (X : TMat p R) :
    phiOp Γ X = phiOp (Γ.erase s) (opD s (opE s X)) := by
  have h1 : Γ.Perm (Γ.erase s ++ [s]) :=
    (List.perm_cons_erase hs).trans (List.perm_append_singleton s _).symm
  rw [phiOp_perm h1]
  unfold phiOp
  rw [List.foldr_append]
  rfl

/-! ## Additive matrices -/

theorem opE_additive (s : ZMod p) (f g : ZMod p → R) :
    opE s (Matrix.of fun a b => f a + g b : TMat p R) =
      Matrix.of fun a b => (f a - f (a + s)) + (g b - g (b + s)) :=
  Matrix.ext fun i j => by simp only [opE_apply, Matrix.of_apply]; ring

theorem opD_additive (s : ZMod p) (f g : ZMod p → R) :
    opD s (Matrix.of fun a b => f a + g b : TMat p R) = 0 :=
  Matrix.ext fun i j => by simp only [opD_apply, Matrix.of_apply, Matrix.zero_apply]; ring

theorem phiOp_additive' (Γ : List (ZMod p)) (f g : ZMod p → R) :
    ∃ f' g' : ZMod p → R, phiOp Γ (Matrix.of fun a b => f a + g b : TMat p R) =
      Matrix.of fun a b => f' a + g' b := by
  induction Γ with
  | nil => exact ⟨f, g, rfl⟩
  | cons s Γ ih =>
    obtain ⟨f', g', h⟩ := ih
    refine ⟨0, 0, ?_⟩
    rw [phiOp_cons, h, opE_additive, opD_additive]
    exact Matrix.ext fun i j => by simp

/-- For `Γ ≠ []`, `Φ` annihilates the matrices `α(i) + β(j)`. -/
theorem phiOp_additive {Γ : List (ZMod p)} (hΓ : Γ ≠ []) (f g : ZMod p → R) :
    phiOp Γ (Matrix.of fun a b => f a + g b : TMat p R) = 0 := by
  obtain ⟨s, Γ', rfl⟩ := List.exists_cons_of_ne_nil hΓ
  obtain ⟨f', g', h⟩ := phiOp_additive' Γ' f g
  rw [phiOp_cons, h, opE_additive, opD_additive]

/-- If `X` agrees with a matrix `α(i) + β(j)` on `(i+O) × (j+O)`, then `(ΦX)[i,j] = 0`. -/
theorem phiOp_eq_zero_of_additive {Γ : List (ZMod p)} (hΓ : Γ ≠ []) {X : TMat p R}
    {i j : ZMod p} (f g : ZMod p → R)
    (h : ∀ o ∈ offsets Γ, ∀ o' ∈ offsets Γ, X (i + o) (j + o') = f (i + o) + g (j + o')) :
    phiOp Γ X i j = 0 := by
  rw [phiOp_congr Γ (Y := Matrix.of fun a b => f a + g b) h, phiOp_additive hΓ]
  rfl

/-! ## Supports -/

theorem cD_support_card : (univ.filter fun ab : Fin 3 × Fin 3 => cD ab.1 ab.2 ≠ 0).card = 6 := by
  decide

theorem tnnz_opDE_le (s : ZMod p) (X : TMat p R) : tnnz (opD s (opE s X)) ≤ 6 * tnnz X := by
  classical
  set S := univ.filter fun ij : ZMod p × ZMod p => X ij.1 ij.2 ≠ 0
  set A := univ.filter fun ab : Fin 3 × Fin 3 => cD ab.1 ab.2 ≠ 0
  have hsub : (univ.filter fun ij : ZMod p × ZMod p => opD s (opE s X) ij.1 ij.2 ≠ 0) ⊆
      A.biUnion fun ab => S.image fun ij => (ij.1 - ((ab.1 : ℕ) : ZMod p) * s,
        ij.2 - ((ab.2 : ℕ) : ZMod p) * s) := by
    intro ij hij
    simp only [mem_filter, mem_univ, true_and] at hij
    rw [opDE_apply] at hij
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hc : cD a b ≠ 0 := fun h0 => hb (by rw [h0, Int.cast_zero, zero_mul])
    have hx : X (ij.1 + ((a : ℕ) : ZMod p) * s) (ij.2 + ((b : ℕ) : ZMod p) * s) ≠ 0 :=
      fun h0 => hb (by rw [h0, mul_zero])
    refine mem_biUnion.mpr ⟨(a, b), by simp [A, hc], mem_image.mpr
      ⟨(ij.1 + ((a : ℕ) : ZMod p) * s, ij.2 + ((b : ℕ) : ZMod p) * s), ?_, ?_⟩⟩
    · simp only [S, mem_filter, mem_univ, true_and]
      exact hx
    · simp
  unfold tnnz
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ ab ∈ A, (S.image fun ij => (ij.1 - ((ab.1 : ℕ) : ZMod p) * s,
        ij.2 - ((ab.2 : ℕ) : ZMod p) * s)).card := card_biUnion_le
    _ ≤ ∑ _ab ∈ A, S.card := sum_le_sum fun _ _ => card_image_le
    _ = 6 * S.card := by rw [sum_const, cD_support_card, smul_eq_mul]

theorem tnnz_phiOp_le (Γ : List (ZMod p)) (X : TMat p R) :
    tnnz (phiOp Γ X) ≤ 6 ^ Γ.length * tnnz X := by
  induction Γ with
  | nil => simp
  | cons s Γ ih =>
    rw [phiOp_cons, List.length_cons, pow_succ]
    calc _ ≤ 6 * tnnz (phiOp Γ X) := tnnz_opDE_le s _
      _ ≤ 6 * (6 ^ Γ.length * tnnz X) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem onDiagonals_opDE {s : ZMod p} {X : TMat p R} {K : ℕ} (h : OnDiagonals X K) :
    OnDiagonals (opD s (opE s X)) (3 * K) := by
  classical
  obtain ⟨D, hD, hX⟩ := h
  refine ⟨D ∪ D.image (· - s) ∪ D.image (· + s), ?_, ?_⟩
  · have h1 := card_union_le (D ∪ D.image (· - s)) (D.image (· + s))
    have h2 := card_union_le D (D.image (· - s))
    have h3 : (D.image (· - s)).card ≤ D.card := card_image_le
    have h4 : (D.image (· + s)).card ≤ D.card := card_image_le
    omega
  · intro i j hij
    rw [opDE_apply] at hij
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hc : cD a b ≠ 0 := fun h0 => hb (by rw [h0, Int.cast_zero, zero_mul])
    have hx := hX _ _ (fun h0 => hb (by rw [h0, mul_zero]))
    simp only [mem_union, mem_image]
    fin_cases a <;> fin_cases b <;> simp [cD] at hc hx <;>
      first
        | (apply Or.inl; apply Or.inl; convert hx using 1 <;> ring1)
        | (apply Or.inl; apply Or.inr; refine ⟨_, hx, ?_⟩; ring1)
        | (apply Or.inr; refine ⟨_, hx, ?_⟩; ring1)

theorem onDiagonals_phiOp (Γ : List (ZMod p)) {X : TMat p R} {K : ℕ} (h : OnDiagonals X K) :
    OnDiagonals (phiOp Γ X) (3 ^ Γ.length * K) := by
  induction Γ with
  | nil => simpa using h
  | cons s Γ ih =>
    rw [phiOp_cons, List.length_cons, pow_succ, mul_comm (3 ^ Γ.length) 3, mul_assoc]
    exact onDiagonals_opDE ih

theorem tnnz_neg (X : TMat p R) : tnnz (-X) = tnnz X := by
  classical
  unfold tnnz
  refine Finset.card_bij (fun ij _ => ij) ?_ ?_ ?_
  · intro ij h
    have h' := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨mem_univ _, by simpa using h'⟩
  · intro a _ b _ h
    exact h
  · intro ij h
    have h' := (Finset.mem_filter.mp h).2
    exact ⟨ij, Finset.mem_filter.mpr ⟨mem_univ _, by simpa using h'⟩, rfl⟩

theorem tnnz_shift (α β : ZMod p) (X : TMat p R) : tnnz (shift α β X) = tnnz X := by
  classical
  unfold tnnz
  refine Finset.card_bij (fun ij _ => (ij.1 + α, ij.2 + β)) ?_ ?_ ?_
  · intro ij h
    exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp h).2⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  · intro ij h
    refine ⟨(ij.1 - α, ij.2 - β), Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    simpa [shift] using (Finset.mem_filter.mp h).2

end TP

end EpRigidity
