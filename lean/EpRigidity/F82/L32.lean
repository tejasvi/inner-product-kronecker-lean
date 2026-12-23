import EpRigidity.F82.HypL32

/-!
# [82, Lemma 3.2] for blocks of arbitrary sizes, from OpenAI's two components

`BB_F_L32_of_OAI`: the named premises `OAI_L32_row F` and `OAI_L32_split F` (module
`EpRigidity.F82.HypL32`) imply `BB_F_L32 F`.

Proof (padding). Let `M = ⨁ᵢ Uᵢ` (rows `X = Σ i, n i`, `h = |X|`), `J = |ι|`, `σ : ι ≃ Fin J`.
1. `OAI_L32_row` for `M` gives `Q` with `h ≤ rank Q + r` and `V(Q M) ≤ h (t/h)^p`.
2. All blocks are padded to the common shape `X × (Σ i, c i)`: `U'_{σ i}` is `M` with the rows
   outside block `i` replaced by `0`. Then `blockDiagonal U'` is the zero padding of `M` along
   `x ↦ (x, σ x.1)`. `Q'` is `Q` on the image of this map and the identity off it, so
   `Q' · blockDiagonal U'` is the zero padding of `Q M` (`V` does not increase,
   `Vminus_le_of_pad`) and `rank Q + J h ≤ rank Q' + h` (`rank_pad_ge`, a kernel count).
3. `OAI_L32_split` for `(U', Q')` gives `D j` with `∑ rank D j = rank Q'` and
   `∑ V(D j U' j) ≤ V(Q' · blockDiagonal U')`.
4. For block `i`: `Yᵢ = D_{σ i} Pᵢ` keeps the columns of block `i` (`Pᵢ` a selection), so
   `V(Yᵢ Uᵢ) ≤ V(D_{σ i} U'_{σ i})` and `rank D_{σ i} + nᵢ ≤ rank Yᵢ + h` (Sylvester); a row
   selection `Eᵢ` gives `Qᵢ = Eᵢ Yᵢ` (square) with `rank Yᵢ ≤ rank Qᵢ` and `V(Qᵢ Uᵢ) ≤ V(Yᵢ Uᵢ)`.
5. Summing: `rank Q ≤ ∑ rank Qᵢ`, hence `∑ (nᵢ - rank Qᵢ) ≤ h - rank Q ≤ r`, and
   `∑ V(Qᵢ Uᵢ) ≤ V(Q M) ≤ h (t/h)^p`.

`restricts_monomial`, `restricts_vec` and `Vminus_mul_le` restate lemmas of the record
(`Tensor4.restricts_monomial` in three-leg form, `Tensor3.restricts_vec` and
`SpectralPoint3.Φ_listTensor_mul_le`), so that this module imports no proof module of the record. OpenAI's
lemmas are cited at openai/math commit `92b516ef8e2abf66c3db7aa31438d3010bc7956f`; the library was read as text
only, and nothing in it was built or run.
-/

open Matrix

namespace EpRigidity
namespace F82
namespace L32

variable {k : Type} [Field k]

/-! ### Restrictions of three-party tensors and list values -/

/-- Restriction by monomial maps: `T a b c = s_A(a) s_B(b) s_C(c) T'(f_A a, f_B b, f_C c)`. -/
theorem restricts_monomial {α β γ α' β' γ' : Type} [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (T : Tensor3 k α β γ) (T' : Tensor3 k α' β' γ')
    (fA : α → α') (fB : β → β') (fC : γ → γ') (sA : α → k) (sB : β → k) (sC : γ → k)
    (h : ∀ a b c, T a b c = sA a * sB b * sC c * T' (fA a) (fB b) (fC c)) :
    Tensor3.Restricts T T' := by
  refine ⟨fun a a' => if fA a = a' then sA a else 0, fun b b' => if fB b = b' then sB b else 0,
    fun c c' => if fC c = c' then sC c else 0, fun a b c => ?_⟩
  rw [h, Fintype.sum_eq_single (fA a), Fintype.sum_eq_single (fB b),
    Fintype.sum_eq_single (fC c)]
  · simp
  all_goals intro x hx; simp [Ne.symm hx]

/-- A linear map at the first site is a restriction. -/
theorem restricts_vec {α β γ α' : Type} [Fintype α'] [Fintype β] [Fintype γ] [DecidableEq β]
    [DecidableEq γ] (T' : Tensor3 k α' β γ) (g : Matrix α α' k) :
    Tensor3.Restricts (fun a b c => ∑ a', g a a' * T' a' b c) T' := by
  refine ⟨g, 1, 1, fun a b c => ?_⟩
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A linear map at the vector leg does not increase the list value. -/
theorem Vminus_mul_le (F : ListFamily k) (L : ℝ) {n n' c : Type} [Fintype n] [Fintype n']
    [Fintype c] [DecidableEq c] (E : Matrix n' n k) (U : Matrix n c k) :
    F.Vminus L (E * U : Matrix n' c k) ≤ F.Vminus L U := by
  have h : listTensor (E * U : Matrix n' c k) =
      fun v j j' => ∑ a, E v a * listTensor U a j j' := by
    funext v j j'
    by_cases hjj : j = j' <;> simp [listTensor, hjj, Matrix.mul_apply]
  unfold ListFamily.Vminus
  rw [h]
  exact (F.triL L).mono _ _ (restricts_vec _ E)

/-- Zero padding does not increase the list value: if `B z w = [pA z] [pB w] A (f z) (g w)` with
`g` injective on `{pB}`, then `V(B) ≤ V(A)`. -/
theorem Vminus_le_of_pad (F : ListFamily k) (L : ℝ) {m n m' n' : Type} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq m] [DecidableEq n] [DecidableEq n']
    (A : Matrix m n k) (B : Matrix m' n' k) (f : m' → m) (g : n' → n)
    (pA : m' → Prop) [DecidablePred pA] (pB : n' → Prop) [DecidablePred pB]
    (hg : ∀ w w', pB w → pB w' → g w = g w' → w = w')
    (hB : ∀ z w, B z w = (if pA z then 1 else 0) * (if pB w then 1 else 0) * A (f z) (g w)) :
    F.Vminus L B ≤ F.Vminus L A := by
  unfold ListFamily.Vminus
  refine (F.triL L).mono _ _ (restricts_monomial _ _ f g g (fun z => if pA z then 1 else 0)
    (fun w => if pB w then 1 else 0) (fun w => if pB w then 1 else 0) (fun z w w' => ?_))
  simp only [listTensor, hB]
  by_cases hw : pB w
  · by_cases hw' : pB w'
    · have hiff : g w = g w' ↔ w = w' := ⟨hg w w' hw hw', fun h => congrArg g h⟩
      by_cases hz : pA z <;> by_cases hww : w = w' <;> simp [hz, hww, hw, hw', hiff]
    · have hne : w ≠ w' := fun h => hw' (h ▸ hw)
      simp [hw, hw', hne]
  · simp [hw]

/-! ### Rank lemmas -/

/-- Deleting columns (Sylvester): if `Pᵀ P = 1` then `rank D + |n| ≤ rank (D P) + |X|`. -/
theorem rank_mul_sel {m X n : Type} [Fintype X] [Fintype n] [DecidableEq n]
    (D : Matrix m X k) (P : Matrix X n k) (hP : Pᵀ * P = 1) :
    D.rank + Fintype.card n ≤ (D * P : Matrix m n k).rank + Fintype.card X := by
  have h1 := Matrix.rank_mul_ge D P
  have h2 : Fintype.card n ≤ P.rank := by
    have h := Matrix.rank_mul_le_right Pᵀ P
    rw [hP, Matrix.rank_one] at h
    exact h
  omega

/-- A lower bound for the rank of a padding: if `Q'` is the identity off the range of `ι₀` and
acts as `Q` on it, then `rank Q + |Z| ≤ rank Q' + |X|`. -/
theorem rank_pad_ge {X Z : Type} [Fintype X] [Fintype Z]
    (Q : Matrix X X k) (Q' : Matrix Z Z k) (ι₀ : X → Z)
    (h1 : ∀ (v : Z → k) (z : Z), z ∉ Set.range ι₀ → (Q' *ᵥ v) z = v z)
    (h2 : ∀ (v : Z → k) (x : X), (Q' *ᵥ v) (ι₀ x) = (Q *ᵥ (v ∘ ι₀)) x) :
    Q.rank + Fintype.card Z ≤ Q'.rank + Fintype.card X := by
  have hQ' := LinearMap.finrank_range_add_finrank_ker Q'.mulVecLin
  have hQ := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hQ' hQ
  have hker : Module.finrank k (LinearMap.ker Q'.mulVecLin) ≤
      Module.finrank k (LinearMap.ker Q.mulVecLin) := by
    let f : LinearMap.ker Q'.mulVecLin →ₗ[k] LinearMap.ker Q.mulVecLin :=
      LinearMap.codRestrict (LinearMap.ker Q.mulVecLin)
        ((LinearMap.funLeft k k ι₀).domRestrict (LinearMap.ker Q'.mulVecLin))
        (fun c => by
          have hc : Q' *ᵥ (c : Z → k) = 0 := LinearMap.mem_ker.mp c.2
          rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Matrix.mulVecLin_apply]
          have hfl : (LinearMap.funLeft k k ι₀) (c : Z → k) = (c : Z → k) ∘ ι₀ := rfl
          rw [hfl]
          funext x
          rw [← h2 (c : Z → k) x, hc]
          rfl)
    refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
    intro v w hvw
    have hv : Q' *ᵥ (v : Z → k) = 0 := LinearMap.mem_ker.mp v.2
    have hw : Q' *ᵥ (w : Z → k) = 0 := LinearMap.mem_ker.mp w.2
    have hvw' : (v : Z → k) ∘ ι₀ = (w : Z → k) ∘ ι₀ := congrArg Subtype.val hvw
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ Set.range ι₀
    · obtain ⟨x, rfl⟩ := hz
      exact congrFun hvw' x
    · have e1 := h1 (v : Z → k) z hz
      have e2 := h1 (w : Z → k) z hz
      rw [hv] at e1
      rw [hw] at e2
      rw [← e1, ← e2]
  unfold Matrix.rank
  omega

/-- Compressing the rows of `Z` to `|n|` rows without losing rank (a row selection). -/
theorem exists_rank_compress {X n : Type} [Fintype X] [Fintype n] [DecidableEq X]
    [DecidableEq n] (Z : Matrix X n k) :
    ∃ E : Matrix n X k, Z.rank ≤ (E * Z : Matrix n n k).rank := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k Z.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have : DecidableEq κ := Classical.decEq κ
  have hcard : Fintype.card κ ≤ Fintype.card n := by
    have h := hli.fintype_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Matrix n κ k, ∀ b c, S₁ b c = if e c = b then 1 else 0 :=
    ⟨fun b c => if e c = b then 1 else 0, fun _ _ => rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Matrix κ X k, ∀ c x, S₂ c x = if a c = x then 1 else 0 :=
    ⟨fun c x => if a c = x then 1 else 0, fun _ _ => rfl⟩
  have h₂ : ∀ c, (S₂ * Z : Matrix κ n k) c = Z (a c) := by
    intro c
    funext b
    simp [hS₂, Matrix.mul_apply]
  have h₁ : ∀ (W : Matrix κ n k) c, (S₁ * W : Matrix n n k) (e c) = W c := by
    intro W c
    funext b
    simp [hS₁, Matrix.mul_apply, e.injective.eq_iff]
  refine ⟨S₁ * S₂, ?_⟩
  rw [Matrix.rank_eq_finrank_span_row Z, Matrix.rank_eq_finrank_span_row]
  refine Submodule.finrank_mono ?_
  rw [← hspan]
  apply Submodule.span_mono
  rintro _ ⟨c, rfl⟩
  refine ⟨e c, ?_⟩
  show (S₁ * S₂ * Z : Matrix n n k) (e c) = Z (a c)
  rw [Matrix.mul_assoc, h₁, h₂]

end L32

open L32 in
/-- **[82, Lemma 3.2] for blocks of arbitrary sizes**, from OpenAI's row quotient
(`OAI_L32_row`) and splitting into blocks of one shape (`OAI_L32_split`), by padding. -/
theorem BB_F_L32_of_OAI {k : Type} [Field k] (F : ListFamily k)
    (hrow : OAI_L32_row F) (hsplit : OAI_L32_split F) : BB_F_L32 F := by
  intro m hm ι _ _ n c _ _ _ _ U r t hr hcl
  -- Step 1: a row quotient of the whole block-diagonal matrix.
  obtain ⟨Q, hQrank, hQV⟩ :=
    hrow m hm (Σ i, n i) (Σ i, c i) (Matrix.blockDiagonal' U) r t hr hcl
  -- Step 2: padding to one shape.
  obtain ⟨σ⟩ : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  obtain ⟨U', hU'⟩ : ∃ U' : Fin (Fintype.card ι) → Matrix (Σ i, n i) (Σ i, c i) k,
      ∀ j x y, U' j x y = if σ x.1 = j then Matrix.blockDiagonal' U x y else 0 :=
    ⟨fun j x y => if σ x.1 = j then Matrix.blockDiagonal' U x y else 0, fun _ _ _ => rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Matrix ((Σ i, n i) × Fin (Fintype.card ι))
      ((Σ i, n i) × Fin (Fintype.card ι)) k,
      ∀ z z', Q' z z' = if σ z.1.1 = z.2 then (if σ z'.1.1 = z'.2 then Q z.1 z'.1 else 0)
        else (if z = z' then 1 else 0) :=
    ⟨fun z z' => if σ z.1.1 = z.2 then (if σ z'.1.1 = z'.2 then Q z.1 z'.1 else 0)
        else (if z = z' then 1 else 0), fun _ _ => rfl⟩
  -- Step 3: splitting the padded quotient into blocks.
  obtain ⟨D, hDrank, hDV⟩ := hsplit m hm (Fintype.card ι) (Σ i, n i) (Σ i, c i) U' Q'
  -- the block structure of `M`
  have hMblk : ∀ (x : Σ i, n i) (y : Σ i, c i), Matrix.blockDiagonal' U x y ≠ 0 → x.1 = y.1 := by
    rintro ⟨i₁, a⟩ ⟨i₂, b⟩ h
    by_contra hne
    exact h (Matrix.blockDiagonal'_apply_ne U a b hne)
  -- `Q' · blockDiagonal U'` is the zero padding of `Q M`
  have hV1 : F.Vminus (3 / Real.sqrt m) (Q' * Matrix.blockDiagonal U' :
        Matrix ((Σ i, n i) × Fin (Fintype.card ι)) ((Σ i, c i) × Fin (Fintype.card ι)) k) ≤
      F.Vminus (3 / Real.sqrt m)
        (Q * Matrix.blockDiagonal' U : Matrix (Σ i, n i) (Σ i, c i) k) := by
    refine Vminus_le_of_pad F _ _ _ Prod.fst Prod.fst (fun z => σ z.1.1 = z.2)
      (fun w => σ w.1.1 = w.2) ?_ ?_
    · rintro ⟨y, j⟩ ⟨y', j'⟩ hw hw' hyy
      simp only at hw hw' hyy
      subst hyy
      rw [← hw, ← hw']
    · intro z w
      show (Q' * Matrix.blockDiagonal U' :
          Matrix ((Σ i, n i) × Fin (Fintype.card ι)) ((Σ i, c i) × Fin (Fintype.card ι)) k) z w =
        (if σ z.1.1 = z.2 then 1 else 0) * (if σ w.1.1 = w.2 then 1 else 0) *
          (Q * Matrix.blockDiagonal' U : Matrix (Σ i, n i) (Σ i, c i) k) z.1 w.1
      by_cases hz : σ z.1.1 = z.2
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, ite_eq_left hz, one_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single w.2]
        · rw [hQ', Matrix.blockDiagonal_apply, hU']
          by_cases hM0 : Matrix.blockDiagonal' U x' w.1 = 0
          · simp [hM0]
          · have hx : x'.1 = w.1.1 := hMblk x' w.1 hM0
            by_cases hw : σ w.1.1 = w.2 <;> simp [hx, hz, hw]
        · intro j' _ hj'
          rw [Matrix.blockDiagonal_apply]
          simp [hj']
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [Matrix.mul_apply, ite_eq_right hz, zero_mul, zero_mul]
        refine Finset.sum_eq_zero fun z' _ => ?_
        rw [hQ', ite_eq_right hz]
        by_cases hzz : z = z'
        · subst hzz
          rw [Matrix.blockDiagonal_apply, hU']
          simp [hz]
        · simp [hzz]
  -- the rank of `Q'`
  have hpad : Q.rank + Fintype.card ((Σ i, n i) × Fin (Fintype.card ι)) ≤
      Q'.rank + Fintype.card (Σ i, n i) := by
    refine rank_pad_ge Q Q' (fun x => (x, σ x.1)) ?_ ?_
    · intro v z hz
      have hz' : ¬ σ z.1.1 = z.2 := fun h => hz ⟨z.1, Prod.ext rfl h⟩
      rw [Matrix.mulVec_apply_eq_sum]
      simp [hQ', hz']
    · intro v x
      show (Q' *ᵥ v) (x, σ x.1) = (Q *ᵥ (fun x' => v (x', σ x'.1))) x
      rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single (σ x'.1)]
      · simp [hQ']
      · intro j' _ hj'
        simp [hQ', Ne.symm hj']
      · intro h
        exact absurd (Finset.mem_univ _) h
  -- Step 4: one block at a time.
  obtain ⟨P, hP⟩ : ∃ P : ∀ i, Matrix (Σ i, n i) (n i) k,
      ∀ i x a, P i x a = if x = ⟨i, a⟩ then 1 else 0 :=
    ⟨fun i x a => if x = ⟨i, a⟩ then 1 else 0, fun _ _ _ => rfl⟩
  have hPP : ∀ i, (P i)ᵀ * P i = 1 := by
    intro i
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hP]
    rw [Finset.sum_eq_single ⟨i, a⟩]
    · simp
    · intro x _ hx
      simp [hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hDP : ∀ (A : Matrix (Σ i, n i) (Σ i, n i) k) (i : ι) (x : Σ i, n i) (a : n i),
      (A * P i : Matrix (Σ i, n i) (n i) k) x a = A x ⟨i, a⟩ := by
    intro A i x a
    rw [Matrix.mul_apply]
    simp [hP]
  have hV2 : ∀ i, F.Vminus (3 / Real.sqrt m)
        ((D (σ i) * P i : Matrix (Σ i, n i) (n i) k) * U i : Matrix (Σ i, n i) (c i) k) ≤
      F.Vminus (3 / Real.sqrt m)
        (D (σ i) * U' (σ i) : Matrix (Σ i, n i) (Σ i, c i) k) := by
    intro i
    refine Vminus_le_of_pad F _ _ _ id (fun b => (⟨i, b⟩ : Σ i, c i)) (fun _ => True)
      (fun _ => True) ?_ ?_
    · intro b b' _ _ hbb
      exact sigma_mk_injective hbb
    · intro x b
      rw [ite_eq_left trivial, one_mul, one_mul]
      show ((D (σ i) * P i : Matrix (Σ i, n i) (n i) k) * U i : Matrix (Σ i, n i) (c i) k) x b =
        (D (σ i) * U' (σ i) : Matrix (Σ i, n i) (Σ i, c i) k) x ⟨i, b⟩
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [hU', ite_eq_left rfl, Matrix.blockDiagonal'_apply_eq, hDP]
      · intro i' hi'
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hU', Matrix.blockDiagonal'_apply_ne U a b hi']
        simp
  have hE : ∀ i, ∃ E : Matrix (n i) (Σ i, n i) k,
      (D (σ i) * P i : Matrix (Σ i, n i) (n i) k).rank ≤
        (E * (D (σ i) * P i : Matrix (Σ i, n i) (n i) k) : Matrix (n i) (n i) k).rank :=
    fun i => exists_rank_compress _
  choose E hE using hE
  obtain ⟨Qf, hQf⟩ : ∃ Qf : ∀ i, Matrix (n i) (n i) k,
      ∀ i, Qf i = (E i * (D (σ i) * P i : Matrix (Σ i, n i) (n i) k) : Matrix (n i) (n i) k) :=
    ⟨fun i => E i * (D (σ i) * P i : Matrix (Σ i, n i) (n i) k), fun _ => rfl⟩
  have hV3 : ∀ i, F.Vminus (3 / Real.sqrt m) (Qf i * U i) ≤
      F.Vminus (3 / Real.sqrt m)
        ((D (σ i) * P i : Matrix (Σ i, n i) (n i) k) * U i : Matrix (Σ i, n i) (c i) k) := by
    intro i
    rw [hQf, Matrix.mul_assoc (E i)]
    exact Vminus_mul_le F _ (E i) _
  refine ⟨Qf, ?_, ?_⟩
  · -- Step 5a: ranks.
    have hQle : ∀ i, (Qf i).rank ≤ Fintype.card (n i) := fun i => Matrix.rank_le_card_width _
    have hYQ : ∀ i, (D (σ i) * P i : Matrix (Σ i, n i) (n i) k).rank ≤ (Qf i).rank := by
      intro i
      rw [hQf]
      exact hE i
    have hsumd : ∑ i, ((D (σ i)).rank + Fintype.card (n i)) ≤
        ∑ i, ((Qf i).rank + Fintype.card (Σ i, n i)) :=
      Finset.sum_le_sum fun i _ =>
        (rank_mul_sel _ _ (hPP i)).trans (Nat.add_le_add_right (hYQ i) _)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsumd
    have f1 : ∑ i, (D (σ i)).rank = Q'.rank :=
      (Equiv.sum_comp σ (fun j => (D j).rank)).trans hDrank
    have f2 : ∑ i, Fintype.card (n i) = Fintype.card (Σ i, n i) := Fintype.card_sigma.symm
    have f3 : ∑ _i : ι, Fintype.card (Σ i, n i) =
        Fintype.card ι * Fintype.card (Σ i, n i) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have f4 : Fintype.card ((Σ i, n i) × Fin (Fintype.card ι)) =
        Fintype.card ι * Fintype.card (Σ i, n i) := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
    have f5 : ∑ i, (Fintype.card (n i) - (Qf i).rank) + ∑ i, (Qf i).rank =
        Fintype.card (Σ i, n i) := by
      rw [← Finset.sum_add_distrib, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hQle i)
    omega
  · -- Step 5b: values.
    calc ∑ i, F.Vminus (3 / Real.sqrt m) (Qf i * U i)
        ≤ ∑ i, F.Vminus (3 / Real.sqrt m)
            (D (σ i) * U' (σ i) : Matrix (Σ i, n i) (Σ i, c i) k) :=
          Finset.sum_le_sum fun i _ => (hV3 i).trans (hV2 i)
      _ = ∑ j, F.Vminus (3 / Real.sqrt m) (D j * U' j : Matrix (Σ i, n i) (Σ i, c i) k) :=
          Equiv.sum_comp σ (fun j => F.Vminus (3 / Real.sqrt m)
            (D j * U' j : Matrix (Σ i, n i) (Σ i, c i) k))
      _ ≤ F.Vminus (3 / Real.sqrt m) (Q' * Matrix.blockDiagonal U' :
            Matrix ((Σ i, n i) × Fin (Fintype.card ι)) ((Σ i, c i) × Fin (Fintype.card ι)) k) :=
          hDV
      _ ≤ F.Vminus (3 / Real.sqrt m)
            (Q * Matrix.blockDiagonal' U : Matrix (Σ i, n i) (Σ i, c i) k) := hV1
      _ ≤ _ := hQV

end F82
end EpRigidity
