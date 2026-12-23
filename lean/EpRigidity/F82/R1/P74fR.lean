import EpRigidity.F82.R1.P73Dich

/-!
# Remark 7.4, first sentence: `f_r` has a linear-size `MOD_m ∘ AND_2` circuit when `r ∣ m`

Remark 7.4: "If `r ∣ m`, then `f_r` has a `MOD_m ∘ AND_2` circuit of linear size, so Theorem 7.1 needs `r ∤ m`".

With `b = ⌈log₂ r⌉` bits per coordinate and `x_{(t,i)}` the bit of weight `2^t` of coordinate `i`,
`∑_i x_i y_i = ∑_{i,t,t'} 2^{t+t'} (x_{(t,i)} ∧ y_{(t',i)})`, so the output gate
`[(m/r) ∑_{i,t,t'} 2^{t+t'} (x_{(t,i)} ∧ y_{(t',i)}) mod m ∈ {0}]` above the `b² h = b n` AND gates of fan-in at most `2` (in fact each is `x_{(t,i)} ∧ y_{(t',i)}`)
computes `f_r` (on all inputs, not only on valid encodings).  `rem74_fR` holds for every `m ≥ 2` and `r ∣ m`; the remark
is about prime `r`, for which `fR r` is the witness `f_r` of Theorem 7.1.
-/

namespace EpRigidity.R1

open Finset

/-- The gate index `(i, t, t')` of the circuit for `f_r`. -/
def fRIdx (b h : ℕ) : Fin (h * (b * b)) ≃ Fin h × Fin b × Fin b :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- The circuit `[(m/r) ∑_{i,t,t'} 2^{t+t'} (x_{(t,i)} ∧ y_{(t',i)}) mod m ∈ {0}]`. -/
noncomputable def fRCirc (m r b h : ℕ) : ModCirc (b * h) 0 m where
  nb := h * (b * b)
  bot j := .rect {x | x (finProdFinEquiv ((fRIdx b h j).2.1, (fRIdx b h j).1)) = 1}
    {y | y (finProdFinEquiv ((fRIdx b h j).2.2, (fRIdx b h j).1)) = 1}
  na := 0
  lvl g := g.elim0
  isAnd g := g.elim0
  inB g := g.elim0
  inA g := g.elim0
  inA_lt g := g.elim0
  a := Sum.elim (fun j => ((m / r : ℕ) : ℤ) * 2 ^ ((fRIdx b h j).2.1.val + (fRIdx b h j).2.2.val))
    (fun g => g.elim0)
  A := {0}

theorem rect2_isAndGate {n : ℕ} (a b : Fin n) :
    (BotGate.rect {x : BVec n | x a = 1} {y | y b = 1}).IsAndGate 2 :=
  ⟨{a}, {b}, by simp, fun x y => by
    show x a = 1 ∧ y b = 1 ↔ _
    simp only [Finset.mem_singleton, forall_eq]⟩

theorem fRCirc_Lint (m r b h : ℕ) (x y : BVec (b * h)) :
    (fRCirc m r b h).Lint x y = ((m / r : ℕ) : ℤ) * ((∑ i, decode x i * decode y i : ℕ) : ℤ) := by
  unfold ModCirc.Lint
  rw [Fintype.sum_sum_type]
  have h0 : ∀ F : Fin (fRCirc m r b h).na → ℤ, ∑ g, F g = 0 :=
    fun F => Finset.sum_eq_zero fun g _ => g.elim0
  rw [h0, add_zero]
  -- the target as a sum over the gate indices `(i, t, t')`
  have htarget : ((m / r : ℕ) : ℤ) * ((∑ i, decode x i * decode y i : ℕ) : ℤ) =
      ∑ τ : Fin h × Fin b × Fin b, ((m / r : ℕ) : ℤ) * 2 ^ (τ.2.1.val + τ.2.2.val) *
        (((x (finProdFinEquiv (τ.2.1, τ.1)) : ℕ) * (y (finProdFinEquiv (τ.2.2, τ.1)) : ℕ) : ℕ) : ℤ) := by
    simp only [Fintype.sum_prod_type]
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold decode
    rw [Finset.sum_mul_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    push_cast
    rw [pow_add]
    ring
  rw [htarget]
  refine Fintype.sum_equiv (fRIdx b h) _ _ fun j => ?_
  have hval : (fRCirc m r b h).val x y (Sum.inl j) ↔
      x (finProdFinEquiv ((fRIdx b h j).2.1, (fRIdx b h j).1)) = 1 ∧
        y (finProdFinEquiv ((fRIdx b h j).2.2, (fRIdx b h j).1)) = 1 := Iff.rfl
  have ha : (fRCirc m r b h).a (Sum.inl j) =
      ((m / r : ℕ) : ℤ) * 2 ^ ((fRIdx b h j).2.1.val + (fRIdx b h j).2.2.val) := rfl
  have hbit : ∀ u v : Fin 2, (((u : ℕ) * (v : ℕ) : ℕ) : ℤ) = if u = 1 ∧ v = 1 then 1 else 0 := by
    intro u v
    rcases fin2_cases u with hu | hu <;> rcases fin2_cases v with hv | hv <;> (rw [hu, hv]; decide)
  rw [ha, hbit]
  by_cases hj : x (finProdFinEquiv ((fRIdx b h j).2.1, (fRIdx b h j).1)) = 1 ∧
      y (finProdFinEquiv ((fRIdx b h j).2.2, (fRIdx b h j).1)) = 1
  · rw [ite_eq_left (hval.mpr hj), ite_eq_left hj]
  · rw [ite_eq_right (fun hh => hj (hval.mp hh)), ite_eq_right hj]

/-- **Remark 7.4, first sentence.**  If `r ∣ m`, then `f_r` on `b h`-bit encodings, `b = ⌈log₂ r⌉`, is computed
(on all inputs) by a `MOD_m ∘ AND_2` circuit with accepting set `{0}` and `h b² = b n` AND gates of fan-in at most `2`,
`n = b h` the number of input bits of each party: linear size in `n` for fixed `r`. -/
theorem rem74_fR (m r : ℕ) (hm : 2 ≤ m) (hrm : r ∣ m) (h : ℕ) :
    ∃ C : ModCirc (bitsPer r * h) 0 m, C.A = {0} ∧ C.IsModAnd 2 ∧
      C.nb = h * (bitsPer r * bitsPer r) ∧ (∀ c₀, C.InG c₀) ∧
      ∀ x y : BVec (bitsPer r * h), C.out x y ↔ fR r x y := by
  refine ⟨fRCirc m r (bitsPer r) h, rfl, ⟨rfl, fun j => rect2_isAndGate _ _⟩, rfl, fun c₀ _ => trivial,
    fun x y => ?_⟩
  unfold ModCirc.out
  rw [ModCirc.out_sum_eq]
  show (((fRCirc m r (bitsPer r) h).Lint x y : ℤ) : ZMod m) ∈ ({0} : Set (ZMod m)) ↔ fR r x y
  rw [Set.mem_singleton_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, fRCirc_Lint]
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hrm (by omega)
  have hmr : (m : ℤ) = ((m / r : ℕ) : ℤ) * (r : ℤ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hrm]
  have hpos : ((m / r : ℕ) : ℤ) ≠ 0 := by
    have : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) hr0
    exact_mod_cast this.ne'
  rw [hmr, mul_dvd_mul_iff_left hpos, Int.natCast_dvd_natCast]
  exact ⟨Nat.mod_eq_zero_of_dvd, Nat.dvd_of_mod_eq_zero⟩

/-- In particular the circuit of `rem74_fR` computes `f_r` on valid encodings, as in Theorem 7.1. -/
theorem rem74_fR_computes (m r : ℕ) (hm : 2 ≤ m) (hrm : r ∣ m) (h : ℕ) :
    ∃ C : ModCirc (bitsPer r * h) 0 m, C.A = {0} ∧ C.IsModAnd 2 ∧
      C.size = h * (bitsPer r * bitsPer r) + 1 ∧ (∀ c₀, C.InG c₀) ∧ C.Computes (ValidEnc r) (fR r) := by
  obtain ⟨C, hA, hAnd, hnb, hG, hout⟩ := rem74_fR m r hm hrm h
  refine ⟨C, hA, hAnd, ?_, hG, fun x y _ _ => hout x y⟩
  show C.nb + C.na + 1 = _
  rw [hAnd.1, hnb]

end EpRigidity.R1
