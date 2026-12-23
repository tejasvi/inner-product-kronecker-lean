import EpRigidity.F82.R1.Cor2

/-!
# The projection of Corollary 7.2

Section 7, proof of Corollary 7.2: "Let `r ∣ q` be a prime with `r ∤ m`, and put `s = q/r` and
`c_j = 2^j mod r ∈ {1, …, r-1}`. For `x ∈ ℤ_r^h` with binary digits `x_{i,t}`, let `X(x)` list, for each
coordinate `i` and each pair `(t, t')` of digit positions, the bit `x_{i,t}` with multiplicity `s c_{t+t'}`, and
let `Y(y)` list `y_{i,t'}` in the same positions. Then `⟨X(x), Y(y)⟩ = s ∑_{i,t,t'} c_{t+t'} x_{i,t} y_{i,t'} ≡
s ⟨x, y⟩ (mod q)`, so `IP_q(X(x), Y(y)) = f_r(x, y)`, with `k = h k₁` and `k₁ = s ∑_{t,t'} c_{t+t'} ≤ s(r-1)b²`. For other
`k`, take `h = ⌊k/k₁⌋` and fix the remaining coordinates to `0`."

* `Pos r s b h`: the positions `((i, t, t'), u)` with `u < s c_{t+t'}`; there are `h K71 r s b` of them
  (`card_Pos`), `K71 r s b = ∑_{t,t'} s c_{t+t'}`.
* `sigma71 f`: the projection `Fin k → Option (Fin (b h))` that places the positions at the start of `Fin k`
  (via `Fintype.equivFin`) and maps position `p` to the input bit `f p`; the remaining coordinates are `0`.
* `ipq_proj_iff`: `IP_{s r}(X(x), Y(y)) ↔ f_r(x, y)` for `X = proj (sigma71 bitX)`, `Y = proj (sigma71 bitY)`.
* `card_pre_sigma71`, `card_bitX_le`, `card_bitY_le`: every input bit has at most `b s r` preimages under
  `sigma71 bitX` and under `sigma71 bitY`.
-/

namespace EpRigidity.R1

open Finset

/-- `c_j = 2^j mod r`. -/
def cmul (r j : ℕ) : ℕ := 2 ^ j % r

/-- The positions `((i, t, t'), u)`, `u < s c_{t+t'}`. -/
abbrev Pos (r s b h : ℕ) := Σ z : Fin h × Fin b × Fin b, Fin (s * cmul r ((z.2.1 : ℕ) + z.2.2))

/-- The bit `x_{i,t}` of a position. -/
def bitX {r s b h : ℕ} (p : Pos r s b h) : Fin (b * h) := finProdFinEquiv (p.1.2.1, p.1.1)

/-- The bit `y_{i,t'}` of a position. -/
def bitY {r s b h : ℕ} (p : Pos r s b h) : Fin (b * h) := finProdFinEquiv (p.1.2.2, p.1.1)

/-- `k₁ = ∑_{t,t'} s c_{t+t'}`. -/
def K71 (r s b : ℕ) : ℕ := ∑ t : Fin b, ∑ t' : Fin b, s * cmul r ((t : ℕ) + t')

/-- The positions at the start of `Fin k`, mapped to the input bits by `f`; the other coordinates are `0`. -/
noncomputable def sigma71 (r s : ℕ) {b h k : ℕ} (f : Pos r s b h → Fin (b * h)) :
    Fin k → Option (Fin (b * h)) :=
  fun j => if hj : (j : ℕ) < Fintype.card (Pos r s b h) then
    some (f ((Fintype.equivFin (Pos r s b h)).symm ⟨j, hj⟩)) else none

theorem card_Pos (r s b h : ℕ) : Fintype.card (Pos r s b h) = h * K71 r s b := by
  rw [Fintype.card_sigma, Fintype.sum_prod_type]
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  rfl

theorem sum_pad {M : Type} [AddCommMonoid M] {N k : ℕ} (hN : N ≤ k) (f : Fin N → M) :
    ∑ j : Fin k, (if hj : (j : ℕ) < N then f ⟨j, hj⟩ else 0) = ∑ i : Fin N, f i := by
  have h1 : ∑ j : Fin k, (if hj : (j : ℕ) < N then f ⟨j, hj⟩ else 0) =
      ∑ j ∈ range k, (if hj : j < N then f ⟨j, hj⟩ else 0) :=
    Fin.sum_univ_eq_sum_range (fun j => if hj : j < N then f ⟨j, hj⟩ else 0) k
  have h2 : ∑ i : Fin N, f i = ∑ j ∈ range N, (if hj : j < N then f ⟨j, hj⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < N then f ⟨j, hj⟩ else 0) N]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left i.2]
  rw [h1, h2]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro j _ hjN
  rw [Finset.mem_range] at hjN
  rw [dite_eq_right hjN]

theorem proj_sigma71 {r s b h k : ℕ} (f : Pos r s b h → Fin (b * h)) (x : BVec (b * h)) (j : Fin k) :
    proj (sigma71 r s (k := k) f) x j = if hj : (j : ℕ) < Fintype.card (Pos r s b h) then
      x (f ((Fintype.equivFin (Pos r s b h)).symm ⟨j, hj⟩)) else 0 := by
  unfold proj sigma71
  split_ifs <;> rfl

theorem ip_proj_sigma71 {r s b h k : ℕ} (hk : Fintype.card (Pos r s b h) ≤ k) (x y : BVec (b * h)) :
    ip (proj (sigma71 r s (k := k) bitX) x) (proj (sigma71 r s (k := k) bitY) y) =
      ∑ p : Pos r s b h, (x (bitX p) : ℕ) * (y (bitY p) : ℕ) := by
  unfold ip
  rw [← Equiv.sum_comp (Fintype.equivFin (Pos r s b h)).symm, ← sum_pad hk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [proj_sigma71, proj_sigma71]
  split_ifs <;> rfl

theorem sum_Pos {M : Type} [AddCommMonoid M] {r s b h : ℕ} (F : Fin h × Fin b × Fin b → M) :
    ∑ p : Pos r s b h, F p.1 = ∑ z : Fin h × Fin b × Fin b, (s * cmul r ((z.2.1 : ℕ) + z.2.2)) • F z := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

theorem cmul_cast (r s j : ℕ) :
    ((s : ℕ) : ZMod (s * r)) * ((cmul r j : ℕ) : ZMod (s * r)) = (s : ZMod (s * r)) * 2 ^ j := by
  rw [← Nat.cast_mul]
  unfold cmul
  rw [← Nat.mul_mod_mul_left, ZMod.natCast_mod]
  push_cast
  ring

/-- **`IP_{s r}(X(x), Y(y)) = f_r(x, y)`.** -/
theorem ipq_proj_iff {r s b h k : ℕ} (hk : Fintype.card (Pos r s b h) ≤ k) (hs : 0 < s)
    (x y : BVec (b * h)) :
    IPq (s * r) (proj (sigma71 r s (k := k) bitX) x) (proj (sigma71 r s (k := k) bitY) y) ↔
      fR r x y := by
  unfold IPq fR
  rw [ip_proj_sigma71 hk]
  have hsum : ∑ p : Pos r s b h, (x (bitX p) : ℕ) * (y (bitY p) : ℕ) =
      ∑ z : Fin h × Fin b × Fin b, (s * cmul r ((z.2.1 : ℕ) + z.2.2)) •
        ((x (finProdFinEquiv (z.2.1, z.1)) : ℕ) * (y (finProdFinEquiv (z.2.2, z.1)) : ℕ)) :=
    sum_Pos (fun z => (x (finProdFinEquiv (z.2.1, z.1)) : ℕ) * (y (finProdFinEquiv (z.2.2, z.1)) : ℕ))
  rw [hsum]
  have hcast : ((∑ z : Fin h × Fin b × Fin b, (s * cmul r ((z.2.1 : ℕ) + z.2.2)) •
        ((x (finProdFinEquiv (z.2.1, z.1)) : ℕ) * (y (finProdFinEquiv (z.2.2, z.1)) : ℕ)) : ℕ) :
          ZMod (s * r)) =
      (s : ZMod (s * r)) * ((∑ i, decode x i * decode y i : ℕ) : ZMod (s * r)) := by
    rw [Nat.cast_sum]
    simp only [smul_eq_mul, Nat.cast_mul, cmul_cast]
    unfold decode
    push_cast
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    dsimp only
    rw [pow_add]
    ring
  rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, hcast,
    ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, Nat.mul_dvd_mul_iff_left hs]

/-- The preimages of an input bit `l` under `sigma71 f` correspond to the positions `p` with `f p = l`. -/
theorem card_pre_sigma71 {r s b h k : ℕ} (hk : Fintype.card (Pos r s b h) ≤ k)
    (f : Pos r s b h → Fin (b * h)) (l : Fin (b * h)) :
    (univ.filter fun j : Fin k => sigma71 r s f j = some l).card =
      (univ.filter fun p : Pos r s b h => f p = l).card := by
  rw [Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp (Fintype.equivFin (Pos r s b h)).symm, ← sum_pad hk]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold sigma71
  split_ifs <;> simp_all

theorem card_fiber_le {b h : ℕ} (g : Fin h × Fin b × Fin b → Fin (b * h)) (π : Fin h × Fin b × Fin b → Fin b)
    (hg : ∀ z z', g z = g z' → π z = π z' → z = z') (l : Fin (b * h)) :
    (univ.filter fun z => g z = l).card ≤ b := by
  have h := Finset.card_le_card_of_injOn π (s := univ.filter fun z => g z = l)
    (t := (univ : Finset (Fin b)))
    (fun z _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
      intro z hz z' hz' hzz
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz')).2
      exact hg z z' (h1.trans h2.symm) hzz)
  simpa using h

theorem card_bit_le {r s b h : ℕ} (hr : 0 < r) (f : Pos r s b h → Fin (b * h))
    (g : Fin h × Fin b × Fin b → Fin (b * h)) (hfg : ∀ p, f p = g p.1) (π : Fin h × Fin b × Fin b → Fin b)
    (hg : ∀ z z', g z = g z' → π z = π z' → z = z') (l : Fin (b * h)) :
    (univ.filter fun p : Pos r s b h => f p = l).card ≤ b * (s * r) := by
  rw [Finset.card_filter]
  have h1 : ∑ p : Pos r s b h, (if f p = l then 1 else 0) =
      ∑ z : Fin h × Fin b × Fin b, (s * cmul r ((z.2.1 : ℕ) + z.2.2)) • (if g z = l then 1 else 0) := by
    rw [← sum_Pos (fun z => if g z = l then 1 else 0)]
    exact Finset.sum_congr rfl fun p _ => by rw [hfg p]
  rw [h1]
  calc _ ≤ ∑ z : Fin h × Fin b × Fin b, (s * r) * (if g z = l then 1 else 0) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [smul_eq_mul]
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left _ (Nat.mod_lt _ hr).le
    _ = (s * r) * (univ.filter fun z : Fin h × Fin b × Fin b => g z = l).card := by
        rw [← Finset.mul_sum, Finset.card_filter]
    _ ≤ (s * r) * b := Nat.mul_le_mul_left _ (card_fiber_le g π hg l)
    _ = b * (s * r) := Nat.mul_comm _ _

theorem card_bitX_le {r s b h : ℕ} (hr : 0 < r) (l : Fin (b * h)) :
    (univ.filter fun p : Pos r s b h => bitX p = l).card ≤ b * (s * r) :=
  card_bit_le hr bitX (fun z => finProdFinEquiv (z.2.1, z.1)) (fun _ => rfl) (fun z => z.2.2)
    (fun z z' hgz h22 => by
      have h := finProdFinEquiv.injective hgz
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 (Prod.ext h.1 h22)) l

theorem card_bitY_le {r s b h : ℕ} (hr : 0 < r) (l : Fin (b * h)) :
    (univ.filter fun p : Pos r s b h => bitY p = l).card ≤ b * (s * r) :=
  card_bit_le hr bitY (fun z => finProdFinEquiv (z.2.2, z.1)) (fun _ => rfl) (fun z => z.2.1)
    (fun z z' hgz h21 => by
      have h := finProdFinEquiv.injective hgz
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 (Prod.ext h21 h.1)) l

end EpRigidity.R1
