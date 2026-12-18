import EpRigidity.BSV.TheoremB1

/-!
# Paper I, Theorem B.1: the bound on `ℓ₂`

`ℓ₂ = ⌈log₂ max(G, N_cl)⌉` (`ell2`), where `G` and `N_cl` are the numbers of gates and clauses of a
column. Both are at most `idxBound = 8 (k+1)(2ℓ+1)(|R|+1) + 4 |C|`, where `|R|` is the number of
bits of a record and `|C|` the total size of the circuits (`card_GIdx_le`, `card_ClIdx_le`).

`ell2_le_log`: for `ℓ = n + c₁` and `|C| ≤ (n+2)^d`, `ℓ₂ ≤ c₂ log₂ n + c₂`, where `c₂` depends only on
the machine, `c₁` and `d` (`ell2Const`).

**Scope.** `ell2_le_log` assumes that the circuits have at most `(n+2)^d` gates in total. Such
circuits are constructed in `LocalCircuits.lean`, and `BridgeStd.lean` (`hyp_circuits_std`) proves
that they meet this bound.
-/

namespace EpRigidity.BSV

variable {k : ℕ} {M : TM k} {ℓ : ℕ}

/-- The total number of gates of the circuits `C_0, …, C_k`. -/
def circSize {I : Type} (C : Fin (k + 1) → Circuit I) : ℕ := ∑ m, (C m).size

/-- A constant of the machine with `|R| ≤ W (ℓ + 1)`. -/
def recW (M : TM k) : ℕ := (k + 1) * (2 * Fintype.card M.Q + 2 * Fintype.card M.Γ + 3)

theorem card_RecIdx : Fintype.card (RecIdx M ℓ) =
    (k + 1) * ℓ + 2 * Fintype.card M.Q + 2 * k * Fintype.card M.Γ + 2 * k := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_RecIdx_le : Fintype.card (RecIdx M ℓ) ≤ recW M * (ℓ + 1) := by
  rw [card_RecIdx]
  unfold recW
  have e : (k + 1) * (2 * Fintype.card M.Q + 2 * Fintype.card M.Γ + 3) * (ℓ + 1) =
      ((k + 1) * ℓ + 2 * Fintype.card M.Q + 2 * k * Fintype.card M.Γ + 2 * k) +
      ((k + 1) * (2 * Fintype.card M.Q + 2 * Fintype.card M.Γ + 2) * ℓ +
        2 * k * Fintype.card M.Q + 2 * Fintype.card M.Γ + k + 3) := by ring
  rw [e]
  exact Nat.le_add_right _ _

variable {C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)}

theorem card_sigma_size :
    Fintype.card (Σ m : Fin (k + 1), Fin (C m).size) = circSize C := by
  rw [Fintype.card_sigma]
  unfold circSize
  exact Finset.sum_congr rfl fun m _ => Fintype.card_fin _

theorem card_sigma_size4 :
    Fintype.card (Σ m : Fin (k + 1), Fin (C m).size × Bool × Bool) = 4 * circSize C := by
  rw [Fintype.card_sigma]
  unfold circSize
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem card_GIdx : Fintype.card (GIdx M ℓ C) = Fintype.card (RecIdx M ℓ) +
    ((k + 1) * (2 * ℓ - 1) + ((k + 1) * ((2 * ℓ - 1) * Fintype.card (RecIdx M ℓ)) +
      circSize C)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_sigma_size]

theorem card_ClIdx : Fintype.card (ClIdx M ℓ C) =
    (k + 1) * ((2 * ℓ - 1) * (Fintype.card (RecIdx M ℓ) * 4)) +
      ((k + 1) * ((2 * ℓ - 1) * 2) + (4 * circSize C + (k + 1))) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_sigma_size4]

/-- The bound on the numbers of gates and clauses of a column. -/
def idxBound (M : TM k) (ℓ : ℕ) (C : Fin (k + 1) → Circuit (RecIdx M ℓ ⊕ RecIdx M ℓ)) : ℕ :=
  8 * ((k + 1) * (2 * ℓ + 1) * (Fintype.card (RecIdx M ℓ) + 1)) + 4 * circSize C

/-- The four facts behind `card_GIdx_le` and `card_ClIdx_le`. -/
theorem idx_facts (R : ℕ) :
    R ≤ (k + 1) * (2 * ℓ + 1) * (R + 1) ∧
    (k + 1) * (2 * ℓ - 1) ≤ (k + 1) * (2 * ℓ + 1) * (R + 1) ∧
    (k + 1) * ((2 * ℓ - 1) * R) ≤ (k + 1) * (2 * ℓ + 1) * (R + 1) ∧
    k + 1 ≤ (k + 1) * (2 * ℓ + 1) * (R + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc R ≤ 1 * 1 * (R + 1) := by omega
      _ ≤ (k + 1) * (2 * ℓ + 1) * (R + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
  · calc (k + 1) * (2 * ℓ - 1) ≤ (k + 1) * (2 * ℓ + 1) * 1 := by
          rw [Nat.mul_one]; exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ (k + 1) * (2 * ℓ + 1) * (R + 1) := Nat.mul_le_mul_left _ (by omega)
  · calc (k + 1) * ((2 * ℓ - 1) * R) ≤ (k + 1) * ((2 * ℓ + 1) * (R + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = (k + 1) * (2 * ℓ + 1) * (R + 1) := by ring
  · calc k + 1 = (k + 1) * 1 * 1 := by ring
      _ ≤ (k + 1) * (2 * ℓ + 1) * (R + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

theorem card_GIdx_le : Fintype.card (GIdx M ℓ C) ≤ idxBound M ℓ C := by
  rw [card_GIdx]
  unfold idxBound
  obtain ⟨h1, h2, h3, -⟩ := idx_facts (k := k) (ℓ := ℓ) (Fintype.card (RecIdx M ℓ))
  omega

theorem card_ClIdx_le : Fintype.card (ClIdx M ℓ C) ≤ idxBound M ℓ C := by
  rw [card_ClIdx]
  unfold idxBound
  obtain ⟨-, h2, h3, h4⟩ := idx_facts (k := k) (ℓ := ℓ) (Fintype.card (RecIdx M ℓ))
  have e : (k + 1) * ((2 * ℓ - 1) * (Fintype.card (RecIdx M ℓ) * 4)) =
      4 * ((k + 1) * ((2 * ℓ - 1) * Fintype.card (RecIdx M ℓ))) := by ring
  have e' : (k + 1) * ((2 * ℓ - 1) * 2) = 2 * ((k + 1) * (2 * ℓ - 1)) := by ring
  rw [e, e']
  omega

theorem ell2_le_of_le_pow {t : ℕ} (h : idxBound M ℓ C ≤ 2 ^ t) : ell2 M ℓ C ≤ t :=
  Nat.clog_le_of_le_pow (max_le (le_trans card_GIdx_le h) (le_trans card_ClIdx_le h))

/-- The constant `c₂` of `ℓ₂ ≤ c₂ log₂ n + c₂`. -/
def ell2Const (M : TM k) (c₁ d : ℕ) : ℕ :=
  16 * (k + 1) * (recW M + 1) * (c₁ + 1) ^ 2 + 4 * 2 ^ d + (d + 2)

/-- **`ℓ₂ = O(log n)`**: for `ℓ = n + c₁` and circuits of total size at most `(n+2)^d`,
`ℓ₂ ≤ c₂ log₂ n + c₂`. -/
theorem ell2_le_log {c₁ d n : ℕ} {C : Fin (k + 1) → Circuit (RecIdx M (n + c₁) ⊕ RecIdx M (n + c₁))}
    (hS : circSize C ≤ (n + 2) ^ d) :
    ell2 M (n + c₁) C ≤ ell2Const M c₁ d * Nat.log 2 n + ell2Const M c₁ d := by
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 n := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ (L + 1) := ⟨_, rfl⟩
  rw [← hL]
  have hnu : n < u := by rw [hu, hL]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hu2 : 2 ≤ u := by
    rw [hu]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q, Q = 16 * (k + 1) * (recW M + 1) * (c₁ + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q, Q = 4 * 2 ^ d := ⟨_, rfl⟩
  -- `ℓ + 1 ≤ (c₁ + 1) u`
  have hℓ : n + c₁ + 1 ≤ (c₁ + 1) * u := by
    have : c₁ * 1 ≤ c₁ * u := Nat.mul_le_mul_left c₁ (by omega)
    calc n + c₁ + 1 ≤ c₁ * u + u := by omega
      _ = (c₁ + 1) * u := by ring
  have hR := card_RecIdx_le (M := M) (ℓ := n + c₁)
  have hR1 : Fintype.card (RecIdx M (n + c₁)) + 1 ≤ (recW M + 1) * ((c₁ + 1) * u) := by
    calc Fintype.card (RecIdx M (n + c₁)) + 1 ≤ recW M * (n + c₁ + 1) + (n + c₁ + 1) := by omega
      _ = (recW M + 1) * (n + c₁ + 1) := by ring
      _ ≤ (recW M + 1) * ((c₁ + 1) * u) := Nat.mul_le_mul_left _ hℓ
  have h2ℓ : 2 * (n + c₁) + 1 ≤ 2 * ((c₁ + 1) * u) := by omega
  have hP : (k + 1) * (2 * (n + c₁) + 1) * (Fintype.card (RecIdx M (n + c₁)) + 1) ≤
      (k + 1) * (2 * ((c₁ + 1) * u)) * ((recW M + 1) * ((c₁ + 1) * u)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h2ℓ) hR1
  have hS' : 4 * circSize C ≤ Q₂ * u ^ d := by
    have h1 : n + 2 ≤ 2 * u := by omega
    calc 4 * circSize C ≤ 4 * (n + 2) ^ d := Nat.mul_le_mul_left _ hS
      _ ≤ 4 * (2 * u) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 d)
      _ = Q₂ * u ^ d := by rw [hQ₂, mul_pow]; ring
  have htot : idxBound M (n + c₁) C ≤ Q₁ * u ^ 2 + Q₂ * u ^ d := by
    unfold idxBound
    calc 8 * ((k + 1) * (2 * (n + c₁) + 1) * (Fintype.card (RecIdx M (n + c₁)) + 1)) +
          4 * circSize C
        ≤ 8 * ((k + 1) * (2 * ((c₁ + 1) * u)) * ((recW M + 1) * ((c₁ + 1) * u))) + Q₂ * u ^ d :=
          Nat.add_le_add (Nat.mul_le_mul_left 8 hP) hS'
      _ = Q₁ * u ^ 2 + Q₂ * u ^ d := by rw [hQ₁]; ring
  have hmono : Q₁ * u ^ 2 + Q₂ * u ^ d ≤ (Q₁ + Q₂) * u ^ (d + 2) := by
    have h1 : u ^ 2 ≤ u ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : u ^ d ≤ u ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc Q₁ * u ^ 2 + Q₂ * u ^ d ≤ Q₁ * u ^ (d + 2) + Q₂ * u ^ (d + 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = (Q₁ + Q₂) * u ^ (d + 2) := by ring
  have hQ : Q₁ + Q₂ ≤ u ^ (Q₁ + Q₂) := by
    have h1 : Q₁ + Q₂ < 2 ^ (Q₁ + Q₂) := Nat.lt_two_pow_self
    exact le_trans h1.le (Nat.pow_le_pow_left hu2 _)
  have hfin : idxBound M (n + c₁) C ≤ 2 ^ ((L + 1) * (Q₁ + Q₂ + (d + 2))) := by
    calc idxBound M (n + c₁) C ≤ (Q₁ + Q₂) * u ^ (d + 2) := le_trans htot hmono
      _ ≤ u ^ (Q₁ + Q₂) * u ^ (d + 2) := Nat.mul_le_mul_right _ hQ
      _ = u ^ (Q₁ + Q₂ + (d + 2)) := (pow_add u _ _).symm
      _ = 2 ^ ((L + 1) * (Q₁ + Q₂ + (d + 2))) := by rw [hu, ← pow_mul]
  calc ell2 M (n + c₁) C ≤ (L + 1) * (Q₁ + Q₂ + (d + 2)) := ell2_le_of_le_pow hfin
    _ = ell2Const M c₁ d * L + ell2Const M c₁ d := by
      rw [hQ₁, hQ₂]; unfold ell2Const; ring

end EpRigidity.BSV
