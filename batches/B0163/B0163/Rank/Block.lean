module

public import B0163.Rank.Extension
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

namespace B0163

open Matrix

open scoped Kronecker

variable {k : Type*} [Field k]

theorem card_le_rank_of_mul_mul_eq_one {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    [DecidableEq ρ] (A : Matrix ι κ k) (S : Matrix ρ ι k) (T : Matrix κ ρ k)
    (h : S * A * T = 1) : Fintype.card ρ ≤ A.rank := by
  have h1 := Matrix.rank_one (n := ρ) (R := k)
  rw [← h] at h1
  rw [← h1]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {m n : o → Type*}
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)] (M : ∀ i, Matrix (m i) (n i) k) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  classical
  have hcard : Fintype.card (Σ i, Fin (M i).rank) = ∑ i, (M i).rank := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  apply le_antisymm
  · choose P Q hPQ using fun i => exists_rank_factor (M i)
    have e : blockDiagonal' M = blockDiagonal' P * blockDiagonal' Q := by
      rw [← blockDiagonal'_mul]
      exact congrArg blockDiagonal' (funext hPQ)
    rw [e, ← hcard]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)
  · choose S T hST using fun i => exists_mul_mul_eq_one (M i)
    have e : blockDiagonal' S * blockDiagonal' M * blockDiagonal' T = 1 := by
      rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
      exact congrArg blockDiagonal' (funext hST)
    rw [← hcard]
    exact card_le_rank_of_mul_mul_eq_one _ _ _ e

theorem rank_eq_sum_fiber {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ]
    (M : Matrix ι κ k) (p : ι → τ) (q : κ → τ) (h : ∀ i j, M i j ≠ 0 → p i = q j) :
    M.rank = ∑ s, (M.submatrix (Subtype.val : {i // p i = s} → ι)
      (Subtype.val : {j // q j = s} → κ)).rank := by
  classical
  have e : M.submatrix (Equiv.sigmaFiberEquiv p) (Equiv.sigmaFiberEquiv q) =
      blockDiagonal' fun s => M.submatrix (Subtype.val : {i // p i = s} → ι)
        (Subtype.val : {j // q j = s} → κ) := by
    ext ⟨s, i⟩ ⟨s', j⟩
    by_cases hs : s = s'
    · subst hs
      simp [blockDiagonal'_apply_eq, Equiv.sigmaFiberEquiv]
    · rw [blockDiagonal'_apply_ne _ _ _ hs]
      simp only [submatrix_apply, Equiv.sigmaFiberEquiv_apply]
      by_contra hne
      exact hs (i.2.symm.trans ((h _ _ hne).trans j.2))
  rw [← rank_blockDiagonal', ← e, rank_submatrix]

theorem rank_blockDiagonal {o m n : Type*} [Fintype o] [DecidableEq o] [Fintype m] [Fintype n]
    (M : o → Matrix m n k) : (blockDiagonal M).rank = ∑ i, (M i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' M]
  exact rank_submatrix _ ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)
    ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

variable {a m n : Type*} [Fintype a] [DecidableEq a] [Fintype m] [Fintype n]

omit [Fintype a] [Fintype m] [Fintype n] in
theorem one_kronecker_eq_submatrix (F : Matrix m n k) :
    (1 : Matrix a a k) ⊗ₖ F = (blockDiagonal fun _ : a => F).submatrix Prod.swap Prod.swap := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp [blockDiagonal_apply, Matrix.one_apply]

theorem rank_one_kronecker (F : Matrix m n k) :
    ((1 : Matrix a a k) ⊗ₖ F).rank = Fintype.card a * F.rank := by
  have h := rank_submatrix (blockDiagonal fun _ : a => F) (Equiv.prodComm a m)
    (Equiv.prodComm a n)
  simp only [Equiv.coe_prodComm] at h
  rw [one_kronecker_eq_submatrix, h, rank_blockDiagonal]
  simp

omit [Fintype n] in
theorem kronecker_one_mul_one_kronecker [DecidableEq m] (S : Matrix a a k) (F : Matrix m n k) :
    S ⊗ₖ F = (S ⊗ₖ (1 : Matrix m m k)) * ((1 : Matrix a a k) ⊗ₖ F) := by
  rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

def unitsKroneckerOne [DecidableEq m] (S : GL a k) : GL (a × m) k :=
  ⟨(S : Matrix a a k) ⊗ₖ (1 : Matrix m m k), ((S⁻¹ : GL a k) : Matrix a a k) ⊗ₖ (1 : Matrix m m k),
    by rw [← mul_kronecker_mul, Units.mul_inv, Matrix.mul_one, one_kronecker_one],
    by rw [← mul_kronecker_mul, Units.inv_mul, Matrix.mul_one, one_kronecker_one]⟩

theorem unitsKroneckerOne_val [DecidableEq m] (S : GL a k) :
    ((unitsKroneckerOne S : GL (a × m) k) : Matrix (a × m) (a × m) k) =
      (S : Matrix a a k) ⊗ₖ (1 : Matrix m m k) :=
  rfl

theorem rank_units_kronecker [DecidableEq m] (S : GL a k) (F : Matrix m n k) :
    ((S : Matrix a a k) ⊗ₖ F).rank = Fintype.card a * F.rank := by
  rw [kronecker_one_mul_one_kronecker, ← unitsKroneckerOne_val, rank_units_mul,
    rank_one_kronecker]

theorem single_kronecker_one_mul_apply {m' : Type*} [Fintype m'] [DecidableEq m]
    (X : Matrix (a × m') (a × m) k) (p q : a) (x y : a) (i : m') (j : m) :
    (X * (Matrix.single p q (1 : k) ⊗ₖ (1 : Matrix m m k))) (x, i) (y, j) =
      if q = y then X (x, i) (p, j) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hq : q = y
  · subst hq
    rw [ite_eq_left rfl, Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [hl]
      · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun l _ => ?_
    simp [hq]

omit [Fintype m] in
theorem single_kronecker_one_mul_apply' {m' : Type*} [Fintype m'] [DecidableEq m']
    (X : Matrix (a × m') (a × m) k) (p q : a) (x y : a) (i : m') (j : m) :
    ((Matrix.single p q (1 : k) ⊗ₖ (1 : Matrix m' m' k)) * X) (x, i) (y, j) =
      if x = p then X (q, i) (y, j) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hp : x = p
  · subst hp
    rw [ite_eq_left rfl, Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun l _ => ?_
    simp [Ne.symm hp]

theorem exists_eq_one_kronecker {m' : Type*} [Fintype m'] [DecidableEq m'] [DecidableEq m]
    (X : Matrix (a × m') (a × m) k)
    (hX : ∀ M : Matrix a a k, X * (M ⊗ₖ (1 : Matrix m m k)) = (M ⊗ₖ (1 : Matrix m' m' k)) * X) :
    ∃ F : Matrix m' m k, X = (1 : Matrix a a k) ⊗ₖ F := by
  rcases isEmpty_or_nonempty a with ha | ⟨⟨a₀⟩⟩
  · exact ⟨0, Matrix.ext fun x => isEmptyElim x.1⟩
  refine ⟨fun i j => X (a₀, i) (a₀, j), Matrix.ext fun ⟨x, i⟩ ⟨y, j⟩ => ?_⟩
  show X (x, i) (y, j) = (1 : Matrix a a k) x y * X (a₀, i) (a₀, j)
  rw [Matrix.one_apply]
  have key : ∀ p q, ∀ x y i j, (if q = y then X (x, i) (p, j) else 0) =
      if x = p then X (q, i) (y, j) else 0 := by
    intro p q x y i j
    rw [← single_kronecker_one_mul_apply, ← single_kronecker_one_mul_apply', hX]
  by_cases hxy : x = y
  · subst hxy
    have := key x a₀ x a₀ i j
    simp only [ite_true] at this
    rw [ite_eq_left rfl, one_mul, this]
  · have := key y y x y i j
    simp only [ite_true, ite_eq_right hxy] at this
    rw [ite_eq_right hxy, zero_mul, this]

theorem exists_eq_units_kronecker {m' : Type*} [Fintype m'] [DecidableEq m'] [DecidableEq m]
    (X : Matrix (a × m') (a × m) k) (Q : GL a k)
    (hX : ∀ M : Matrix a a k, X * (M ⊗ₖ (1 : Matrix m m k)) =
      (((Q : Matrix a a k) * M * ((Q⁻¹ : GL a k) : Matrix a a k)) ⊗ₖ (1 : Matrix m' m' k)) * X) :
    ∃ F : Matrix m' m k, X = (Q : Matrix a a k) ⊗ₖ F := by
  set Y := ((Q⁻¹ : GL a k) : Matrix a a k) ⊗ₖ (1 : Matrix m' m' k) * X with hY
  have hYc : ∀ M : Matrix a a k, Y * (M ⊗ₖ (1 : Matrix m m k)) =
      (M ⊗ₖ (1 : Matrix m' m' k)) * Y := by
    intro M
    have e : ((Q⁻¹ : GL a k) : Matrix a a k) * ((Q : Matrix a a k) * M *
        ((Q⁻¹ : GL a k) : Matrix a a k)) = M * ((Q⁻¹ : GL a k) : Matrix a a k) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    calc Y * (M ⊗ₖ (1 : Matrix m m k)) =
        (((Q⁻¹ : GL a k) : Matrix a a k) ⊗ₖ (1 : Matrix m' m' k)) *
          (X * (M ⊗ₖ (1 : Matrix m m k))) := by rw [hY, Matrix.mul_assoc]
      _ = ((((Q⁻¹ : GL a k) : Matrix a a k) * ((Q : Matrix a a k) * M *
          ((Q⁻¹ : GL a k) : Matrix a a k))) ⊗ₖ ((1 : Matrix m' m' k) * 1)) * X := by
        rw [hX, ← Matrix.mul_assoc, ← mul_kronecker_mul]
      _ = (M ⊗ₖ (1 : Matrix m' m' k)) * Y := by
        rw [e, mul_kronecker_mul, hY, Matrix.mul_assoc]
  obtain ⟨F, hF⟩ := exists_eq_one_kronecker Y hYc
  refine ⟨F, ?_⟩
  have h1 : X = ((Q : Matrix a a k) ⊗ₖ (1 : Matrix m' m' k)) * Y := by
    rw [hY, ← Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, Matrix.one_mul,
      one_kronecker_one, Matrix.one_mul]
  rw [h1, hF, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

omit [Fintype m] in
theorem kronecker_left_cancel {m' : Type*} [Nonempty a] (Q : GL a k) (F F' : Matrix m' m k)
    (h : (Q : Matrix a a k) ⊗ₖ F = (Q : Matrix a a k) ⊗ₖ F') : F = F' := by
  obtain ⟨x⟩ := ‹Nonempty a›
  have hQ : ∃ y, (Q : Matrix a a k) x y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := congrFun (congrFun (Units.mul_inv Q) x) x
    rw [Matrix.mul_apply] at h1
    simp only [hcon, zero_mul, Finset.sum_const_zero, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  obtain ⟨y, hy⟩ := hQ
  ext i j
  have := congrFun (congrFun h (x, i)) (y, j)
  rw [kronecker_apply, kronecker_apply] at this
  exact mul_left_cancel₀ hy this

def unitsKronecker {b : Type*} [Fintype b] [DecidableEq b] (P : GL a k) (T : GL b k) :
    GL (a × b) k :=
  ⟨(P : Matrix a a k) ⊗ₖ (T : Matrix b b k),
    ((P⁻¹ : GL a k) : Matrix a a k) ⊗ₖ ((T⁻¹ : GL b k) : Matrix b b k),
    by rw [← mul_kronecker_mul, Units.mul_inv, Units.mul_inv, one_kronecker_one],
    by rw [← mul_kronecker_mul, Units.inv_mul, Units.inv_mul, one_kronecker_one]⟩

theorem unitsKronecker_val {b : Type*} [Fintype b] [DecidableEq b] (P : GL a k) (T : GL b k) :
    ((unitsKronecker P T : GL (a × b) k) : Matrix (a × b) (a × b) k) =
      (P : Matrix a a k) ⊗ₖ (T : Matrix b b k) :=
  rfl

noncomputable def nullityAddCorank' {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ k) : ℕ :=
  (Fintype.card κ - A.rank) + (Fintype.card ι - A.rank)

theorem nullityAddCorank'_one_kronecker {m' : Type*} [Fintype m'] (J : Matrix m' m k) :
    nullityAddCorank' ((1 : Matrix a a k) ⊗ₖ J) = Fintype.card a * nullityAddCorank' J := by
  have h1 := J.rank_le_card_width
  have h2 := J.rank_le_card_height
  unfold nullityAddCorank'
  rw [rank_one_kronecker, Fintype.card_prod, Fintype.card_prod, mul_add, Nat.mul_sub,
    Nat.mul_sub]

theorem nullityAddCorank'_units_kronecker [DecidableEq m]
    (P : GL a k) (F : Matrix m m k) :
    nullityAddCorank' ((P : Matrix a a k) ⊗ₖ F) = Fintype.card a * nullityAddCorank' F := by
  unfold nullityAddCorank'
  rw [rank_units_kronecker, Fintype.card_prod, mul_add, Nat.mul_sub]

omit [Fintype a] [DecidableEq a] in
theorem kronecker_sub' {b c : Type*} (P : Matrix a a k) (X Y : Matrix b c k) :
    P ⊗ₖ (X - Y) = P ⊗ₖ X - P ⊗ₖ Y := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [mul_sub]

omit [Fintype a] [DecidableEq a] in
theorem kronecker_smul' {b c : Type*} (P : Matrix a a k) (z : k) (X : Matrix b c k) :
    P ⊗ₖ (z • X) = z • (P ⊗ₖ X) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [mul_left_comm]

omit [Fintype a] [DecidableEq a] in
theorem smul_kronecker' {b c : Type*} (P : Matrix a a k) (z : k) (X : Matrix b c k) :
    (z • P) ⊗ₖ X = z • (P ⊗ₖ X) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [mul_assoc]

end B0163
