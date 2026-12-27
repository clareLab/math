module

public import B0044.PartialShifts
public import B0164.Companion
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

namespace B0164

open B0044

variable {F : Type*} [Field F]

def successorMap (n : ℕ) (k : Fin n) : Option (Fin n) :=
  if h : k.val + 1 < n then some ⟨k.val + 1, h⟩ else none

theorem partialIterate_successorMap (n L : ℕ) (j : Fin n) :
    partialIterate (successorMap n) L j =
      if h : j.val + L < n then some ⟨j.val + L, h⟩ else none := by
  induction L with
  | zero => simp [partialIterate]
  | succ L ih =>
    simp only [partialIterate, ih]
    by_cases h : j.val + L < n
    · rw [dite_eq_left h, Option.bind_some]
      by_cases h' : j.val + L + 1 < n
      · rw [successorMap, dite_eq_left h', dite_eq_left (by omega)]
        exact congrArg some (Fin.ext (by dsimp only; omega))
      · rw [successorMap, dite_eq_right h', dite_eq_right (by omega)]
    · rw [dite_eq_right h, dite_eq_right (by omega), Option.bind_none]

def lowerShiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  partialMapMatrix F (successorMap n)

theorem lowerShiftMatrix_pow_apply (n L : ℕ) (i j : Fin n) :
    (lowerShiftMatrix n ^ L : Matrix (Fin n) (Fin n) F) i j =
      if i.val = j.val + L then 1 else 0 := by
  rw [lowerShiftMatrix, partialMapMatrix_pow, partialMapMatrix, Matrix.of_apply,
    partialIterate_successorMap]
  by_cases h : j.val + L < n
  · rw [dite_eq_left h]
    refine if_congr ?_ rfl rfl
    rw [Option.some_inj, Fin.ext_iff]
    constructor <;> intro h' <;> simp only at h' ⊢ <;> omega
  · rw [dite_eq_right h, ite_eq_right (by simp), ite_eq_right (by have := i.isLt; omega)]

theorem lowerShiftMatrix_pow_self (n : ℕ) :
    (lowerShiftMatrix n ^ n : Matrix (Fin n) (Fin n) F) = 0 := by
  ext i j
  rw [lowerShiftMatrix_pow_apply, Matrix.zero_apply, ite_eq_right (by have := i.isLt; omega)]

theorem lowerShiftMatrix_pow_pred_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    (lowerShiftMatrix n ^ (n - 1) : Matrix (Fin n) (Fin n) F) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h ⟨n - 1, by omega⟩) ⟨0, by omega⟩
  rw [lowerShiftMatrix_pow_apply, Matrix.zero_apply, ite_eq_left (by simp)] at h1
  exact one_ne_zero h1

theorem minpoly_eq_X_pow {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m F) (k : ℕ)
    (h0 : M ^ (k + 1) = 0) (h1 : M ^ k ≠ 0) : minpoly F M = Polynomial.X ^ (k + 1) := by
  have hdvd : minpoly F M ∣ Polynomial.X ^ (k + 1) :=
    minpoly.dvd F _ (by rw [map_pow, Polynomial.aeval_X, h0])
  obtain ⟨j, hj, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X _).mp hdvd
  have heq : minpoly F M = Polynomial.X ^ j :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic (Matrix.isIntegral _))
      (Polynomial.monic_X_pow j) hassoc
  have hzero : M ^ j = 0 := by
    have := minpoly.aeval F M
    rwa [heq, map_pow, Polynomial.aeval_X] at this
  rw [heq]
  by_contra hne
  have hlt : j < k + 1 := lt_of_le_of_ne hj fun h => hne (by rw [h])
  exact h1 (by rw [show k = j + (k - j) by omega, pow_add, hzero, zero_mul])

theorem rank_fromBlocks_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι ι F) :
    (Matrix.fromBlocks X 0 0 (0 : Matrix κ κ F)).rank = X.rank := by
  refine le_antisymm ?_ ?_
  · have h : Matrix.fromBlocks X 0 0 (0 : Matrix κ κ F) =
        Matrix.fromRows (1 : Matrix ι ι F) (0 : Matrix κ ι F) * X *
          Matrix.fromCols (1 : Matrix ι ι F) (0 : Matrix ι κ F) := by
      rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
      simp
    rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h : (Matrix.fromBlocks X 0 0 (0 : Matrix κ κ F)).submatrix Sum.inl Sum.inl = X := by
      ext i j
      rfl
    calc X.rank = ((Matrix.fromBlocks X 0 0 (0 : Matrix κ κ F)).submatrix Sum.inl
          Sum.inl).rank := by rw [h]
      _ ≤ _ := Matrix.rank_submatrix_le _ _ _

theorem odd_degree_centralizer_distance (F : Type*) [Field F] (q r : ℕ) (hq : 1 ≤ q)
    (hr : 1 ≤ r) {G : Matrix (Fin r) (Fin r) F} (hG : IsUnit G) (hG1 : IsUnit (G - 1)) :
    ∃ A B : Matrix (Fin (r * q * (q + 1) + (2 * q + 1))) (Fin (r * q * (q + 1) + (2 * q + 1))) F,
      minpoly F A = Polynomial.X ^ (2 * q + 1) ∧ IsUnit B ∧ (A * B - B * A).rank = r ∧
      ∀ B' : Matrix (Fin (r * q * (q + 1) + (2 * q + 1)))
        (Fin (r * q * (q + 1) + (2 * q + 1))) F,
        A * B' = B' * A → r * q * (q + 1) / 2 ≤ (B - B').rank := by
  obtain ⟨A, B, hA, hB, hAB, ⟨-, hlow⟩, -⟩ := invertible_centralizer_distance F q r hq hr hG hG1
  let e : Fin (r * q * (q + 1)) ⊕ Fin (2 * q + 1) ≃ Fin (r * q * (q + 1) + (2 * q + 1)) :=
    finSumFinEquiv
  have hA0 : A ^ (2 * q) = 0 := by
    have := minpoly.aeval F A
    rwa [hA, map_pow, Polynomial.aeval_X] at this
  have hpow0 : Matrix.fromBlocks A 0 0 (lowerShiftMatrix (2 * q + 1)) ^ (2 * q + 1) = 0 := by
    rw [Matrix.fromBlocks_diagonal_pow, pow_succ A, hA0, zero_mul, lowerShiftMatrix_pow_self,
      Matrix.fromBlocks_zero]
  have hpow1 : Matrix.fromBlocks A 0 0 (lowerShiftMatrix (2 * q + 1)) ^ (2 * q) ≠ 0 := by
    intro h
    rw [Matrix.fromBlocks_diagonal_pow] at h
    have h2 := congrArg Matrix.toBlocks₂₂ h
    rw [Matrix.toBlocks_fromBlocks₂₂] at h2
    exact lowerShiftMatrix_pow_pred_ne_zero (F := F) (2 * q + 1) (by omega) h2
  have hcomm₁ : Matrix.fromBlocks A 0 0 (lowerShiftMatrix (2 * q + 1)) *
      Matrix.fromBlocks B 0 0 1 - Matrix.fromBlocks B 0 0 1 *
        Matrix.fromBlocks A 0 0 (lowerShiftMatrix (2 * q + 1)) =
      Matrix.fromBlocks (A * B - B * A) 0 0 (0 : Matrix (Fin (2 * q + 1)) (Fin (2 * q + 1)) F) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp
  have hsub : ∀ M : Matrix (Fin (r * q * (q + 1)) ⊕ Fin (2 * q + 1))
      (Fin (r * q * (q + 1)) ⊕ Fin (2 * q + 1)) F, (M.submatrix e.symm e.symm).submatrix e e = M :=
    fun M => by rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  refine ⟨(Matrix.fromBlocks A 0 0 (lowerShiftMatrix (2 * q + 1))).submatrix e.symm e.symm,
    (Matrix.fromBlocks B 0 0 1).submatrix e.symm e.symm, ?_,
    isUnit_submatrix_equiv e.symm (isUnit_fromBlocks_zero hB isUnit_one), ?_, fun B' hB' => ?_⟩
  · have h := minpoly.algEquiv_eq (Matrix.reindexAlgEquiv F F e)
      (Matrix.fromBlocks A 0 0 (lowerShiftMatrix (2 * q + 1)))
    have he : Matrix.reindexAlgEquiv F F e
        (Matrix.fromBlocks A 0 0 (lowerShiftMatrix (2 * q + 1))) =
          (Matrix.fromBlocks A 0 0 (lowerShiftMatrix (2 * q + 1))).submatrix e.symm e.symm := by
      rw [Matrix.coe_reindexAlgEquiv]
      rfl
    rw [he, minpoly_eq_X_pow _ (2 * q) hpow0 hpow1] at h
    exact h
  · rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    have hs : ∀ X Y : Matrix (Fin (r * q * (q + 1)) ⊕ Fin (2 * q + 1))
        (Fin (r * q * (q + 1)) ⊕ Fin (2 * q + 1)) F,
        X.submatrix e.symm e.symm - Y.submatrix e.symm e.symm =
          (X - Y).submatrix e.symm e.symm := fun X Y => by
      ext i j
      rfl
    rw [hs, Matrix.rank_submatrix, hcomm₁, rank_fromBlocks_zero, hAB]
  · have hC : Matrix.fromBlocks A 0 0 (lowerShiftMatrix (2 * q + 1)) * B'.submatrix e e =
        B'.submatrix e e * Matrix.fromBlocks A 0 0 (lowerShiftMatrix (2 * q + 1)) := by
      have h2 := congrArg (fun Y => Y.submatrix e e) hB'
      rw [← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e,
        hsub] at h2
      exact h2
    have hC₁₁ : A * (B'.submatrix e e).toBlocks₁₁ = (B'.submatrix e e).toBlocks₁₁ * A := by
      have h := congrArg Matrix.toBlocks₁₁ hC
      rw [← Matrix.fromBlocks_toBlocks (B'.submatrix e e), Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
        Matrix.toBlocks_fromBlocks₁₁] at h
      simpa using h
    have h1 := hlow ⟨(B'.submatrix e e).toBlocks₁₁, hC₁₁, rfl⟩
    have h2 : (Matrix.fromBlocks B 0 0 1 - B'.submatrix e e).submatrix Sum.inl Sum.inl =
        B - (B'.submatrix e e).toBlocks₁₁ := by
      ext i j
      rfl
    have h3 : ((Matrix.fromBlocks B 0 0 1).submatrix e.symm e.symm - B').rank =
        (Matrix.fromBlocks B 0 0 1 - B'.submatrix e e).rank := by
      rw [← Matrix.rank_submatrix (Matrix.fromBlocks B 0 0 1 - B'.submatrix e e) e.symm e.symm]
      congr 1
      ext i j
      simp
    rw [h3]
    calc r * q * (q + 1) / 2 ≤ (B - (B'.submatrix e e).toBlocks₁₁).rank := h1
      _ = ((Matrix.fromBlocks B 0 0 1 - B'.submatrix e e).submatrix Sum.inl Sum.inl).rank := by
        rw [h2]
      _ ≤ _ := Matrix.rank_submatrix_le _ _ _

end B0164
