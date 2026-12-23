module

public import B0077.Determinant.Moments
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace B0077

open Finset Matrix

variable {r : ℕ}

theorem exists_orthogonal_diagonalization {P : Matrix (Fin r) (Fin r) ℝ} (hP : Pᵀ = P) :
    ∃ (U : Matrix (Fin r) (Fin r) ℝ) (μ : Fin r → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      P = U * diagonal μ * Uᵀ := by
  have hH : P.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hP]
  set U : Matrix (Fin r) (Fin r) ℝ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    with hUdef
  have hU1 : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hU2 : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hPU : P * U = U * diagonal hH.eigenvalues := by
    ext i a
    have h := congrFun (hH.mulVec_eigenvectorBasis a) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [hUdef, IsHermitian.eigenvectorUnitary_apply]
    rw [h, mul_comm]
  refine ⟨U, hH.eigenvalues, hU1, hU2, ?_⟩
  rw [← hPU, Matrix.mul_assoc, hU2, Matrix.mul_one]

theorem eigenvalue_eq_zero_or_one {P U : Matrix (Fin r) (Fin r) ℝ} {μ : Fin r → ℝ}
    (hU1 : Uᵀ * U = 1) (hPU : P = U * diagonal μ * Uᵀ) (hPP : P * P = P) (a : Fin r) :
    μ a = 0 ∨ μ a = 1 := by
  have key : ∀ M : Matrix (Fin r) (Fin r) ℝ, Uᵀ * (U * M * Uᵀ) * U = M := by
    intro M
    rw [show Uᵀ * (U * M * Uᵀ) * U = (Uᵀ * U) * M * (Uᵀ * U) by simp only [Matrix.mul_assoc],
      hU1, Matrix.one_mul, Matrix.mul_one]
  have hsq : P * P = U * (diagonal μ * diagonal μ) * Uᵀ := by
    rw [hPU, show U * diagonal μ * Uᵀ * (U * diagonal μ * Uᵀ) =
      U * diagonal μ * (Uᵀ * U) * diagonal μ * Uᵀ by simp only [Matrix.mul_assoc], hU1,
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hD : diagonal μ * diagonal μ = diagonal μ := by
    rw [← key (diagonal μ * diagonal μ), ← hsq, hPP, hPU, key]
  have h := congrFun (congrFun hD a) a
  rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h
  have h' : μ a * (μ a - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

theorem trace_eq_sum_eigenvalues {P U : Matrix (Fin r) (Fin r) ℝ} {μ : Fin r → ℝ}
    (hU1 : Uᵀ * U = 1) (hPU : P = U * diagonal μ * Uᵀ) : P.trace = ∑ a, μ a := by
  rw [hPU, trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, trace_diagonal]

theorem dotProduct_mulVec_eq_sum {P U : Matrix (Fin r) (Fin r) ℝ} {μ : Fin r → ℝ}
    (hPU : P = U * diagonal μ * Uᵀ) (s : Fin r → ℝ) :
    s ⬝ᵥ (P *ᵥ s) = ∑ a, μ a * (Uᵀ *ᵥ s) a ^ 2 := by
  rw [hPU, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mulVec_diagonal]
  ring

theorem dotProduct_mulVec_self {U : Matrix (Fin r) (Fin r) ℝ} (hU1 : Uᵀ * U = 1)
    (z : Fin r → ℝ) : (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = z ⬝ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU1, one_mulVec]

theorem expectation_quadraticForm {P : Matrix (Fin r) (Fin r) ℝ} (hP : Pᵀ = P) :
    expectation rademacherWeight (fun x => (fun i => rademacherValue (x i)) ⬝ᵥ
      (P *ᵥ fun i => rademacherValue (x i))) = P.trace := by
  obtain ⟨U, μ, hU1, -, hPU⟩ := exists_orthogonal_diagonalization hP
  simp only [dotProduct_mulVec_eq_sum hPU]
  rw [expectation_sum, trace_eq_sum_eigenvalues hU1 hPU]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [expectation_const_mul]
  have h : (fun x : Fin r → Fin 2 => (Uᵀ *ᵥ fun i => rademacherValue (x i)) a ^ 2) =
      fun x => (∑ i, U i a * rademacherValue (x i)) ^ 2 := by
    funext x
    simp [mulVec, dotProduct]
  rw [h, expectation_rademacher_linear_sq]
  have hcol : ∑ i, U i a ^ 2 = 1 := by
    have h := congrFun (congrFun hU1 a) a
    rw [Matrix.mul_apply, one_apply_eq] at h
    simpa [sq] using h
  rw [hcol, mul_one]

theorem expectation_quadraticForm_pow_le {P : Matrix (Fin r) (Fin r) ℝ} (hP : Pᵀ = P)
    (hPP : P * P = P) {k : ℕ} (hk : k ≤ 4) :
    expectation rademacherWeight (fun x => ((fun i => rademacherValue (x i)) ⬝ᵥ
      (P *ᵥ fun i => rademacherValue (x i))) ^ k) ≤ ∏ t ∈ range k, (P.trace + 2 * t) := by
  obtain ⟨U, μ, hU1, -, hPU⟩ := exists_orthogonal_diagonalization hP
  have hμ := eigenvalue_eq_zero_or_one hU1 hPU hPP
  have hμ2 : ∀ a, μ a ^ 2 = μ a := fun a => by rcases hμ a with h | h <;> rw [h] <;> norm_num
  set s : (Fin r → Fin 2) → Fin r → ℝ := fun x i => rademacherValue (x i)
  set h : (Fin r → Fin 5) → Fin r → ℝ :=
    fun γ => U *ᵥ fun a => μ a * gaussHermiteNode (γ a) with hh
  have hdf : (0 : ℝ) < (2 * k - 1).doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos _
  have hA : ∀ x, ((2 * k - 1).doubleFactorial : ℝ) * (s x ⬝ᵥ (P *ᵥ s x)) ^ k =
      expectation gaussHermiteWeight (fun γ => (∑ i, h γ i * rademacherValue (x i)) ^ (2 * k)) := by
    intro x
    have e : ∀ γ, ∑ i, h γ i * rademacherValue (x i) =
        ∑ a, (μ a * (Uᵀ *ᵥ s x) a) * gaussHermiteNode (γ a) := by
      intro γ
      have : ∑ i, h γ i * rademacherValue (x i) = s x ⬝ᵥ h γ := by
        rw [dotProduct]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this, hh, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [e]
    rw [expectation_linear_pow_eq (N := 8) le_rfl (fun i hi => sum_gaussHermiteWeight_mul_pow hi)
      _ (by omega), gaussianMoment_two_mul, dotProduct_mulVec_eq_sum hPU]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, hμ2]
  have hB : ∀ γ, expectation rademacherWeight
      (fun x => (∑ i, h γ i * rademacherValue (x i)) ^ (2 * k)) ≤
      ((2 * k - 1).doubleFactorial : ℝ) * (∑ a, μ a * gaussHermiteNode (γ a) ^ 2) ^ k := by
    intro γ
    refine (expectation_rademacher_linear_pow_le (h γ) (by omega)).trans_eq ?_
    rw [gaussianMoment_two_mul]
    congr 2
    have : ∑ i, h γ i ^ 2 = h γ ⬝ᵥ h γ := by
      rw [dotProduct]
      exact Finset.sum_congr rfl fun i _ => sq _
    rw [this, hh, dotProduct_mulVec_self hU1, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hμ2 a
    rw [sq] at this
    calc μ a * gaussHermiteNode (γ a) * (μ a * gaussHermiteNode (γ a)) =
        (μ a * μ a) * gaussHermiteNode (γ a) ^ 2 := by ring
      _ = _ := by rw [this]
  have hC := expectation_sum_sq_pow (fun i hi => sum_gaussHermiteWeight_mul_pow hi) μ hμ hk
  rw [← trace_eq_sum_eigenvalues hU1 hPU] at hC
  refine le_of_mul_le_mul_left ?_ hdf
  calc ((2 * k - 1).doubleFactorial : ℝ) *
        expectation rademacherWeight (fun x => (s x ⬝ᵥ (P *ᵥ s x)) ^ k)
      = expectation rademacherWeight (fun x => expectation gaussHermiteWeight
          (fun γ => (∑ i, h γ i * rademacherValue (x i)) ^ (2 * k))) := by
        rw [← expectation_const_mul]
        simp only [hA]
    _ = expectation gaussHermiteWeight (fun γ => expectation rademacherWeight
          (fun x => (∑ i, h γ i * rademacherValue (x i)) ^ (2 * k))) := expectation_comm _ _ _
    _ ≤ expectation gaussHermiteWeight (fun γ =>
          ((2 * k - 1).doubleFactorial : ℝ) * (∑ a, μ a * gaussHermiteNode (γ a) ^ 2) ^ k) :=
        expectation_mono gaussHermiteWeight_nonneg hB
    _ = _ := by rw [expectation_const_mul, hC]

end B0077
