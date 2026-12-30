module

public import B0191.Hyperlinear.HilbertSchmidt
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

namespace B0191.Spectral

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem hilbertSchmidtSq_diagonal_mul_sub_mul_diagonal (c e : n → ℂ) (W : Matrix n n ℂ) :
    hilbertSchmidtSq (diagonal c * W - W * diagonal e) =
      ∑ i, ∑ k, Complex.normSq (c i - e k) * Complex.normSq (W i k) := by
  unfold hilbertSchmidtSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (W i k), ← sub_mul, Complex.normSq_mul]

theorem conj_sub_conj_eq {U V : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hV : V ∈ unitaryGroup n ℂ) (D E : Matrix n n ℂ) :
    U * D * star U - V * E * star V = U * (D * (star U * V) - star U * V * E) * star V := by
  have hUU : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hVV : ∀ X : Matrix n n ℂ, X * V * star V = X := fun X => by
    rw [Matrix.mul_assoc, mem_unitaryGroup_iff.mp hV, Matrix.mul_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hUU, hVV, Matrix.one_mul]

theorem hilbertSchmidtSq_conj_sub_conj {U V : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hV : V ∈ unitaryGroup n ℂ) (D E : Matrix n n ℂ) :
    hilbertSchmidtSq (U * D * star U - V * E * star V) =
      hilbertSchmidtSq (D * (star U * V) - star U * V * E) := by
  rw [conj_sub_conj_eq hU hV,
    hilbertSchmidtSq_mul_unitary (U := star V) (conjTranspose_mem_unitaryGroup hV),
    hilbertSchmidtSq_unitary_mul hU]

theorem normSq_ofReal_sub_ofReal (r s : ℝ) :
    Complex.normSq ((r : ℂ) - (s : ℂ)) = (r - s) ^ 2 := by
  rw [← Complex.ofReal_sub, Complex.normSq_ofReal, sq]

theorem hilbertSchmidtSq_cfc_sub_cfc_le {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {L : NNReal} {g : ℝ → ℝ} (hg : LipschitzWith L g) :
    hilbertSchmidtSq (cfc g A - cfc g B) ≤ (L : ℝ) ^ 2 * hilbertSchmidtSq (A - B) := by
  have hU := hA.eigenvectorUnitary.2
  have hV := hB.eigenvectorUnitary.2
  have eA : A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star (hA.eigenvectorUnitary :
        Matrix n n ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  have eB : B = (hB.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((hB.eigenvalues i : ℝ) : ℂ)) * star (hB.eigenvectorUnitary :
        Matrix n n ℂ) := by
    conv_lhs => rw [hB.spectral_theorem]
    rfl
  have gA : cfc g A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ)) * star (hA.eigenvectorUnitary :
        Matrix n n ℂ) := by
    rw [hA.cfc_eq]
    rfl
  have gB : cfc g B = (hB.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((g (hB.eigenvalues i) : ℝ) : ℂ)) * star (hB.eigenvectorUnitary :
        Matrix n n ℂ) := by
    rw [hB.cfc_eq]
    rfl
  rw [gA, gB, hilbertSchmidtSq_conj_sub_conj hU hV,
    hilbertSchmidtSq_diagonal_mul_sub_mul_diagonal]
  conv_rhs => rw [eA, eB, hilbertSchmidtSq_conj_sub_conj hU hV,
    hilbertSchmidtSq_diagonal_mul_sub_mul_diagonal]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [normSq_ofReal_sub_ofReal, normSq_ofReal_sub_ofReal, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  have h := hg.dist_le_mul (hA.eigenvalues i) (hB.eigenvalues k)
  rw [Real.dist_eq, Real.dist_eq] at h
  rw [← sq_abs, ← sq_abs (hA.eigenvalues i - hB.eigenvalues k), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end B0191.Spectral
