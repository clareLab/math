module

public import B0149.Qutrit.RealInequality
public import B0149.Qutrit.Weyl
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace B0149

open Matrix B0059 B0059.Statements Statements
open scoped ComplexOrder

noncomputable section

theorem exists_eigenvalue_data {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.PosSemidef) :
    ∃ l : n → ℝ, (∀ ρ, 0 ≤ l ρ) ∧ ((∑ ρ, l ρ : ℝ) : ℂ) = H.trace ∧
      ((∑ ρ, l ρ ^ 2 : ℝ) : ℂ) = (H * H).trace ∧
      ∀ ρ, ∃ v : n → ℂ, sqNorm v = 1 ∧ star v ⬝ᵥ (H *ᵥ v) = (l ρ : ℂ) := by
  obtain ⟨l, hl0, U, hU1, hHU⟩ : ∃ l : n → ℝ, (∀ ρ, 0 ≤ l ρ) ∧ ∃ U : Matrix n n ℂ,
      star U * U = 1 ∧ H = U * diagonal (fun ρ => (l ρ : ℂ)) * star U := by
    refine ⟨hH.isHermitian.eigenvalues, hH.eigenvalues_nonneg, _,
      Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary, ?_⟩
    have h := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hDU : star U * H * U = diagonal (fun ρ => (l ρ : ℂ)) := by
    rw [hHU]
    calc star U * (U * diagonal (fun ρ => (l ρ : ℂ)) * star U) * U =
        (star U * U) * diagonal (fun ρ => (l ρ : ℂ)) * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun ρ => (l ρ : ℂ)) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have htrace : ∀ M : Matrix n n ℂ, (U * M * star U).trace = M.trace := by
    intro M
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have hHH : H * H = U * (diagonal (fun ρ => (l ρ : ℂ)) * diagonal (fun ρ => (l ρ : ℂ))) *
      star U := by
    rw [hHU]
    calc U * diagonal (fun ρ => (l ρ : ℂ)) * star U * (U * diagonal (fun ρ => (l ρ : ℂ)) *
          star U) = U * diagonal (fun ρ => (l ρ : ℂ)) * (star U * U) *
            diagonal (fun ρ => (l ρ : ℂ)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun ρ => (l ρ : ℂ)) * diagonal (fun ρ => (l ρ : ℂ))) * star U := by
          rw [hU1]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨l, hl0, ?_, ?_, fun ρ => ?_⟩
  · rw [hHU, htrace, Matrix.trace_diagonal, Complex.ofReal_sum]
  · rw [hHH, htrace, diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_sum]
    push_cast
    exact Finset.sum_congr rfl fun ρ _ => sq _
  · refine ⟨fun i => U i ρ, ?_, ?_⟩
    · have h := congrFun (congrFun hU1 ρ) ρ
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      apply Complex.ofReal_injective
      rw [sqNorm, Complex.ofReal_sum, Complex.ofReal_one, ← h]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.star_apply, star_mul_self_eq]
    · have hq : star (fun i => U i ρ) ⬝ᵥ (H *ᵥ fun i => U i ρ) = (star U * H * U) ρ ρ := by
        simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.star_apply, Pi.star_apply,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => by ring)
      rw [hq, hDU, diagonal_apply_eq]

theorem trace_gram_qutritCombination (p : Fin 3 → ℂ) :
    ((qutritCombination p)ᴴ * qutritCombination p).trace = ((3 * ∑ j, ‖p j‖ ^ 2 : ℝ) : ℂ) := by
  rw [← frobeniusNormSq_eq_trace, frobeniusNormSq_qutritCombination]

theorem trace_gram_sq_qutritCombination (p : Fin 3 → ℂ) :
    (((qutritCombination p)ᴴ * qutritCombination p) *
        ((qutritCombination p)ᴴ * qutritCombination p)).trace =
      ((3 * (2 * (∑ j, ‖p j‖ ^ 2) ^ 2 - ∑ j, (‖p j‖ ^ 2) ^ 2) : ℝ) : ℂ) := by
  have hH : ((qutritCombination p)ᴴ * qutritCombination p)ᴴ =
      (qutritCombination p)ᴴ * qutritCombination p := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [show ((qutritCombination p)ᴴ * qutritCombination p) *
      ((qutritCombination p)ᴴ * qutritCombination p) =
      ((qutritCombination p)ᴴ * qutritCombination p)ᴴ *
      ((qutritCombination p)ᴴ * qutritCombination p) by rw [hH],
    ← frobeniusNormSq_eq_trace, frobeniusNormSq, sum_norm_gram_sq]

theorem exists_unit_vector_qutritCombination (p : Fin 3 → ℂ) :
    ∃ v : Fin 3 → ℂ, sqNorm v = 1 ∧
      14 / 25 * (∑ j, ‖p j‖) ^ 2 ≤ sqNorm (qutritCombination p *ᵥ v) := by
  obtain ⟨l, hl0, htr, htr2, hvec⟩ := exists_eigenvalue_data
    ((qutritCombination p)ᴴ * qutritCombination p)
    (posSemidef_conjTranspose_mul_self (qutritCombination p))
  rw [trace_gram_qutritCombination] at htr
  rw [trace_gram_sq_qutritCombination] at htr2
  have h1 := Complex.ofReal_injective htr
  have h2 := Complex.ofReal_injective htr2
  simp only [Fin.sum_univ_three] at h1 h2
  have hb := eigenvalue_bound_homogeneous ‖p 0‖ ‖p 1‖ ‖p 2‖ (l 0) (l 1) (l 2) (hl0 0) (hl0 1)
    (hl0 2) (by linear_combination h1) (by linear_combination h2)
  have hval : ∀ ρ, 14 / 25 * (‖p 0‖ + ‖p 1‖ + ‖p 2‖) ^ 2 ≤ l ρ →
      ∃ v : Fin 3 → ℂ, sqNorm v = 1 ∧
        14 / 25 * (∑ j, ‖p j‖) ^ 2 ≤ sqNorm (qutritCombination p *ᵥ v) := by
    intro ρ hρ
    obtain ⟨v, hv, hq⟩ := hvec ρ
    refine ⟨v, hv, ?_⟩
    rw [dotProduct_gram] at hq
    rw [Fin.sum_univ_three, Complex.ofReal_injective hq]
    exact hρ
  rcases hb with h | h | h
  · exact hval 0 h
  · exact hval 1 h
  · exact hval 2 h

end

end B0149
