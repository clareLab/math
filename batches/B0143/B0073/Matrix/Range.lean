module

public import B0073.Matrix.Feasible

@[expose] public section

namespace B0073

open Finset Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_rangeProjection_mul {m : Type*} [Fintype m] (B : Matrix n m ℂ) :
    ∃ P : Matrix n n ℂ, P.PosSemidef ∧ P * P = P ∧ P * B = B ∧ P.trace.re = B.rank ∧
      ∃ K : Matrix m n ℂ, P = B * K := by
  have hH := isHermitian_mul_conjTranspose_self B
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  set d : n → ℂ := fun i => if hH.eigenvalues i ≠ 0 then 1 else 0
  set P : Matrix n n ℂ := U * diagonal d * Uᴴ
  have hd : 0 ≤ d := fun i => by
    simp only [d, Pi.zero_apply]
    split_ifs <;> simp
  have hP : P.PosSemidef := (PosSemidef.diagonal hd).mul_mul_conjTranspose_same U
  have hspec : B * Bᴴ = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hPP : P * P = P := by
    simp only [P]
    rw [show U * diagonal d * Uᴴ * (U * diagonal d * Uᴴ) =
        U * diagonal d * (Uᴴ * U) * diagonal d * Uᴴ by simp only [Matrix.mul_assoc],
      hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
    congr 3
    funext i
    simp only [d]
    split_ifs <;> simp
  have hPBB : P * (B * Bᴴ) = B * Bᴴ := by
    rw [hspec]
    simp only [P]
    rw [show U * diagonal d * Uᴴ * (U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) =
        U * diagonal d * (Uᴴ * U) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ by
          simp only [Matrix.mul_assoc],
      hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
    congr 3
    funext i
    simp only [d, Function.comp_apply]
    split_ifs with h
    · simp
    · push Not at h
      simp [h]
  have hPh : Pᴴ = P := hP.isHermitian.eq
  have hPB : P * B = B := by
    have h0 : (1 - P) * (B * Bᴴ) = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPBB, sub_self]
    have hz : ((1 - P) * B) * ((1 - P) * B)ᴴ = 0 := by
      calc ((1 - P) * B) * ((1 - P) * B)ᴴ = ((1 - P) * (B * Bᴴ)) * (1 - P)ᴴ := by
            rw [conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    have := self_mul_conjTranspose_eq_zero.1 hz
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
    exact this.symm
  set e : n → ℂ := fun i => if hH.eigenvalues i ≠ 0 then ((hH.eigenvalues i : ℝ) : ℂ)⁻¹ else 0
  have hK : P = B * (Bᴴ * (U * diagonal e * Uᴴ)) := by
    rw [← Matrix.mul_assoc, hspec]
    simp only [P]
    rw [show U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ * (U * diagonal e * Uᴴ) =
        U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) * diagonal e * Uᴴ by
          simp only [Matrix.mul_assoc],
      hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal (RCLike.ofReal ∘ hH.eigenvalues)),
      diagonal_mul_diagonal]
    congr 3
    funext i
    simp only [d, e, Function.comp_apply, ofReal_complex]
    split_ifs with h
    · exact (mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 h)).symm
    · simp
  refine ⟨P, hP, hPP, hPB, ?_, _, hK⟩
  have htr : P.trace = (diagonal d).trace := by
    simp only [P]
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [htr, trace_diagonal, ← rank_self_mul_conjTranspose, hH.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype]
  simp only [d]
  rw [Finset.sum_boole]
  simp

theorem exists_rangeProjection (B : Matrix n n ℂ) :
    ∃ P : Matrix n n ℂ, P.PosSemidef ∧ P * P = P ∧ P * B = B ∧ P.trace.re = B.rank := by
  obtain ⟨P, h1, h2, h3, h4, -⟩ := exists_rangeProjection_mul B
  exact ⟨P, h1, h2, h3, h4⟩

theorem hermitianForm_one_mulVec {P : Matrix n n ℂ} (hP : P.PosSemidef) (hPP : P * P = P)
    (u : n → ℂ) : hermitianForm 1 (P *ᵥ u) = hermitianForm P u := by
  rw [hermitianForm, hermitianForm, one_mulVec]
  conv_rhs => rw [← hPP, ← mulVec_mulVec, dotProduct_mulVec_eq_conjTranspose, hP.isHermitian.eq]

theorem isFeasiblePair_of_bound {X P P' : Matrix n n ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ u w, ‖star u ⬝ᵥ (X *ᵥ w)‖ ≤ s * √(hermitianForm 1 u) * √(hermitianForm 1 w))
    (hP : P.PosSemidef) (hPP : P * P = P) (hPX : P * X = X)
    (hP' : P'.PosSemidef) (hPP' : P' * P' = P') (hXP' : X * P' = X) :
    IsFeasiblePair X ((s : ℂ) • P) ((s : ℂ) • P') := by
  have hs' : (0 : ℂ) ≤ s := Complex.zero_le_real.2 hs
  refine ⟨hP.smul hs', hP'.smul hs', fun u w => ?_⟩
  have h1 : star u ⬝ᵥ (X *ᵥ w) = star (P *ᵥ u) ⬝ᵥ (X *ᵥ (P' *ᵥ w)) := by
    conv_lhs => rw [← hPX, ← hXP']
    rw [← mulVec_mulVec, dotProduct_mulVec_eq_conjTranspose P, hP.isHermitian.eq,
      mulVec_mulVec]
  have h2 := h (P *ᵥ u) (P' *ᵥ w)
  rw [hermitianForm_one_mulVec hP hPP, hermitianForm_one_mulVec hP' hPP', ← h1] at h2
  rw [hermitianForm_smul, hermitianForm_smul]
  have hu := hermitianForm_nonneg hP u
  have hw := hermitianForm_nonneg hP' w
  calc ‖star u ⬝ᵥ (X *ᵥ w)‖ ^ 2 ≤ (s * √(hermitianForm P u) * √(hermitianForm P' w)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = s * hermitianForm P u * (s * hermitianForm P' w) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hw]
        ring

end B0073
