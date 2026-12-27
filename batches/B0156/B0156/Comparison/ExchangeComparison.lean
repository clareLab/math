module

public import B0156.Comparison.BiasedComparison

@[expose] public section

namespace B0156

open Matrix Equiv Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

lemma im_star_dotProduct_mulVec {A : Operator n} (hA : A.IsHermitian) (ψ : Config n → ℂ) :
    (star ψ ⬝ᵥ (A *ᵥ ψ)).im = 0 := by
  have h : star (star ψ ⬝ᵥ (A *ᵥ ψ)) = star ψ ⬝ᵥ (A *ᵥ ψ) := by
    simp only [dotProduct, mulVec, mul_sum, star_sum, Pi.star_apply, star_mul', star_star]
    rw [sum_comm]
    refine sum_congr rfl fun U _ => sum_congr rfl fun V _ => ?_
    have hUV : star (A V U) = A U V := by
      rw [← conjTranspose_apply, hA.eq]
    rw [hUV]
    ring
  have h2 := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at h2
  linarith

lemma posSemidef_of_expectation_nonneg {A : Operator n} (hA : A.IsHermitian)
    (h : ∀ ψ, 0 ≤ expectation A ψ) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun ψ => ?_
  rw [Complex.nonneg_iff]
  exact ⟨h ψ, (im_star_dotProduct_mulVec hA ψ).symm⟩

lemma expectation_sub (A B : Operator n) (ψ : Config n → ℂ) :
    expectation (A - B) ψ = expectation A ψ - expectation B ψ := by
  simp [expectation, sub_mulVec, dotProduct_sub]

lemma le_of_expectation_le {A B : Operator n} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ ψ, expectation A ψ ≤ expectation B ψ) : A ≤ B := by
  rw [Matrix.le_iff]
  refine posSemidef_of_expectation_nonneg (hB.sub hA) fun ψ => ?_
  rw [expectation_sub]
  linarith [h ψ]

lemma isHermitian_vecMulVec_star (y : Fin 2 × Fin 2 → ℂ) :
    (vecMulVec y (star y)).IsHermitian :=
  IsHermitian.ext fun a b => by
    simp only [vecMulVec_apply, Pi.star_apply, star_mul', star_star]
    ring

lemma isHermitian_localTerm {M : TwoQubitMatrix} (hM : M.IsHermitian) (i j : Fin n) :
    (localTerm M i j).IsHermitian := by
  refine IsHermitian.ext fun U V => ?_
  rw [localTerm_apply, localTerm_apply]
  by_cases h : U \ {i, j} = V \ {i, j}
  · rw [ite_eq_left h.symm, ite_eq_left h, hM.apply]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

lemma isHermitian_ofReal_smul {A : Operator n} (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

lemma isHermitian_exchangeOperator (s : Fin n → ℝ) (u : Fin n → Fin n → ℝ) :
    (exchangeOperator s u).IsHermitian := by
  unfold exchangeOperator
  refine Finset.sum_induction _ (fun A : Operator n => A.IsHermitian)
    (fun A B hA hB => hA.add hB) isHermitian_zero fun i _ => ?_
  refine Finset.sum_induction _ (fun A : Operator n => A.IsHermitian)
    (fun A B hA hB => hA.add hB) isHermitian_zero fun j _ => ?_
  exact isHermitian_ofReal_smul (isHermitian_localTerm (isHermitian_vecMulVec_star _) i j) _

theorem biasedExchangeComparison : Statements.BiasedExchangeComparison := by
  intro m n s hs u w hu hw hL
  have hB := comparisonBound_pow (n := n) m
  have hE := energy_le_of_laplacian_le hu hw hL
  refine le_of_expectation_le (isHermitian_exchangeOperator s u)
    (isHermitian_ofReal_smul (isHermitian_exchangeOperator s w) _) fun ψ => ?_
  rw [expectation_smul, expectation_exchangeOperator s u hu, expectation_exchangeOperator s w hw]
  have := hB s hs u w hu hw hE ψ
  have hc : (2 * (64 / 49) : ℝ) = 128 / 49 := by norm_num
  rw [hc] at this
  nlinarith

end B0156
