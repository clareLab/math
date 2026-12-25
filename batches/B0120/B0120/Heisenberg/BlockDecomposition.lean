module

public import B0120.Heisenberg.Decomposition

@[expose] public section

namespace B0120

open Module Matrix
open scoped Kronecker

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}

def fourierMatrix₃ (ψ : AddChar F K) : Matrix (F × F × F) (F × F × F) K :=
  fourierMatrix ψ ⊗ₖ ((1 : Matrix F F K) ⊗ₖ fourierMatrix ψ)

noncomputable def inverseFourierMatrix₃ (ψ : AddChar F K) : Matrix (F × F × F) (F × F × F) K :=
  inverseFourierMatrix ψ ⊗ₖ ((1 : Matrix F F K) ⊗ₖ inverseFourierMatrix ψ)

theorem fourierMatrix₃_mul_inverse (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hq : (Fintype.card F : K) ≠ 0) : fourierMatrix₃ ψ * inverseFourierMatrix₃ ψ = 1 := by
  rw [fourierMatrix₃, inverseFourierMatrix₃, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, fourierMatrix_mul_inverse ψ hψ hq, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

theorem inverseFourierMatrix₃_mul (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hq : (Fintype.card F : K) ≠ 0) : inverseFourierMatrix₃ ψ * fourierMatrix₃ ψ = 1 := by
  rw [fourierMatrix₃, inverseFourierMatrix₃, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, inverseFourierMatrix_mul ψ hψ hq, Matrix.mul_one,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

theorem matrixAction_fourierMatrix₃ (ψ : AddChar F K) (φ : F × F × F → Fin b → K)
    (ρ s l : F) : matrixAction (fourierMatrix₃ ψ) φ (ρ, s, l) =
      ∑ r, ∑ t, (fourierMatrix ψ ρ r * fourierMatrix ψ l t) • φ (r, s, t) := by
  simp only [matrixAction_apply, fourierMatrix₃, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single s (fun s' _ hs' => by simp [Ne.symm hs']) (by simp)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_comm]

omit [Fintype F] [DecidableEq F] in
theorem fourierMatrix_sub (ψ : AddChar F K) (l t τ : F) :
    fourierMatrix ψ l (t - τ) = ψ (l * τ) * fourierMatrix ψ l t := by
  simp only [fourierMatrix]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem centralCharacter_eq_sum (ψ : AddChar F K) (c : Fin b → F) (l : F) :
    centralCharacter ψ c l = ∑ τ, ψ (l * τ) • centralPart c τ := by
  ext i j
  simp only [centralCharacter, centralPart, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    simp
  · simp

def fourierConvolutionOperator (ψ : AddChar F K) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) K) :
    (F × F × F → Fin b → K) →ₗ[K] (F × F × F → Fin b → K) :=
  LinearMap.pi fun p =>
    (centralCharacter ψ c p.2.2 + characterSum ψ A (p.1 + p.2.2 * p.2.1)).mulVecLin ∘ₗ
      LinearMap.proj p + ∑ y, (B y).mulVecLin ∘ₗ LinearMap.proj (p.1, p.2.1 + y, p.2.2)

omit [DecidableEq F] in
theorem fourierConvolutionOperator_apply (ψ : AddChar F K) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) K) (ξ : F × F × F → Fin b → K) (ρ s l : F) :
    fourierConvolutionOperator ψ c A B ξ (ρ, s, l) =
      (centralCharacter ψ c l + characterSum ψ A (ρ + l * s)) *ᵥ ξ (ρ, s, l) +
        ∑ y, B y *ᵥ ξ (ρ, s + y, l) := by
  simp [fourierConvolutionOperator, Matrix.add_mulVec]

omit [Field F] [DecidableEq F] in
theorem sum_comm₃ {W : Type*} [AddCommMonoid W] (f : F → F → F → W) :
    ∑ r, ∑ t, ∑ x, f r t x = ∑ x, ∑ r, ∑ t, f r t x := by
  calc ∑ r, ∑ t, ∑ x, f r t x = ∑ r, ∑ x, ∑ t, f r t x :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ x, ∑ r, ∑ t, f r t x := Finset.sum_comm

theorem central_term (ψ : AddChar F K) (c : Fin b → F) (φ : F × F × F → Fin b → K)
    (ρ s l : F) :
    ∑ r, ∑ t, (fourierMatrix ψ ρ r * fourierMatrix ψ l t) •
        ∑ τ, centralPart c τ *ᵥ φ (r, s, t + τ) =
      centralCharacter ψ c l *ᵥ
        ∑ r, ∑ t, (fourierMatrix ψ ρ r * fourierMatrix ψ l t) • φ (r, s, t) := by
  rw [centralCharacter_eq_sum, Matrix.sum_mulVec]
  simp only [Finset.smul_sum]
  rw [sum_comm₃]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Matrix.smul_mulVec]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp (Equiv.subRight τ)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel, fourierMatrix_sub]
  congr 1
  ring

omit [DecidableEq F] in
theorem axis_term (ψ : AddChar F K) (A : F → Matrix (Fin b) (Fin b) K)
    (φ : F × F × F → Fin b → K) (ρ s l : F) :
    ∑ r, ∑ t, (fourierMatrix ψ ρ r * fourierMatrix ψ l t) •
        ∑ x, A x *ᵥ φ (r + x, s, t + s * x) =
      characterSum ψ A (ρ + l * s) *ᵥ
        ∑ r, ∑ t, (fourierMatrix ψ ρ r * fourierMatrix ψ l t) • φ (r, s, t) := by
  rw [characterSum, Matrix.sum_mulVec]
  simp only [Finset.smul_sum]
  rw [sum_comm₃]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mulVec]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
  rw [← Equiv.sum_comp (Equiv.subRight x)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp (Equiv.subRight (s * x))]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel, fourierMatrix_sub]
  congr 1
  rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
  ring_nf

omit [DecidableEq F] in
theorem second_axis_term (ψ : AddChar F K) (B : F → Matrix (Fin b) (Fin b) K)
    (φ : F × F × F → Fin b → K) (ρ s l : F) :
    ∑ r, ∑ t, (fourierMatrix ψ ρ r * fourierMatrix ψ l t) • ∑ y, B y *ᵥ φ (r, s + y, t) =
      ∑ y, B y *ᵥ
        ∑ r, ∑ t, (fourierMatrix ψ ρ r * fourierMatrix ψ l t) • φ (r, s + y, t) := by
  simp only [Finset.smul_sum, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [sum_comm₃]

theorem fourier_convolutionOperator (ψ : AddChar F K) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) K) :
    matrixAction (fourierMatrix₃ ψ) ∘ₗ convolutionOperator c A B =
      fourierConvolutionOperator ψ c A B ∘ₗ matrixAction (fourierMatrix₃ ψ) := by
  refine LinearMap.ext fun φ => funext fun p => ?_
  obtain ⟨ρ, s, l⟩ := p
  simp only [LinearMap.comp_apply, matrixAction_fourierMatrix₃, convolutionOperator_apply,
    fourierConvolutionOperator_apply, smul_add, Finset.sum_add_distrib, Matrix.add_mulVec]
  rw [central_term, axis_term, second_axis_term]

def blockOperator (ψ : AddChar F K) (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K)
    (ρ l : F) : (F → Fin b → K) →ₗ[K] (F → Fin b → K) :=
  LinearMap.pi fun s =>
    (centralCharacter ψ c l + characterSum ψ A (ρ + l * s)).mulVecLin ∘ₗ LinearMap.proj s +
      ∑ y, (B y).mulVecLin ∘ₗ LinearMap.proj (s + y)

omit [DecidableEq F] in
theorem blockOperator_apply (ψ : AddChar F K) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) K) (ρ l : F) (η : F → Fin b → K) (s : F) :
    blockOperator ψ c A B ρ l η s =
      (centralCharacter ψ c l + characterSum ψ A (ρ + l * s)) *ᵥ η s +
        ∑ y, B y *ᵥ η (s + y) := by
  simp [blockOperator, Matrix.add_mulVec]

def blockLinearEquiv : (F × F × F → Fin b → K) ≃ₗ[K] ((F × F) → F → Fin b → K) where
  toFun ξ q s := ξ (q.1, s, q.2)
  invFun G p := G (p.1, p.2.2) p.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq F] in
theorem fourierConvolutionOperator_eq (ψ : AddChar F K) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) K) :
    fourierConvolutionOperator ψ c A B =
      ((blockLinearEquiv (F := F) (K := K) (b := b)).symm :
        ((F × F) → F → Fin b → K) →ₗ[K] (F × F × F → Fin b → K)) ∘ₗ
        LinearMap.piMap (fun q : F × F => blockOperator ψ c A B q.1 q.2) ∘ₗ
          (blockLinearEquiv (F := F) (K := K) (b := b) :
            (F × F × F → Fin b → K) →ₗ[K] ((F × F) → F → Fin b → K)) := by
  refine LinearMap.ext fun ξ => funext fun p => ?_
  obtain ⟨ρ, s, l⟩ := p
  rw [fourierConvolutionOperator_apply]
  show _ = blockOperator ψ c A B ρ l (fun s' => ξ (ρ, s', l)) s
  rw [blockOperator_apply]

omit [DecidableEq F] in
theorem finrank_range_fourierConvolutionOperator (ψ : AddChar F K) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) K) :
    finrank K ↥(LinearMap.range (fourierConvolutionOperator ψ c A B)) =
      ∑ ρ, ∑ l, finrank K ↥(LinearMap.range (blockOperator ψ c A B ρ l)) := by
  rw [fourierConvolutionOperator_eq, finrank_range_equiv_comp, finrank_range_piMap,
    Fintype.sum_prod_type]

end B0120
