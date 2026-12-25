module

public import B0120.Heisenberg.BlockDecomposition

@[expose] public section

namespace B0120

open Module Matrix

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}

def fiberOperator (ψ : AddChar F K) (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K)
    (l : F) : (F → Fin b → K) →ₗ[K] (F → Fin b → K) :=
  LinearMap.pi fun u =>
    (centralCharacter ψ c l + characterSum ψ A u).mulVecLin ∘ₗ LinearMap.proj u +
      ∑ y, (B y).mulVecLin ∘ₗ LinearMap.proj (u + l * y)

omit [DecidableEq F] in
theorem fiberOperator_apply (ψ : AddChar F K) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) K) (l : F) (η : F → Fin b → K) (u : F) :
    fiberOperator ψ c A B l η u =
      (centralCharacter ψ c l + characterSum ψ A u) *ᵥ η u + ∑ y, B y *ᵥ η (u + l * y) := by
  simp [fiberOperator, Matrix.add_mulVec]

omit [Fintype F] [DecidableEq F] in
theorem centralCharacter_zero (ψ : AddChar F K) (c : Fin b → F) :
    centralCharacter ψ c 0 = 1 := by
  simp [centralCharacter, Matrix.diagonal_one]

omit [DecidableEq F] in
theorem blockOperator_zero (ψ : AddChar F K) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) K) (ρ : F) :
    blockOperator ψ c A B ρ 0 =
      translationOperator (1 + characterSum ψ A ρ).mulVecLin (fun y => (B y).mulVecLin) 1 := by
  refine LinearMap.ext fun η => funext fun s => ?_
  rw [blockOperator_apply, translationOperator_apply, centralCharacter_zero]
  simp [Matrix.add_mulVec]

theorem finrank_range_blockOperator_zero (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hq : (Fintype.card F : K) ≠ 0) (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K)
    (ρ : F) : finrank K ↥(LinearMap.range (blockOperator ψ c A B ρ 0)) =
      ∑ σ, (1 + characterSum ψ A ρ + characterSum ψ B σ).rank := by
  rw [blockOperator_zero, finrank_range_translationOperator ψ hψ hq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : (1 + characterSum ψ A ρ).mulVecLin + ∑ y, ψ (σ * (1 * y)) • (B y).mulVecLin =
      (1 + characterSum ψ A ρ + characterSum ψ B σ).mulVecLin := by
    refine LinearMap.ext fun v => ?_
    simp [characterSum]
  rw [e]
  rfl

def affineEquiv (ρ l : F) (hl : l ≠ 0) : F ≃ F where
  toFun s := ρ + l * s
  invFun u := l⁻¹ * (u - ρ)
  left_inv s := by field_simp; ring
  right_inv u := by field_simp; ring

omit [DecidableEq F] in
theorem finrank_range_blockOperator_ne_zero (ψ : AddChar F K) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) K) (ρ l : F) (hl : l ≠ 0) :
    finrank K ↥(LinearMap.range (blockOperator ψ c A B ρ l)) =
      finrank K ↥(LinearMap.range (fiberOperator ψ c A B l)) := by
  set R := LinearEquiv.funCongrLeft K (Fin b → K) (affineEquiv ρ l hl)
  have h : blockOperator ψ c A B ρ l =
      (R : (F → Fin b → K) →ₗ[K] (F → Fin b → K)) ∘ₗ fiberOperator ψ c A B l ∘ₗ
        (R.symm : (F → Fin b → K) →ₗ[K] (F → Fin b → K)) := by
    have h1 : ∀ ζ, blockOperator ψ c A B ρ l (R ζ) = R (fiberOperator ψ c A B l ζ) := by
      intro ζ
      funext s
      rw [blockOperator_apply]
      show (centralCharacter ψ c l + characterSum ψ A (ρ + l * s)) *ᵥ ζ (ρ + l * s) +
          ∑ y, B y *ᵥ ζ (ρ + l * (s + y)) = fiberOperator ψ c A B l ζ (ρ + l * s)
      rw [fiberOperator_apply]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_add, add_assoc]
    refine LinearMap.ext fun η => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← h1, LinearEquiv.apply_symm_apply]
  rw [h, finrank_range_equiv_comp]

theorem rank_convolutionMatrix_eq (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hq : (Fintype.card F : K) ≠ 0) (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K) :
    (convolutionMatrix (heisenbergSum c A B)).rank =
      ∑ ρ, ∑ σ, (1 + characterSum ψ A ρ + characterSum ψ B σ).rank +
        Fintype.card F * ∑ l ∈ Finset.univ.erase 0,
          finrank K ↥(LinearMap.range (fiberOperator ψ c A B l)) := by
  rw [rank_convolutionMatrix]
  set e := matrixActionEquiv (W := Fin b → K) (fourierMatrix₃ ψ) (inverseFourierMatrix₃ ψ)
    (fourierMatrix₃_mul_inverse ψ hψ hq) (inverseFourierMatrix₃_mul ψ hψ hq)
  have h : convolutionOperator c A B =
      (e.symm : (F × F × F → Fin b → K) →ₗ[K] _) ∘ₗ fourierConvolutionOperator ψ c A B ∘ₗ
        (e : (F × F × F → Fin b → K) →ₗ[K] _) := by
    have h1 : ∀ φ, e (convolutionOperator c A B φ) = fourierConvolutionOperator ψ c A B (e φ) :=
      fun φ =>
      LinearMap.congr_fun (fourier_convolutionOperator ψ c A B) φ
    refine LinearMap.ext fun φ => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← h1 φ, LinearEquiv.symm_apply_apply]
  rw [h, finrank_range_equiv_comp, finrank_range_fourierConvolutionOperator]
  have hsplit : ∀ ρ, ∑ l, finrank K ↥(LinearMap.range (blockOperator ψ c A B ρ l)) =
      ∑ σ, (1 + characterSum ψ A ρ + characterSum ψ B σ).rank +
        ∑ l ∈ Finset.univ.erase 0, finrank K ↥(LinearMap.range (fiberOperator ψ c A B l)) := by
    intro ρ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
      finrank_range_blockOperator_zero ψ hψ hq]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    exact finrank_range_blockOperator_ne_zero ψ c A B ρ l (Finset.ne_of_mem_erase hl)
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end B0120
