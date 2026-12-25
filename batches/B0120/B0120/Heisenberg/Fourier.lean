module

public import B0120.Heisenberg.Operators
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section

namespace B0120

open Module

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]

theorem sum_addChar_mul (ψ : AddChar F K) (hψ : ψ ≠ 1) (a : F) :
    ∑ x, ψ (x * a) = if a = 0 then (Fintype.card F : K) else 0 := by
  rw [AddChar.sum_mulShift a (AddChar.IsPrimitive.of_ne_one hψ)]
  split_ifs <;> simp

def fourierMatrix (ψ : AddChar F K) : Matrix F F K := fun σ s => ψ (-(σ * s))

noncomputable def inverseFourierMatrix (ψ : AddChar F K) : Matrix F F K :=
  fun s σ => (Fintype.card F : K)⁻¹ * ψ (σ * s)

theorem fourierMatrix_mul_inverse (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hq : (Fintype.card F : K) ≠ 0) : fourierMatrix ψ * inverseFourierMatrix ψ = 1 := by
  ext σ σ'
  simp only [Matrix.mul_apply, fourierMatrix, inverseFourierMatrix, Matrix.one_apply]
  have h : ∀ s, ψ (-(σ * s)) * ((Fintype.card F : K)⁻¹ * ψ (σ' * s)) =
      (Fintype.card F : K)⁻¹ * ψ (s * (σ' - σ)) := fun s => by
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [h, ← Finset.mul_sum, sum_addChar_mul ψ hψ, sub_eq_zero]
  split_ifs with h1 h2 h2
  · exact inv_mul_cancel₀ hq
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact mul_zero _

theorem inverseFourierMatrix_mul (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hq : (Fintype.card F : K) ≠ 0) : inverseFourierMatrix ψ * fourierMatrix ψ = 1 := by
  ext s s'
  simp only [Matrix.mul_apply, fourierMatrix, inverseFourierMatrix, Matrix.one_apply]
  have h : ∀ σ, (Fintype.card F : K)⁻¹ * ψ (σ * s) * ψ (-(σ * s')) =
      (Fintype.card F : K)⁻¹ * ψ (σ * (s - s')) := fun σ => by
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [h, ← Finset.mul_sum, sum_addChar_mul ψ hψ, sub_eq_zero]
  split_ifs with h1
  · exact inv_mul_cancel₀ hq
  · exact mul_zero _

section Translation

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

def translationOperator (M₀ : W →ₗ[K] W) (N : F → W →ₗ[K] W) (μ : F) :
    (F → W) →ₗ[K] (F → W) :=
  LinearMap.pi fun u => M₀ ∘ₗ LinearMap.proj u + ∑ y, N y ∘ₗ LinearMap.proj (u + μ * y)

omit [DecidableEq F] [FiniteDimensional K W] in
theorem translationOperator_apply (M₀ : W →ₗ[K] W) (N : F → W →ₗ[K] W) (μ : F) (η : F → W)
    (u : F) : translationOperator M₀ N μ η u = M₀ (η u) + ∑ y, N y (η (u + μ * y)) := by
  simp [translationOperator]

omit [DecidableEq F] [FiniteDimensional K W] in
theorem fourier_translationOperator (ψ : AddChar F K) (M₀ : W →ₗ[K] W) (N : F → W →ₗ[K] W)
    (μ : F) : matrixAction (fourierMatrix ψ) ∘ₗ translationOperator M₀ N μ =
      LinearMap.piMap (fun σ => M₀ + ∑ y, ψ (σ * (μ * y)) • N y) ∘ₗ
        matrixAction (fourierMatrix ψ) := by
  refine LinearMap.ext fun η => funext fun σ => ?_
  have key : ∀ y, ∑ u, fourierMatrix ψ σ u • N y (η (u + μ * y)) =
      ∑ u, ψ (σ * (μ * y)) • fourierMatrix ψ σ u • N y (η u) := by
    intro y
    rw [← Equiv.sum_comp (Equiv.subRight (μ * y))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel, smul_smul]
    congr 1
    simp only [fourierMatrix]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have lhs : matrixAction (fourierMatrix ψ) (translationOperator M₀ N μ η) σ =
      ∑ u, fourierMatrix ψ σ u • M₀ (η u) +
        ∑ y, ∑ u, fourierMatrix ψ σ u • N y (η (u + μ * y)) := by
    rw [matrixAction_apply]
    simp only [translationOperator_apply, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun u y => fourierMatrix ψ σ u • N y (η (u + μ * y)))]
  have rhs : LinearMap.piMap (fun σ => M₀ + ∑ y, ψ (σ * (μ * y)) • N y)
      (matrixAction (fourierMatrix ψ) η) σ =
      ∑ u, fourierMatrix ψ σ u • M₀ (η u) +
        ∑ y, ∑ u, ψ (σ * (μ * y)) • fourierMatrix ψ σ u • N y (η u) := by
    show (M₀ + ∑ y, ψ (σ * (μ * y)) • N y) (matrixAction (fourierMatrix ψ) η σ) = _
    simp only [matrixAction_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => smul_comm _ _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lhs, rhs]
  congr 1
  exact Finset.sum_congr rfl fun y _ => key y

theorem finrank_range_translationOperator (ψ : AddChar F K) (hψ : ψ ≠ 1)
    (hq : (Fintype.card F : K) ≠ 0) (M₀ : W →ₗ[K] W) (N : F → W →ₗ[K] W) (μ : F) :
    finrank K ↥(LinearMap.range (translationOperator M₀ N μ)) =
      ∑ σ, finrank K ↥(LinearMap.range (M₀ + ∑ y, ψ (σ * (μ * y)) • N y)) := by
  set e := matrixActionEquiv (W := W) (fourierMatrix ψ) (inverseFourierMatrix ψ)
    (fourierMatrix_mul_inverse ψ hψ hq) (inverseFourierMatrix_mul ψ hψ hq)
  have h : translationOperator M₀ N μ =
      (e.symm : (F → W) →ₗ[K] (F → W)) ∘ₗ
        LinearMap.piMap (fun σ => M₀ + ∑ y, ψ (σ * (μ * y)) • N y) ∘ₗ (e : (F → W) →ₗ[K] _) := by
    have h1 : ∀ η, e (translationOperator M₀ N μ η) =
        LinearMap.piMap (fun σ => M₀ + ∑ y, ψ (σ * (μ * y)) • N y) (e η) := fun η =>
      LinearMap.congr_fun (fourier_translationOperator ψ M₀ N μ) η
    refine LinearMap.ext fun η => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← h1 η, LinearEquiv.symm_apply_apply]
  rw [h, finrank_range_equiv_comp, finrank_range_piMap]

end Translation

end B0120
