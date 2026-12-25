module

public import B0109.ChoiState
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

namespace B0109

open Matrix B0059.Statements B0109.Statements
open scoped Kronecker

theorem sum_norm_sq_le_of_orthonormal {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : κ → ι → ℂ) (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0) (q : ι → ℂ) :
    ∑ j, ‖star q ⬝ᵥ e j‖ ^ 2 ≤ ∑ y, ‖q y‖ ^ 2 := by
  have hv : Orthonormal ℂ (fun j => WithLp.toLp 2 (e j) : κ → EuclideanSpace ℂ ι) := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    exact he j k
  calc ∑ j, ‖star q ⬝ᵥ e j‖ ^ 2
      = ∑ j, ‖inner ℂ (WithLp.toLp 2 (e j) : EuclideanSpace ℂ ι) (WithLp.toLp 2 q)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [EuclideanSpace.inner_toLp_toLp, star_dotProduct, norm_star, dotProduct_comm]
    _ ≤ ‖(WithLp.toLp 2 q : EuclideanSpace ℂ ι)‖ ^ 2 :=
        Orthonormal.sum_inner_products_le (WithLp.toLp 2 q) hv
    _ = ∑ y, ‖q y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]

theorem norm_sum_mul_sq_le {κ : Type} [Fintype κ] (x y : κ → ℂ) :
    ‖∑ j, x j * y j‖ ^ 2 ≤ (∑ j, ‖x j‖ ^ 2) * ∑ j, ‖y j‖ ^ 2 := by
  calc ‖∑ j, x j * y j‖ ^ 2 ≤ (∑ j, ‖x j‖ * ‖y j‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _))
    _ ≤ (∑ j, ‖x j‖ ^ 2) * ∑ j, ‖y j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖x j‖) (fun j => ‖y j‖)

theorem norm_dotProduct_schmidtVector_sq_le (p : Fin 4 × Fin 4 → ℂ) (q : Target × Target → ℂ) :
    ‖star (kroneckerVector p q) ⬝ᵥ schmidtVector‖ ^ 2 ≤
      (∑ x, ‖p x‖ ^ 2) * ∑ y, ‖q y‖ ^ 2 := by
  have h : star (kroneckerVector p q) ⬝ᵥ schmidtVector =
      ∑ j, (star p ⬝ᵥ diagonalBasisVector j) * (star q ⬝ᵥ phaseVector j) := by
    simp only [schmidtVector, dotProduct_sum, star_kroneckerVector, dotProduct_kroneckerVector]
  rw [h]
  refine (norm_sum_mul_sq_le _ _).trans ?_
  exact mul_le_mul (sum_norm_sq_le_of_orthonormal _ star_dotProduct_diagonalBasisVector p)
    (sum_norm_sq_le_of_orthonormal _ star_dotProduct_phaseVector q) (by positivity)
    (by positivity)

noncomputable def expectation
    (M : Matrix ((Fin 4 × Fin 4) × (Target × Target)) ((Fin 4 × Fin 4) × (Target × Target)) ℂ) :
    ℂ :=
  star schmidtVector ⬝ᵥ (M *ᵥ schmidtVector)

theorem expectation_add
    (M N : Matrix ((Fin 4 × Fin 4) × (Target × Target)) ((Fin 4 × Fin 4) × (Target × Target)) ℂ) :
    expectation (M + N) = expectation M + expectation N := by
  simp only [expectation, add_mulVec, dotProduct_add]

theorem expectation_smul (c : ℂ)
    (M : Matrix ((Fin 4 × Fin 4) × (Target × Target)) ((Fin 4 × Fin 4) × (Target × Target)) ℂ) :
    expectation (c • M) = c * expectation M := by
  simp only [expectation, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem expectation_sum {ι : Type} (s : Finset ι)
    (M : ι → Matrix ((Fin 4 × Fin 4) × (Target × Target)) ((Fin 4 × Fin 4) × (Target × Target)) ℂ) :
    expectation (∑ i ∈ s, M i) = ∑ i ∈ s, expectation (M i) := by
  simp only [expectation, sum_mulVec, dotProduct_sum]

theorem expectation_vecMulVec (w : (Fin 4 × Fin 4) × (Target × Target) → ℂ) :
    expectation (vecMulVec w (star w)) = (‖star w ⬝ᵥ schmidtVector‖ : ℂ) ^ 2 := by
  have e : star schmidtVector ⬝ᵥ w = star (star w ⬝ᵥ schmidtVector) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [expectation, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, e]
  exact Complex.mul_conj' _

theorem trace_vecMulVec_star {ι : Type} [Fintype ι] (v : ι → ℂ) :
    trace (vecMulVec v (star v)) = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_vecMulVec, dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun x _ => Complex.mul_conj' (v x)

theorem sum_norm_sq_eq_one {ι : Type} [Fintype ι] {m : ℕ} {v : Fin m → ι → ℂ}
    (h : trace (∑ i, vecMulVec (v i) (star (v i))) = 1) : ∑ i, ∑ x, ‖v i x‖ ^ 2 = 1 := by
  rw [trace_sum] at h
  simp only [trace_vecMulVec_star] at h
  exact_mod_cast h

theorem expectation_kronecker {ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    {τ : Matrix (Target × Target) (Target × Target) ℂ} (hρ : IsDensityMatrix ρ)
    (hτ : IsDensityMatrix τ) : ∃ r : ℝ, expectation (ρ ⊗ₖ τ) = r ∧ 0 ≤ r ∧ r ≤ 1 := by
  obtain ⟨hρ₁, hρ₂⟩ := hρ
  obtain ⟨hτ₁, hτ₂⟩ := hτ
  obtain ⟨m, p, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ₁
  obtain ⟨n, q, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hτ₁
  have hk : (∑ i, vecMulVec (p i) (star (p i))) ⊗ₖ (∑ l, vecMulVec (q l) (star (q l))) =
      ∑ i, ∑ l, vecMulVec (kroneckerVector (p i) (q l)) (star (kroneckerVector (p i) (q l))) := by
    ext x y
    simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul_sum, star_kroneckerVector,
      vecMulVec_kroneckerVector]
  refine ⟨∑ i, ∑ l, ‖star (kroneckerVector (p i) (q l)) ⬝ᵥ schmidtVector‖ ^ 2, ?_, ?_, ?_⟩
  · rw [hk, expectation_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expectation_sum]
    exact Finset.sum_congr rfl fun l _ => expectation_vecMulVec _
  · positivity
  · calc ∑ i, ∑ l, ‖star (kroneckerVector (p i) (q l)) ⬝ᵥ schmidtVector‖ ^ 2
        ≤ ∑ i, ∑ l, (∑ x, ‖p i x‖ ^ 2) * ∑ y, ‖q l y‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
            norm_dotProduct_schmidtVector_sq_le _ _
      _ = (∑ i, ∑ x, ‖p i x‖ ^ 2) * ∑ l, ∑ y, ‖q l y‖ ^ 2 := by rw [Finset.sum_mul_sum]
      _ = 1 := by rw [sum_norm_sq_eq_one hρ₂, sum_norm_sq_eq_one hτ₂, one_mul]

theorem expectation_separable
    {σ : Matrix ((Fin 4 × Fin 4) × (Target × Target)) ((Fin 4 × Fin 4) × (Target × Target)) ℂ}
    (hσ : IsSeparable σ) : ∃ r : ℝ, expectation σ = r ∧ 0 ≤ r ∧ r ≤ 1 := by
  obtain ⟨n, p, ρ, τ, hp, hs, hρ, hτ, rfl⟩ := hσ
  choose r hr using fun k => expectation_kronecker (hρ k) (hτ k)
  refine ⟨∑ k, p k * r k, ?_, ?_, ?_⟩
  · rw [expectation_sum]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [expectation_smul, (hr k).1]
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (hr k).2.1
  · calc ∑ k, p k * r k ≤ ∑ k, p k :=
          Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (hp k) (hr k).2.2
      _ = 1 := hs

theorem expectation_choiState : expectation (choiState controlledPhase) = 4 := by
  rw [choiState_eq, expectation_smul, expectation_vecMulVec, star_dotProduct_schmidtVector]
  have h : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h]
  norm_num

theorem three_le_of_isSeparable {s : ℝ} (hs : 0 ≤ s)
    {σ : Matrix ((Fin 4 × Fin 4) × (Target × Target)) ((Fin 4 × Fin 4) × (Target × Target)) ℂ}
    (hσ : IsSeparable σ)
    (hτ : IsSeparable (((1 + s : ℝ) : ℂ)⁻¹ • (choiState controlledPhase + (s : ℂ) • σ))) :
    3 ≤ s := by
  obtain ⟨r₁, h₁, h₁0, -⟩ := expectation_separable hσ
  obtain ⟨r₂, h₂, -, h₂1⟩ := expectation_separable hτ
  rw [expectation_smul, expectation_add, expectation_smul, expectation_choiState, h₁] at h₂
  have h : (1 + s)⁻¹ * (4 + s * r₁) = r₂ := by exact_mod_cast h₂
  have hpos : 0 < 1 + s := by linarith
  have h' : 4 + s * r₁ = r₂ * (1 + s) := by
    rw [← h, inv_mul_eq_div, div_mul_cancel₀ _ hpos.ne']
  nlinarith [mul_nonneg hs h₁0, mul_le_mul_of_nonneg_right h₂1 hpos.le]

end B0109
