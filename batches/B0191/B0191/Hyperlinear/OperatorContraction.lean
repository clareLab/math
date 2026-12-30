module

public import B0191.Hyperlinear.CovarianceConvergence

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {ι : Type} [Fintype ι] {m d : ℕ}

theorem dotProduct_operator_sum (L : ι → ComplexMatrix m) (x : Fin m → ℂ) :
    star x ⬝ᵥ ((∑ i, star (L i) * L i) *ᵥ x) =
      ∑ i, star (L i *ᵥ x) ⬝ᵥ (L i *ᵥ x) := by
  classical
  suffices ∀ s : Finset ι, star x ⬝ᵥ ((∑ i ∈ s, star (L i) * L i) *ᵥ x) =
      ∑ i ∈ s, star (L i *ᵥ x) ⬝ᵥ (L i *ᵥ x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mulVec, dotProduct_add, ih,
      star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    rfl

theorem posSemidef_operator_sum (L : ι → ComplexMatrix m)
    (h : ∀ x, (∑ i, Spectral.euclideanSq (L i *ᵥ x)) ≤ Spectral.euclideanSq x) :
    (1 - ∑ i, star (L i) * L i).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change star ((1 : ComplexMatrix m) - ∑ i, star (L i) * L i) = _
    simp only [star_sub, star_one, star_sum, star_mul, star_star]
  · intro x
    rw [sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_operator_sum, sub_nonneg]
    have h₁ := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)
    have h₂ := Complex.nonneg_iff.mp (Finset.sum_nonneg (s := Finset.univ)
      fun i _ => dotProduct_star_self_nonneg (L i *ᵥ x))
    rw [Complex.le_def]
    constructor
    · simpa only [Spectral.euclideanSq_eq, Complex.re_sum] using h x
    · exact h₂.2.symm.trans h₁.2

def matrixColumn (A : ComplexMatrix d) : Fin (d * d) → ℂ :=
  fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem matrixColumn_sq (A : ComplexMatrix d) :
    Spectral.euclideanSq (matrixColumn A) / d = ‖matrixVector A‖ ^ 2 := by
  rw [matrixVector_sq_eq, Spectral.euclideanSq, ← Equiv.sum_comp
    (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)), Fintype.sum_prod_type]
  simp only [matrixColumn, Equiv.symm_apply_apply, Spectral.hilbertSchmidtSq]

theorem operatorMatrix_mulVec (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d)
    (A : ComplexMatrix d) :
    operatorMatrix f *ᵥ matrixColumn A = matrixColumn (f A) := by
  funext i
  exact congrArg (fun M => M i ()) (operatorMatrix_mul f (fun _ : Unit => A))

theorem operatorMatrix_contraction (hd : 0 < d)
    (F : ι → ComplexMatrix d →ₗ[ℂ] ComplexMatrix d)
    (h : ∀ A, ‖familyVector (fun i => F i A)‖ ≤ ‖matrixVector A‖) :
    (1 - ∑ i, star (operatorMatrix (F i)) * operatorMatrix (F i)).PosSemidef := by
  apply posSemidef_operator_sum (fun i => operatorMatrix (F i))
  intro x
  let A : ComplexMatrix d := Matrix.of fun i j => x (finProdFinEquiv (i, j))
  have he : x = matrixColumn A := by
    funext i
    exact congrArg x ((finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).apply_symm_apply i).symm
  rw [he, ← div_le_div_iff_of_pos_right (show (0 : ℝ) < d by exact_mod_cast hd),
    Finset.sum_div]
  simp only [operatorMatrix_mulVec, matrixColumn_sq]
  rw [← familyVector_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (h A) 2

end

end B0191
