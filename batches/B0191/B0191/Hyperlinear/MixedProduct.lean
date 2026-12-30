module

public import B0191.Hyperlinear.MixedProductMass

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {ι : Type} [Fintype ι] {d : ℕ}

theorem conjugate_column_bound (L : ι → ComplexMatrix d)
    (h : (1 - ∑ i, star (L i) * L i).PosSemidef)
    {V : ComplexMatrix d} (hv : V ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    (1 - ∑ i, star (L i * V) * (L i * V)).PosSemidef := by
  have hh := h.conjTranspose_mul_mul_same V
  rw [← Matrix.star_eq_conjTranspose, mul_sub, mul_one, sub_mul, hv.1,
    Finset.mul_sum, Finset.sum_mul] at hh
  simpa only [star_mul, mul_assoc] using hh

theorem conjugate_row_bound (L : ι → ComplexMatrix d)
    (h : (1 - ∑ i, L i * star (L i)).PosSemidef)
    {V : ComplexMatrix d} (hv : V ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    (1 - ∑ i, L i * V * star (L i * V)).PosSemidef := by
  have he (i) : L i * V * star (L i * V) = L i * star (L i) := by
    rw [star_mul, ← mul_assoc, mul_assoc (L i) V, hv.2, mul_one]
  simpa only [he] using h

theorem mixed_covariance (X : ι → ComplexMatrix d) (u : UnitaryMatrix d) :
    let L := fun i => leftMatrix (X i) * conjugationMatrix u
    familyCovariance (familyProduct X (conjugateFamily u X)) =
      ∑ i, L i * familyCovariance X * star (L i) := by
  simp only [familyCovariance_product_left, familyCovariance_conjugate, star_mul, mul_assoc]

theorem mixed_left_error (R : ComplexMatrix (d * d))
    (X : ι → ComplexMatrix d) (u : UnitaryMatrix d) :
    let L := fun i => leftMatrix (X i) * conjugationMatrix u
    ‖familyVector (applyToFamily R (familyProduct X (conjugateFamily u X))) -
        familyVector (familyProduct X (conjugateFamily u (applyToFamily R X)))‖ ^ 2 =
      ∑ i, ‖familyVector (applyToFamily (R * L i - L i * R) X)‖ ^ 2 := by
  dsimp only
  rw [← map_sub, familyVector_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [familyVector_sq, applyToFamily_sub_left, applyToFamily_comp R, applyToFamily_comp _ R,
    applyToFamily_comp, applyToFamily_comp, applyToFamily_leftMatrix, applyToFamily_leftMatrix,
    applyToFamily_conjugationMatrix, applyToFamily_conjugationMatrix]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := applyToFamily_index R (familyProduct X (conjugateFamily u X)) (fun k => (i, k)) j
  simp only [familyProduct, Pi.sub_apply] at he ⊢
  rw [he]

theorem mixed_product_pairing (X : ι → ComplexMatrix d) {Y : ι → ComplexMatrix d}
    (hy : IsContractiveFamily Y) (V W : ι → ComplexMatrix d) :
    ‖familyVector (fun i => X i * familyPairing W Y) -
        familyVector (fun i => V i * familyPairing Y Y)‖ ≤
      ‖familyVector (familyProduct X W) - familyVector (familyProduct V Y)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← map_sub, ← map_sub,
    familyVector_sq, familyVector_sq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := pow_le_pow_left₀ (norm_nonneg _)
    (hy.pairing_le ((fun j => X i * W j) - (fun j => V i * Y j))) 2
  rw [← familyPairing_sub, familyPairing_mul, familyPairing_mul, familyVector_sq] at hh
  exact hh

end

end B0191
