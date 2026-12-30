module

public import B0191.Hyperlinear.ProductCovariance

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}

omit [Fintype ι] [Fintype κ] in
theorem applyToFamily_comp (R T : ComplexMatrix (d * d)) (X : ι → ComplexMatrix d) :
    applyToFamily (R * T) X = applyToFamily R (applyToFamily T X) := by
  rw [applyToFamily, applyToFamily, applyToFamily, familyColumns_columnFamily, Matrix.mul_assoc]

omit [Fintype ι] [Fintype κ] in
theorem applyToFamily_sub_left (R T : ComplexMatrix (d * d)) (X : ι → ComplexMatrix d) :
    applyToFamily (R - T) X = applyToFamily R X - applyToFamily T X := by
  rw [applyToFamily, Matrix.sub_mul]
  rfl

omit [Fintype ι] [Fintype κ] in
theorem applyToFamily_operatorMatrix (f : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d)
    (X : ι → ComplexMatrix d) :
    applyToFamily (operatorMatrix f) X = (fun i => f (X i)) := by
  rw [applyToFamily, operatorMatrix_mul, columnFamily_familyColumns]

omit [Fintype ι] [Fintype κ] in
theorem applyToFamily_index (R : ComplexMatrix (d * d)) (X : ι → ComplexMatrix d)
    (f : κ → ι) (i : κ) : applyToFamily R (fun j => X (f j)) i = applyToFamily R X (f i) := by
  ext a b
  simp only [applyToFamily, columnFamily, Matrix.of_apply, Matrix.mul_apply, familyColumns]

theorem familyProduct_left_error (R : ComplexMatrix (d * d))
    (X : ι → ComplexMatrix d) (Y : κ → ComplexMatrix d) :
    ‖familyVector (applyToFamily R (familyProduct X Y)) -
        familyVector (familyProduct X (applyToFamily R Y))‖ ^ 2 =
      ∑ i, ‖familyVector
        (applyToFamily (R * leftMatrix (X i) - leftMatrix (X i) * R) Y)‖ ^ 2 := by
  rw [← map_sub, familyVector_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [familyVector_sq, applyToFamily_sub_left, applyToFamily_comp, applyToFamily_comp,
    leftMatrix, applyToFamily_operatorMatrix, applyToFamily_operatorMatrix]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := applyToFamily_index R (familyProduct X Y) (fun k => (i, k)) j
  simp only [familyProduct, LinearMap.mulLeft_apply, Pi.sub_apply] at he ⊢
  rw [he]

theorem familyProduct_right_error (R : ComplexMatrix (d * d))
    (X : ι → ComplexMatrix d) (Y : κ → ComplexMatrix d) :
    ‖familyVector (applyToFamily R (familyProduct X Y)) -
        familyVector (familyProduct (applyToFamily R X) Y)‖ ^ 2 =
      ∑ i, ‖familyVector
        (applyToFamily (R * rightMatrix (Y i) - rightMatrix (Y i) * R) X)‖ ^ 2 := by
  rw [← map_sub, familyVector_sq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [familyVector_sq, applyToFamily_sub_left, applyToFamily_comp, applyToFamily_comp,
    rightMatrix, applyToFamily_operatorMatrix, applyToFamily_operatorMatrix]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := applyToFamily_index R (familyProduct X Y) (fun k => (k, i)) j
  simp only [familyProduct, LinearMap.mulRight_apply, Pi.sub_apply] at he ⊢
  rw [he]

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

def image (n : ℕ) := applyToFamily (M.R n) (M.X n)

theorem product_left :
    Tendsto (fun n => ‖familyVector (applyToFamily (M.R n) (familyProduct (M.X n) (M.X n))) -
        familyVector (familyProduct (M.X n) (M.image n))‖ ^ 2) (hyperfilter ℕ) (𝓝 0) := by
  simp only [image, familyProduct_left_error]
  exact M.intertwining_tendsto (fun n i => leftMatrix (M.X n i))
    (fun n => (M.contractive n).left_column (U.positive n))
    (fun n => (M.contractive n).left_row (U.positive n))
    (fun n => familyCovariance_product_left _ _)
    (fun n => (M.contractive n).product (M.contractive n))
    (M.invariant.product M.invariant M.contractive M.contractive) M.product_mass

theorem product_right :
    Tendsto (fun n => ‖familyVector (applyToFamily (M.R n) (familyProduct (M.X n) (M.X n))) -
        familyVector (familyProduct (M.image n) (M.X n))‖ ^ 2) (hyperfilter ℕ) (𝓝 0) := by
  simp only [image, familyProduct_right_error]
  exact M.intertwining_tendsto (fun n i => rightMatrix (M.X n i))
    (fun n => (M.contractive n).right_column (U.positive n))
    (fun n => (M.contractive n).right_row (U.positive n))
    (fun n => familyCovariance_product_right _ _)
    (fun n => (M.contractive n).product (M.contractive n))
    (M.invariant.product M.invariant M.contractive M.contractive) M.product_mass

end MaximizingFamily

end

end B0191
