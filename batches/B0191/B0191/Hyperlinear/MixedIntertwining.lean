module

public import B0191.Hyperlinear.MixedProduct

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H) {t : G}

def conjugate (t : G) (n : ℕ) := conjugateFamily (U.unitary n t)⁻¹ (M.X n)

def conjugateImage (t : G) (n : ℕ) := conjugateFamily (U.unitary n t)⁻¹ (M.image n)

theorem conjugate_contractive (t : G) (n : ℕ) : IsContractiveFamily (M.conjugate t n) :=
  (M.contractive n).conjugate _

theorem mixed_invariant (ht : ∀ a ∈ H, t * a * t⁻¹ ∈ H) :
    U.PreservesFamily H (fun n => familyProduct (M.X n) (M.conjugate t n)) :=
  M.invariant.product (U.preservesFamily_inv_conjugate M.contractive M.invariant ht)
    M.contractive (M.conjugate_contractive t)

theorem mixed_left (ht : ∀ a ∈ H, t * a * t⁻¹ ∈ H) :
    Tendsto (fun n =>
      ‖familyVector (applyToFamily (M.R n) (familyProduct (M.X n) (M.conjugate t n))) -
        familyVector (familyProduct (M.X n) (M.conjugateImage t n))‖ ^ 2)
      (hyperfilter ℕ) (𝓝 0) := by
  let u : UnitarySequence U.size := fun n => (U.unitary n t)⁻¹
  let L := fun n i => leftMatrix (M.X n i) * conjugationMatrix (u n)
  have hc n := conjugationMatrix_unitary (u n)
  simp only [conjugate, conjugateImage, image, mixed_left_error]
  exact M.intertwining_tendsto L
    (fun n => conjugate_column_bound (fun i => leftMatrix (M.X n i))
      ((M.contractive n).left_column (U.positive n)) (hc n))
    (fun n => conjugate_row_bound (fun i => leftMatrix (M.X n i))
      ((M.contractive n).left_row (U.positive n)) (hc n))
    (fun n => mixed_covariance (M.X n) (u n))
    (fun n => (M.contractive n).product (M.conjugate_contractive t n))
    (M.mixed_invariant ht) (M.mixed_mass u)

theorem mixed_right (ht : ∀ a ∈ H, t * a * t⁻¹ ∈ H) :
    Tendsto (fun n =>
      ‖familyVector (applyToFamily (M.R n) (familyProduct (M.X n) (M.conjugate t n))) -
        familyVector (familyProduct (M.image n) (M.conjugate t n))‖ ^ 2)
      (hyperfilter ℕ) (𝓝 0) := by
  simp only [image, familyProduct_right_error]
  exact M.intertwining_tendsto (fun n i => rightMatrix (M.conjugate t n i))
    (fun n => (M.conjugate_contractive t n).right_column (U.positive n))
    (fun n => (M.conjugate_contractive t n).right_row (U.positive n))
    (fun n => familyCovariance_product_right _ _)
    (fun n => (M.contractive n).product (M.conjugate_contractive t n))
    (M.mixed_invariant ht) (M.mixed_mass (fun n => (U.unitary n t)⁻¹))

theorem mixed_difference (ht : ∀ a ∈ H, t * a * t⁻¹ ∈ H) :
    Tendsto (fun n => ‖familyVector (familyProduct (M.X n) (M.conjugateImage t n)) -
      familyVector (familyProduct (M.image n) (M.conjugate t n))‖) (hyperfilter ℕ) (𝓝 0) := by
  have hh := (M.mixed_left ht).sqrt.add (M.mixed_right ht).sqrt
  rw [Real.sqrt_zero, add_zero] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (familyVector
    (applyToFamily (M.R n) (familyProduct (M.X n) (M.conjugate t n)))) _).trans ?_
  rw [norm_sub_rev (familyVector (familyProduct (M.X n) (M.conjugateImage t n)))]

end MaximizingFamily

end

end B0191
