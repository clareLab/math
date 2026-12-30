module

public import B0191.Hyperlinear.MultiplicationOperators

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}

theorem familyCovariance_product_left (X : ι → ComplexMatrix d) (Y : κ → ComplexMatrix d) :
    familyCovariance (familyProduct X Y) =
      ∑ i, leftMatrix (X i) * familyCovariance Y * star (leftMatrix (X i)) := by
  simp only [leftMatrix, ← familyCovariance_map, LinearMap.mulLeft_apply]
  ext p q
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective p
  obtain ⟨⟨c, e⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective q
  simp only [Matrix.sum_apply, familyCovariance_apply, Fintype.sum_prod_type, familyProduct]

theorem familyCovariance_product_right (X : ι → ComplexMatrix d) (Y : κ → ComplexMatrix d) :
    familyCovariance (familyProduct X Y) =
      ∑ j, rightMatrix (Y j) * familyCovariance X * star (rightMatrix (Y j)) := by
  simp only [rightMatrix, ← familyCovariance_map, LinearMap.mulRight_apply]
  ext p q
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective p
  obtain ⟨⟨c, e⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective q
  simp only [Matrix.sum_apply, familyCovariance_apply, Fintype.sum_prod_type, familyProduct]
  exact Finset.sum_comm

theorem familyProduct_mass (X : ι → ComplexMatrix d)
    (he : ∑ i, star (X i) * X i = ∑ i, X i * star (X i)) :
    ‖familyVector (familyProduct X X)‖ ^ 2 = ‖matrixVector (familyPairing X X)‖ ^ 2 := by
  have hh (i : ι) : (∑ j, ‖matrixVector (X i * X j)‖ ^ 2) =
      normalizedTrace (star (X i) * X i * familyPairing X X) := by
    rw [familyPairing, Finset.mul_sum, normalizedTrace_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← normalizedTrace_star_mul, star_mul, mul_assoc,
      normalizedTrace_mul_comm (star (X j))]
    simp only [mul_assoc]
  rw [familyVector_sq, Fintype.sum_prod_type]
  simp only [familyProduct, hh]
  rw [← normalizedTrace_finset_sum, ← Finset.sum_mul, he, ← normalizedTrace_star_mul,
    familyPairing_star]
  rfl

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

theorem product_mass :
    Tendsto (fun n => ‖familyVector (familyProduct (M.X n) (M.X n))‖ ^ 2)
      (hyperfilter ℕ) (𝓝 1) := by
  have ht := M.complement_sq.add (M.mass.const_mul 2)
  have he := ht.sub_const 1
  rw [show (0 : ℝ) + 2 * 1 - 1 = 1 by norm_num] at he
  refine he.congr fun n => ?_
  rw [familyProduct_mass _ (M.symmetric n), familyComplement, matrixVector_sub_sq,
    show ‖matrixVector (1 : ComplexMatrix (U.size n))‖ = 1 from
      matrixVector_unitary_norm (U.positive n) 1, traceForm, star_one, one_mul]
  have hh := M.mass_difference n
  rw [familyComplement, normalizedTrace_sub, normalizedTrace_one (U.positive n)] at hh
  linarith only [hh]

end MaximizingFamily

end

end B0191
