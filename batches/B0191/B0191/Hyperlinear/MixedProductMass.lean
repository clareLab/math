module

public import B0191.Hyperlinear.ConjugationMatrix

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}

theorem mixed_product_mass (X : ι → ComplexMatrix d) (Y : κ → ComplexMatrix d)
    (he : ∑ i, star (X i) * X i = ∑ i, X i * star (X i)) :
    ‖familyVector (familyProduct X Y)‖ ^ 2 = traceForm (familyPairing X X) (familyPairing Y Y) := by
  rw [familyVector_sq, Fintype.sum_prod_type, traceForm, familyPairing_star]
  have hh (i : ι) : (∑ j, ‖matrixVector (X i * Y j)‖ ^ 2) =
      normalizedTrace (star (X i) * X i * familyPairing Y Y) := by
    rw [familyPairing, Finset.mul_sum, normalizedTrace_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← normalizedTrace_star_mul, star_mul, mul_assoc,
      normalizedTrace_mul_comm (star (Y j))]
    simp only [mul_assoc]
  simp only [familyProduct, hh]
  rw [← normalizedTrace_finset_sum, ← Finset.sum_mul, he]
  rfl

theorem traceForm_abs_le (A B : ComplexMatrix d) :
    |traceForm A B| ≤ ‖matrixVector A‖ * ‖matrixVector B‖ := by
  have hh := (Complex.abs_re_le_norm (inner ℂ (matrixVector A) (matrixVector B))).trans
    (norm_inner_le_norm _ _)
  rw [matrixVector_inner] at hh
  simpa [traceForm, normalizedTrace] using hh

theorem mixed_mass_bound {X : ι → ComplexMatrix d} (hx : IsContractiveFamily X)
    (he : ∑ i, star (X i) * X i = ∑ i, X i * star (X i)) (hd : 0 < d)
    (Y : κ → ComplexMatrix d) :
    |‖familyVector X‖ ^ 2 - ‖familyVector (familyProduct X Y)‖ ^ 2| ≤
      ‖matrixVector (familyComplement Y)‖ := by
  have ht : traceForm (familyPairing X X) 1 = ‖familyVector X‖ ^ 2 := by
    rw [traceForm_comm, familyPairing_traceForm, familyVector_sq]
    simp only [one_mul, traceForm_self]
  rw [mixed_product_mass X Y he, ← ht, ← traceForm_sub]
  exact (traceForm_abs_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((hx.pairing_le X).trans (hx.norm_le hd)))

theorem familyComplement_conjugate_norm (u : UnitaryMatrix d) (X : ι → ComplexMatrix d) :
    ‖matrixVector (familyComplement (conjugateFamily u X))‖ =
      ‖matrixVector (familyComplement X)‖ := by
  rw [← familyComplement_conjugate, matrixVector_mul_right_norm, matrixVector_mul_left_norm]

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

theorem mixed_mass (u : UnitarySequence U.size) :
    Tendsto (fun n => ‖familyVector (familyProduct (M.X n)
      (conjugateFamily (u n) (M.X n)))‖ ^ 2) (hyperfilter ℕ) (𝓝 1) := by
  let f (n) := ‖familyVector (familyProduct (M.X n) (conjugateFamily (u n) (M.X n)))‖ ^ 2
  have ht : Tendsto (fun n => ‖familyVector (M.X n)‖ ^ 2 - f n) (hyperfilter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ M.complement
    filter_upwards with n
    rw [Real.norm_eq_abs]
    exact (mixed_mass_bound (M.contractive n) (M.symmetric n) (U.positive n)
      (conjugateFamily (u n) (M.X n))).trans_eq (familyComplement_conjugate_norm _ _)
  simpa only [sub_zero, sub_sub_cancel] using M.mass.sub ht

end MaximizingFamily

end

end B0191
