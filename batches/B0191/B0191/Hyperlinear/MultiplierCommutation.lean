module

public import B0191.Hyperlinear.MultiplierBounds

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Statements

variable {d : ℕ}

theorem familyVector_unit (A : ComplexMatrix d) :
    ‖familyVector (fun _ : Unit => A)‖ = ‖matrixVector A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq, Fintype.sum_unique]

theorem familyDisplacement_unit (A : ComplexMatrix d) (u : UnitaryMatrix d) :
    familyDisplacement (fun _ : Unit => A) u =
      ‖matrixVector (star u.val * A * u.val - A)‖ := by
  rw [← familyDisplacement_inv, familyDisplacement, ← map_sub]
  have he : conjugateFamily u⁻¹ (fun _ : Unit => A) - (fun _ => A) =
      (fun _ => star u.val * A * u.val - A) := by
    funext i
    simp only [Pi.sub_apply, conjugateFamily, inv_inv]
    rfl
  rw [he, familyVector_unit]

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

theorem multiplier_contractive (n : ℕ) :
    IsContractiveFamily (fun _ : Unit => M.multiplier n) := by
  constructor
  · intro A
    rw [familyVector_unit]
    exact familyPairing_bound (M.image_contractive n) (M.contractive n) A
  · intro A
    rw [familyVector_unit]
    exact familyPairing_left_bound (M.image_contractive n) (M.contractive n) A

theorem multiplier_difference (n : ℕ) (t : G) :
    familyDisplacement (fun _ : Unit => M.multiplier n) (U.unitary n t) ≤
      (‖familyVector (familyProduct (M.X n) (M.conjugateImage t n)) -
        familyVector (familyProduct (M.image n) (M.conjugate t n))‖ +
      ‖matrixVector (familyComplement (M.X n))‖ +
      ‖familyVector (fun i => M.X n i * M.multiplier n) - familyVector (M.image n)‖) +
      2 * ‖matrixVector (familyComplement (M.X n))‖ := by
  have he : star (U.unitary n t).val * M.multiplier n * (U.unitary n t).val =
      familyPairing (M.conjugateImage t n) (M.conjugate t n) := by
    unfold conjugateImage conjugate multiplier
    rw [familyPairing_conjugation]
    change _ = _ * _ * star (star (U.unitary n t).val)
    rw [star_star]
    rfl
  have hh := mixed_multiplier_bound (M.X n) (M.conjugateImage t n)
    (M.conjugate_contractive t n) (M.image_contractive n)
  have hc : ‖matrixVector (familyComplement (M.conjugate t n))‖ =
      ‖matrixVector (familyComplement (M.X n))‖ := familyComplement_conjugate_norm _ _
  rw [hc] at hh
  rw [familyDisplacement_unit, he]
  refine (family_cancellation (M.contractive n) (M.conjugate_contractive t n)
    (M.image_contractive n) ((M.image_contractive n).conjugate (U.unitary n t)⁻¹)
    (M.symmetric n)).trans (add_le_add_left ?_ _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (familyVector (M.image n)) _).trans
    (add_le_add hh (norm_sub_rev _ _).le)

theorem multiplier_invariant (hH : IsInfranormal H) :
    U.PreservesFamily ⊤ (fun n (_ : Unit) => M.multiplier n) := by
  unfold IsInfranormal at hH
  refine U.preservesFamily_of_generators M.multiplier_contractive (le_of_eq hH.symm) ?_
  intro t ht
  have hh := (((M.mixed_difference ht).add M.complement).add M.multiplier_approximation).add
    (M.complement.const_mul 2)
  simp only [mul_zero, add_zero] at hh
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => M.multiplier_difference n t) hh

theorem multiplier_commutes (hH : IsInfranormal H) (g : G) :
    Tendsto (fun n => ‖matrixVector ((U.unitary n g).val * M.multiplier n -
      M.multiplier n * (U.unitary n g).val)‖) (hyperfilter ℕ) (𝓝 0) := by
  have hh := M.multiplier_invariant hH g (Subgroup.mem_top g)
  simpa only [familyDisplacement_eq, familyVector_unit] using hh

end MaximizingFamily

end

end B0191
