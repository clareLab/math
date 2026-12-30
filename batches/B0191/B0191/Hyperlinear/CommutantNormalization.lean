module

public import B0191.Hyperlinear.LeftDisplacement

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Statements

variable {d : ℕ}

theorem conjugationMatrix_leftMatrix (u v : UnitaryMatrix d) :
    conjugationMatrix u * leftMatrix v.val * star (conjugationMatrix u) =
      leftMatrix (u * v * u⁻¹).val := by
  apply eq_of_applyToFamily_eq
  intro X
  rw [conjugationMatrix_star, applyToFamily_comp, applyToFamily_comp,
    applyToFamily_conjugationMatrix, applyToFamily_leftMatrix,
    applyToFamily_conjugationMatrix, applyToFamily_leftMatrix]
  funext i
  simp only [conjugateFamily, inv_inv]
  change u.val * (v.val * (star u.val * X i * u.val)) * star u.val =
    u.val * v.val * star u.val * X i
  simp only [mul_assoc, u.property.2, mul_one]

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H) {v : UnitarySequence U.size}

theorem leftAction_conjugate (t : G) (v : UnitarySequence U.size) :
    conjugation U t * leftAction (U := U) v * (conjugation U t)⁻¹ =
      leftAction (U := U) ((fun n => U.unitary n t) * v * (fun n => U.unitary n t)⁻¹) := by
  funext n
  exact Subtype.ext (conjugationMatrix_leftMatrix (U.unitary n t) (v n))

theorem commutes_leftAction (hv : unitaryClass v ∈ U.commutant H) :
    M.Commutes (leftAction (U := U) v) := by
  have he (n) : applyToFamily (leftAction (U := U) v n).val (M.X n) =
      fun i => (v n).val * M.X n i := applyToFamily_leftMatrix _ _
  apply M.commutes_of_invariant
  · intro n
    rw [he]
    exact (M.contractive n).unitary_left _
  · intro a ha
    have ht := (U.mem_commutant_iff.mp hv ⟨a, ha⟩).add (M.invariant a ha)
    rw [add_zero] at ht
    simp only [he]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => familyDisplacement_left (M.contractive n) (U.unitary n a) (v n)) ht

theorem mem_commutant_of_commutes (hH : IsInfranormal H) (hg : U.HasMatrixGap)
    (hv : M.Commutes (leftAction (U := U) v)) : unitaryClass v ∈ U.commutant H := by
  apply U.mem_commutant_iff.mpr
  intro a
  have he (n) : applyToFamily (leftAction (U := U) v n).val (M.X n) =
      fun i => (v n).val * M.X n i := applyToFamily_leftMatrix _ _
  have hi := hv.preservesFamily hH hg a a.property
  simp only [he] at hi
  have ht := (hi.add (M.invariant a a.property)).add (M.complement.const_mul 2)
  rw [mul_zero, add_zero, add_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => unitaryDistance_left (M.contractive n) (U.unitary n a) (v n)) ht

include M in
theorem conj_mem_commutant (hH : IsInfranormal H) (hg : U.HasMatrixGap)
    {t : G} (ht : ∀ a ∈ H, t * a * t⁻¹ ∈ H) {x : UnitaryUltraproduct U.size}
    (hx : x ∈ U.commutant H) :
    U.toMonoidHom t * x * (U.toMonoidHom t)⁻¹ ∈ U.commutant H := by
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (unitaryNullSubgroup U.size) x
  have hu := M.commutes_conjugation ht
  have hv := M.commutes_leftAction (v := v) hx
  have hh := (hu.mul hv).mul hu.inv
  rw [leftAction_conjugate] at hh
  have hc := M.mem_commutant_of_commutes hH hg hh
  rw [map_mul, map_mul, map_inv] at hc
  exact hc

end MaximizingFamily

end

end B0191
