module

public import B0191.Hyperlinear.ResolventTraceBound
public import B0191.Hyperlinear.FamilyDisplacement

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {d : ℕ}

def IsContractiveFamily (X : ι → ComplexMatrix d) : Prop :=
  (∀ A : ComplexMatrix d, ‖familyVector (fun i => A * X i)‖ ≤ ‖matrixVector A‖) ∧
  ∀ A : ComplexMatrix d, ‖familyVector (fun i => X i * A)‖ ≤ ‖matrixVector A‖

theorem isContractiveFamily_of_sums {X : ι → ComplexMatrix d}
    (h₁ : (1 - ∑ i, star (X i) * X i).PosSemidef)
    (h₂ : (1 - ∑ i, X i * star (X i)).PosSemidef) : IsContractiveFamily X := by
  constructor
  · intro A
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq]
    have hh := normalizedTrace_mul_mono h₂ (Matrix.posSemidef_conjTranspose_mul_self A)
    rw [← Matrix.star_eq_conjTranspose, mul_one, normalizedTrace_star_mul, Finset.mul_sum,
      normalizedTrace_finset_sum] at hh
    refine le_trans (Finset.sum_le_sum fun i _ => le_of_eq ?_) hh
    rw [← normalizedTrace_star_mul, star_mul, mul_assoc,
      normalizedTrace_mul_comm (star (X i))]
    simp only [mul_assoc]
  · intro A
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq]
    have hh := normalizedTrace_mul_mono h₁ (Matrix.posSemidef_self_mul_conjTranspose A)
    rw [← Matrix.star_eq_conjTranspose, mul_one, normalizedTrace_mul_comm A,
      normalizedTrace_star_mul, Finset.mul_sum, normalizedTrace_finset_sum] at hh
    refine le_trans (Finset.sum_le_sum fun i _ => le_of_eq ?_) hh
    rw [← normalizedTrace_star_mul, star_mul, mul_assoc, normalizedTrace_mul_comm (star A),
      normalizedTrace_mul_comm (A * star A)]
    simp only [mul_assoc]

namespace IsContractiveFamily

variable {X : ι → ComplexMatrix d} (h : IsContractiveFamily X)

include h

theorem norm_le (hd : 0 < d) : ‖familyVector X‖ ≤ 1 := by
  have ht := h.1 1
  simp only [one_mul] at ht
  exact ht.trans (matrixVector_unitary_norm hd 1).le

theorem distance (U V : UnitaryMatrix d) :
    ‖familyVector (conjugateFamily U X) - familyVector (conjugateFamily V X)‖ ≤
      2 * ‖matrixVector (U.val - V.val)‖ := by
  let A := U.val - V.val
  have he : conjugateFamily U X - conjugateFamily V X =
      (fun i => A * X i * (U⁻¹).val) + (fun i => V.val * (X i * star A)) := by
    funext i
    change U.val * X i * star U.val - V.val * X i * star V.val =
      (U.val - V.val) * X i * star U.val + V.val * (X i * star (U.val - V.val))
    rw [star_sub, sub_mul, sub_mul, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc]
    abel
  rw [← map_sub, he, map_add, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (familyVector_mul_right U⁻¹ (fun i => A * X i)).le.trans (h.1 A)
  · exact (familyVector_mul_left V (fun i => X i * star A)).le.trans
      ((h.2 (star A)).trans (matrixVector_star_norm A).le)

end IsContractiveFamily

namespace UnitaryModel

variable {G : Type} [Group G] (U : UnitaryModel G)

theorem contractive_orbit_norm (n : ℕ) {X : ι → ComplexMatrix (U.size n)}
    (h : IsContractiveFamily X) (g : G) : ‖U.familyOrbit n X g‖ ≤ 1 :=
  (familyVector_conjugate_norm _ _).le.trans (h.norm_le (U.positive n))

theorem contractive_action_error (a g : G) (n : ℕ) {X : ι → ComplexMatrix (U.size n)}
    (h : IsContractiveFamily X) :
    ‖U.familyOrbit n X (a * g) -
      familyConjugation (U.unitary n a) (U.familyOrbit n X g)‖ ≤
      2 * ‖matrixVector ((U.unitary n (a * g)).val - (U.unitary n a).val *
        (U.unitary n g).val)‖ := by
  unfold familyOrbit
  rw [familyConjugation_apply, ← conjugateFamily_mul]
  exact h.distance _ _

theorem contractive_gram {I : ℕ → Type} [∀ n, Fintype (I n)]
    {X : ∀ n, I n → ComplexMatrix (U.size n)} (hp : ∀ n, IsContractiveFamily (X n)) :
    HasInvariantGram (fun n => U.familyOrbit n (X n)) := by
  intro a g h
  have ht := ((U.multiplicative a g).const_mul 2).add ((U.multiplicative a h).const_mul 2)
  rw [mul_zero, add_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards with n
  let v := U.familyOrbit n (X n)
  let y (b) := familyConjugation (U.unitary n a) (v b)
  have hi : ⟪y g, y h⟫_ℂ = ⟪v g, v h⟫_ℂ := familyConjugation_inner _ _ _
  change ‖⟪v (a * g), v (a * h)⟫_ℂ - ⟪v g, v h⟫_ℂ‖ ≤ _
  rw [← hi, ← sub_add_sub_cancel _ ⟪y g, v (a * h)⟫_ℂ, ← inner_sub_left, ← inner_sub_right]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_))
  · exact (mul_le_of_le_one_right (norm_nonneg _) (U.contractive_orbit_norm n (hp n) _)).trans
      (U.contractive_action_error a g n (hp n))
  · have hh : ‖y g‖ ≤ 1 := by
      unfold y v familyOrbit
      rw [familyConjugation_apply, familyVector_conjugate_norm]
      exact U.contractive_orbit_norm n (hp n) g
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (U.contractive_action_error a h n (hp n))

end UnitaryModel

end

end B0191
