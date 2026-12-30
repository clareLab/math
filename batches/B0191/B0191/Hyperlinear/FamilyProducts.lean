module

public import B0191.Hyperlinear.InvariantFamilies

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}
  {X : ι → ComplexMatrix d} {Y : κ → ComplexMatrix d}

def familyProduct (X : ι → ComplexMatrix d) (Y : κ → ComplexMatrix d) :
    ι × κ → ComplexMatrix d := fun p => X p.1 * Y p.2

theorem IsContractiveFamily.product_left (hx : IsContractiveFamily X)
    (Y : κ → ComplexMatrix d) :
    ‖familyVector (familyProduct X Y)‖ ≤ ‖familyVector Y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq, familyVector_sq,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (hx.2 (Y j)) 2
  rw [familyVector_sq] at h
  exact h

theorem IsContractiveFamily.product_right (hy : IsContractiveFamily Y)
    (X : ι → ComplexMatrix d) :
    ‖familyVector (familyProduct X Y)‖ ≤ ‖familyVector X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq, familyVector_sq,
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (hy.1 (X i)) 2
  rw [familyVector_sq] at h
  exact h

theorem IsContractiveFamily.product (hx : IsContractiveFamily X)
    (hy : IsContractiveFamily Y) : IsContractiveFamily (familyProduct X Y) := by
  constructor
  · intro A
    have he : (fun p => A * familyProduct X Y p) = familyProduct (fun i => A * X i) Y := by
      funext p
      exact (mul_assoc A _ _).symm
    rw [he]
    exact (hy.product_right _).trans (hx.1 A)
  · intro A
    have he : (fun p => familyProduct X Y p * A) = familyProduct X (fun j => Y j * A) := by
      funext p
      exact mul_assoc _ _ _
    rw [he]
    exact (hx.product_left _).trans (hy.2 A)

theorem familyDisplacement_eq (X : ι → ComplexMatrix d) (u : UnitaryMatrix d) :
    familyDisplacement X u = ‖familyVector (fun i => u.val * X i - X i * u.val)‖ := by
  unfold familyDisplacement
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← familyConjugation_apply,
    family_displacement_sq, familyVector_sq]

theorem familyDisplacement_product (hx : IsContractiveFamily X)
    (hy : IsContractiveFamily Y) (u : UnitaryMatrix d) :
    familyDisplacement (familyProduct X Y) u ≤ familyDisplacement X u + familyDisplacement Y u := by
  let f (z : ComplexMatrix d) := u.val * z - z * u.val
  have he : (fun p => f (familyProduct X Y p)) =
      familyProduct (fun i => f (X i)) Y + familyProduct X (fun j => f (Y j)) := by
    funext p
    simp only [familyProduct, Pi.add_apply, f, sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]
  rw [familyDisplacement_eq, familyDisplacement_eq, familyDisplacement_eq]
  change ‖familyVector (fun p => f (familyProduct X Y p))‖ ≤ _
  rw [he, map_add]
  exact (norm_add_le _ _).trans (add_le_add (hy.product_right _) (hx.product_left _))

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  {V : ∀ n, I n → ComplexMatrix (U.size n)} {W : ∀ n, J n → ComplexMatrix (U.size n)}

theorem UnitaryModel.PreservesFamily.product (hv : U.PreservesFamily H V)
    (hw : U.PreservesFamily H W) (hV : ∀ n, IsContractiveFamily (V n))
    (hW : ∀ n, IsContractiveFamily (W n)) :
    U.PreservesFamily H (fun n => familyProduct (V n) (W n)) := by
  intro a ha
  have ht := (hv a ha).add (hw a ha)
  rw [add_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => familyDisplacement_product (hV n) (hW n) (U.unitary n a)) ht

end

end B0191
