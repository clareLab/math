module

public import B0081.Permutation.Basic
public import B0081.Burnside.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

@[expose] public noncomputable section

namespace B0081

open MulAction Module

variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y]

theorem marks_zpowers (g : G) :
    marks G X (Subgroup.zpowers g) = Nat.card {x : X // g • x = x} := by
  rw [marks]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [mem_fixedPoints_subgroup]
  constructor
  · intro h
    exact h g (Subgroup.mem_zpowers g)
  · intro h
    have key : ∀ n : ℤ, g ^ n • x = x := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add_one, mul_smul, h, ih]
      | pred n ih => rw [zpow_sub_one, mul_smul, inv_smul_eq_iff.mpr h.symm, ih]
    intro a ha
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact key n

variable (R : Type*) [CommRing R]

theorem trace_permutation [Fintype X] (g : G) :
    LinearMap.trace R (X →₀ R) (Finsupp.lmapDomain R R (g • · : X → X)) =
      (Nat.card {x : X // g • x = x} : R) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R Finsupp.basisSingleOne, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.basisSingleOne_repr,
    LinearEquiv.refl_apply, Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_fixedBy_eq_of_isomorphicPermutationModules [CharZero R] [Fintype X] [Fintype Y]
    (h : IsomorphicPermutationModules R G X Y) (g : G) :
    Nat.card {x : X // g • x = x} = Nat.card {y : Y // g • y = y} := by
  obtain ⟨E, hE⟩ := isomorphicPermutationModules_iff.mp h
  have h1 : Finsupp.lmapDomain R R (g • · : Y → Y) =
      E.conj (Finsupp.lmapDomain R R (g • · : X → X)) := by
    rw [LinearEquiv.conj_apply, hE g, LinearMap.comp_assoc, LinearEquiv.comp_symm,
      LinearMap.comp_id]
  have h2 := LinearMap.trace_conj' (Finsupp.lmapDomain R R (g • · : X → X)) E
  rw [← h1, trace_permutation, trace_permutation] at h2
  exact (Nat.cast_injective h2).symm

end B0081
