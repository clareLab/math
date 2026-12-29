module

public import B0188.ProP.FoxTensorGrading

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {R : Type u} [Field R]
  {f : G →* Multiplicative ℤ_[p]} {t : Multiplicative ℤ_[p] →* G} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R
local notation "π" => quotientEvaluation R

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

namespace Presentation

variable {D} (P : Presentation D)

local notation "B" => MonoidAlgebra R (GroupQuotient P.U)

variable (n : ℕ)

def scalarAugmentation : B →ₗ[R] R where
  toFun x := (augmentation R P.U x).coeff 1
  map_add' x y := by rw [map_add (augmentation R P.U), coeff_add, Finsupp.add_apply]
  map_smul' a x := by rw [map_smul (augmentation R P.U), coeff_smul_apply]; rfl

def expandedAugmentation : P.expandedSpace n →ₗ[R] R :=
  P.scalarAugmentation ∘ₗ LinearMap.fst R _ _

theorem expandedAugmentation_one : P.expandedAugmentation n (1, 0, 0) = 1 := by
  change (augmentation R P.U 1).coeff 1 = 1
  rw [map_one (augmentation R P.U), one_def, coeff_single, Finsupp.single_eq_same]

theorem expandedAugmentation_action (g : G) (x : P.expandedSpace n) :
    P.expandedAugmentation n (P.expandedAction n g x) = P.expandedAugmentation n x := by
  rw [P.expandedAction_apply]
  change (augmentation R P.U (π P.U (groupElement R g) * x.1)).coeff 1 =
    (augmentation R P.U x.1).coeff 1
  rw [map_mul (augmentation R P.U), augmentation_groupElement, one_mul]

theorem expandedAugmentation_differential [NeZero n] (ht : Continuous t)
    (x : P.expandedSpace n) :
    P.expandedAugmentation n (P.expandedDifferential n x) = 0 := by
  have hh := (P.mem_range_differentialOne_iff ht _).mp
    (LinearMap.mem_range_self P.differentialOne (x.2.1 0))
  change (augmentation R P.U (P.differentialOne (x.2.1 0))).coeff 1 = 0
  rw [hh]
  rfl

theorem expandedAugmentation_refinement {Q : Presentation D} (h : Refinement P Q)
    (x : Q.expandedSpace n) :
    P.expandedAugmentation n (h.expandedMap n x) = Q.expandedAugmentation n x := by
  change (augmentation R P.U (quotientAlgebraMap R h.le x.1)).coeff 1 =
    (augmentation R Q.U x.1).coeff 1
  congr 2
  generalize x.1 = y
  induction y using induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single g a => simp only [augmentation, quotientAlgebraMap, mapDomainAlgHom_apply,
      mapDomain_single]

theorem expandedProjection_eq (Q : Presentation D) (x : Q.expandedSpace n) :
    P.expandedProjection Q n x = Q.expandedAugmentation n x •
      ((1, 0, 0) : P.expandedSpace n) := by
  let y := augmentation R Q.U x.1
  have hy : y = y.coeff 1 • single 1 (1 : R) := by
    conv_lhs => rw [eq_sum_univ_smul_single y]
    rw [Fintype.sum_unique]
  refine Prod.ext ?_ (Prod.ext (smul_zero _).symm (smul_zero _).symm)
  change mapDomainAlgHom R R (1 : Unit →* GroupQuotient P.U) y = y.coeff 1 • (1 : B)
  conv_lhs => rw [hy, map_smul, mapDomainAlgHom_apply, mapDomain_single]
  rfl

end Presentation

end FoxDerivatives

end B0188
