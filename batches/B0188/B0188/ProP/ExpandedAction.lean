module

public import B0188.ProP.FoxTensorProduct
public import B0188.ProP.TensorBasis
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.RingTheory.AlgebraTower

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

def expandedAction (n : ℕ) : G →* Module.End R (P.expandedSpace n) :=
  let L : B →ₐ[R] Module.End R (P.expandedSpace n) := Algebra.lsmul R R _
  L.toMonoidHom.comp
    ((MonoidAlgebra.of R (GroupQuotient P.U)).comp (QuotientGroup.mk' P.U.toSubgroup))

theorem expandedAction_apply (n : ℕ) (g : G) (x : P.expandedSpace n) :
    P.expandedAction n g x = single (QuotientGroup.mk' P.U.toSubgroup g) (1 : R) • x := rfl

theorem expandedAction_eq_one (n : ℕ) (g : G) (hg : g ∈ P.U) :
    P.expandedAction n g = 1 := by
  refine LinearMap.ext fun x => ?_
  have he : QuotientGroup.mk' P.U.toSubgroup g = 1 := by
    rw [QuotientGroup.coe_mk', QuotientGroup.eq_one_iff]
    exact hg
  rw [P.expandedAction_apply, he, ← one_def, one_smul, one_apply_eq_self]

theorem expandedAction_differential (n : ℕ) [NeZero n] (g : G) :
    P.expandedDifferential n ∘ₗ P.expandedAction n g =
      P.expandedAction n g ∘ₗ P.expandedDifferential n := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, expandedAction_apply, expandedAction_apply]
  let a := single (QuotientGroup.mk' P.U.toSubgroup g) (1 : R)
  refine Prod.ext (map_smul P.differentialOne a (x.2.1 0)) (Prod.ext (funext fun i => ?_)
    (smul_zero a).symm)
  simp only [expandedDifferential, Expansion.differential, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, LinearMap.restrictScalars_apply]
  split
  · rfl
  · exact map_smul P.differentialTwo _ _

theorem expandedAction_basis (n : ℕ) {α : Type*} (l : Module.Basis α B (P.expandedSpace n))
    (g : G) (x : GroupQuotient P.U × α) :
    P.expandedAction n g (((MonoidAlgebra.basis _ R).smulTower l) x) =
      (MonoidAlgebra.basis _ R).smulTower l
        (QuotientGroup.mk' P.U.toSubgroup g * x.1, x.2) := by
  rw [P.expandedAction_apply, Module.Basis.smulTower_apply, Module.Basis.smulTower_apply,
    basis_apply, basis_apply, smul_smul, single_mul_single, mul_one]

namespace Refinement

variable {P Q : Presentation D} (h : Refinement P Q)

theorem expandedMap_action (n : ℕ) (g : G) (x : Q.expandedSpace n) :
    h.expandedMap n (Q.expandedAction n g x) = P.expandedAction n g (h.expandedMap n x) := by
  let a := single (QuotientGroup.mk' Q.U.toSubgroup g) (1 : R)
  have he : quotientAlgebraMap R h.le a =
      single (QuotientGroup.mk' P.U.toSubgroup g) (1 : R) := by
    rw [quotientAlgebraMap, mapDomainAlgHom_apply, mapDomain_single]
    rfl
  rw [Q.expandedAction_apply, P.expandedAction_apply, ← he]
  exact Prod.ext (map_mul (quotientAlgebraMap R h.le) a x.1)
    (Prod.ext (funext fun i => h.one_smul a (x.2.1 i)) (h.two_smul a x.2.2))

end Refinement

end Presentation

end FoxDerivatives

end B0188
