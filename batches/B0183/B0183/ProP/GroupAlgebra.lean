module

public import B0183.ProP.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

noncomputable section

namespace B0183

open scoped TensorProduct

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

abbrev GroupQuotient (U : OpenNormalSubgroup G) := G ⧸ U.toSubgroup

def quotientHom {U V : OpenNormalSubgroup G} (h : U ≤ V) :
    GroupQuotient U →* GroupQuotient V :=
  QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) h

variable (R : Type v) [CommRing R]

def quotientAlgebraMap {U V : OpenNormalSubgroup G} (h : U ≤ V) :
    MonoidAlgebra R (GroupQuotient U) →ₐ[R] MonoidAlgebra R (GroupQuotient V) :=
  MonoidAlgebra.mapDomainAlgHom R R (quotientHom h)

variable (G) in
def completedGroupAlgebra : Subalgebra R
    (∀ U : OpenNormalSubgroup G, MonoidAlgebra R (GroupQuotient U)) where
  carrier := {x | ∀ (U V : OpenNormalSubgroup G) (h : U ≤ V), quotientAlgebraMap R h (x U) = x V}
  algebraMap_mem' r _ _ h := (quotientAlgebraMap R h).commutes r
  mul_mem' {x y} hx hy U V h := by rw [Pi.mul_apply, map_mul, hx U V h, hy U V h]; rfl
  add_mem' {x y} hx hy U V h := by rw [Pi.add_apply, map_add, hx U V h, hy U V h]; rfl

def quotientEvaluation (U : OpenNormalSubgroup G) :
    completedGroupAlgebra G R →ₐ[R] MonoidAlgebra R (GroupQuotient U) where
  toFun x := x.val U
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem quotientEvaluation_compatible {U V : OpenNormalSubgroup G} (h : U ≤ V)
    (x : completedGroupAlgebra G R) :
    quotientAlgebraMap R h (quotientEvaluation R U x) = quotientEvaluation R V x :=
  x.property U V h

variable (G) in
abbrev LocalizedGroupAlgebra := FractionRing R ⊗[R] (completedGroupAlgebra G R)

variable (G) in
def toLocalization : completedGroupAlgebra G R →ₐ[R] LocalizedGroupAlgebra G R :=
  Algebra.TensorProduct.includeRight

def fractionEvaluation (U : OpenNormalSubgroup G) :
    LocalizedGroupAlgebra G R →ₐ[FractionRing R]
      MonoidAlgebra (FractionRing R) (GroupQuotient U) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    ((MonoidAlgebra.mapAlgHom (GroupQuotient U) (Algebra.ofId R (FractionRing R))).comp
      (quotientEvaluation R U)) (fun _ _ => Algebra.commutes _ _)

theorem fractionEvaluation_tmul (U : OpenNormalSubgroup G)
    (c : FractionRing R) (x : completedGroupAlgebra G R) :
    fractionEvaluation R U (c ⊗ₜ[R] x) =
      c • MonoidAlgebra.mapRingHom _ (algebraMap R (FractionRing R)) (x.val U) := by
  rw [Algebra.smul_def]
  rfl

theorem fractionEvaluation_toLocalization (U : OpenNormalSubgroup G)
    (x : completedGroupAlgebra G R) :
    fractionEvaluation R U (toLocalization G R x) =
      MonoidAlgebra.mapRingHom _ (algebraMap R (FractionRing R)) (x.val U) := by
  change fractionEvaluation R U ((1 : FractionRing R) ⊗ₜ[R] x) = _
  rw [fractionEvaluation_tmul, one_smul]

end B0183
