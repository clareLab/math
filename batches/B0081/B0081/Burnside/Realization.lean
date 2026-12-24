module

public import B0081.Burnside.Basic
public import B0081.Galois.FiniteSets
public import B0081.Variety.Affine
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public noncomputable section

namespace B0081

universe u

open AlgebraicGeometry CategoryTheory Polynomial TensorProduct

variable (k D : Type u) [Field k] [Field D] [Algebra k D] [FiniteDimensional k D]

section Classes

variable (S T : Type u) [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T] [Finite S] [Finite T]

variable {S T} in
theorem specClass_equivariantMaps_congr (e : S ≃ T)
    (he : ∀ (g : D ≃ₐ[k] D) (s : S), e (g • s) = g • e s) :
    specClass k (equivariantMaps k D S) = specClass k (equivariantMaps k D T) :=
  specClass_congr (equivariantMapsCongr k D S T e he)

theorem specClass_equivariantMaps_sum : specClass k (equivariantMaps k D (S ⊕ T)) =
    specClass k (equivariantMaps k D S) + specClass k (equivariantMaps k D T) := by
  rw [specClass_congr (equivariantMapsSumEquiv k D S T), specClass_prod]

variable [IsGalois k D] in
theorem specClass_equivariantMaps_prod : specClass k (equivariantMaps k D (S × T)) =
    specClass k (equivariantMaps k D S) * specClass k (equivariantMaps k D T) := by
  rw [← specClass_congr
    (A := equivariantMaps k D S ⊗[k] equivariantMaps k D T) (equivariantMapsProdEquiv k D S T),
    specClass_tensorProduct]

variable [IsGalois k D] in
theorem specClass_equivariantMaps_unique [Unique S] : specClass k (equivariantMaps k D S) = 1 := by
  rw [specClass_congr (equivariantMapsUnique k D S), specClass_self]

theorem specClass_equivariantMaps_empty [IsEmpty S] : specClass k (equivariantMaps k D S) = 0 := by
  have : Subsingleton (equivariantMaps k D S) :=
    ⟨fun a b ↦ Subtype.ext (funext fun s ↦ isEmptyElim s)⟩
  exact specClass_eq_zero

end Classes

theorem specClass_equivariantMaps_sub_eq_of_marks {X Y X' Y' : Type u} [Finite X] [Finite Y]
    [Finite X'] [Finite Y'] [MulAction (D ≃ₐ[k] D) X] [MulAction (D ≃ₐ[k] D) Y]
    [MulAction (D ≃ₐ[k] D) X'] [MulAction (D ≃ₐ[k] D) Y']
    (h : burnsideClass (D ≃ₐ[k] D) X - burnsideClass (D ≃ₐ[k] D) Y =
      burnsideClass (D ≃ₐ[k] D) X' - burnsideClass (D ≃ₐ[k] D) Y') :
    specClass k (equivariantMaps k D X) - specClass k (equivariantMaps k D Y) =
      specClass k (equivariantMaps k D X') - specClass k (equivariantMaps k D Y') := by
  have hm : marks (D ≃ₐ[k] D) (X ⊕ Y') = marks (D ≃ₐ[k] D) (X' ⊕ Y) := by
    have := congrArg Subtype.val h
    simp only [AddSubgroupClass.coe_sub, coe_burnsideClass] at this
    rw [marks_sum, marks_sum]
    linear_combination this
  obtain ⟨e, he⟩ := exists_equiv_of_marks_eq hm
  have := specClass_equivariantMaps_congr k D e he
  rw [specClass_equivariantMaps_sum, specClass_equivariantMaps_sum] at this
  linear_combination this

def realizationFun (f : burnsideRing (D ≃ₐ[k] D)) : GrothendieckRing k :=
  Classical.choose (show ∃ z, ∃ (X Y : Type u) (_ : Fintype X) (_ : Fintype Y)
      (_ : MulAction (D ≃ₐ[k] D) X) (_ : MulAction (D ≃ₐ[k] D) Y),
        f = burnsideClass _ X - burnsideClass _ Y ∧
          z = specClass k (equivariantMaps k D X) - specClass k (equivariantMaps k D Y) by
    obtain ⟨X, Y, _, _, _, _, h⟩ := exists_eq_burnsideClass_sub _ f
    exact ⟨_, X, Y, inferInstance, inferInstance, inferInstance, inferInstance, h, rfl⟩)

theorem realizationFun_eq (f : burnsideRing (D ≃ₐ[k] D)) {X Y : Type u} [Finite X] [Finite Y]
    [MulAction (D ≃ₐ[k] D) X] [MulAction (D ≃ₐ[k] D) Y]
    (h : f = burnsideClass (D ≃ₐ[k] D) X - burnsideClass (D ≃ₐ[k] D) Y) :
    realizationFun k D f =
      specClass k (equivariantMaps k D X) - specClass k (equivariantMaps k D Y) := by
  refine Classical.some_spec₂ (· = _) fun z hz ↦ ?_
  obtain ⟨X', Y', _, _, _, _, h', rfl⟩ := hz
  exact specClass_equivariantMaps_sub_eq_of_marks k D (h'.symm.trans h)

variable [IsGalois k D]

def realization : burnsideRing (D ≃ₐ[k] D) →+* GrothendieckRing k where
  toFun := realizationFun k D
  map_one' := by
    let : MulAction (D ≃ₐ[k] D) PUnit.{u + 1} := trivialMulAction _ _
    let : MulAction (D ≃ₐ[k] D) PEmpty.{u + 1} := trivialMulAction _ _
    rw [realizationFun_eq k D 1 (X := PUnit.{u + 1}) (Y := PEmpty.{u + 1})
      (by rw [burnsideClass_unique, burnsideClass_empty _ PEmpty, sub_zero]),
      specClass_equivariantMaps_unique, specClass_equivariantMaps_empty k D PEmpty, sub_zero]
  map_mul' f f' := by
    obtain ⟨X, Y, _, _, _, _, rfl⟩ := exists_eq_burnsideClass_sub _ f
    obtain ⟨X', Y', _, _, _, _, rfl⟩ := exists_eq_burnsideClass_sub _ f'
    rw [realizationFun_eq k D _ rfl, realizationFun_eq k D _ rfl,
      realizationFun_eq k D _ (X := X × X' ⊕ Y × Y') (Y := X × Y' ⊕ Y × X') (by
        rw [burnsideClass_sum, burnsideClass_sum, burnsideClass_prod, burnsideClass_prod,
          burnsideClass_prod, burnsideClass_prod]
        ring)]
    rw [specClass_equivariantMaps_sum, specClass_equivariantMaps_sum,
      specClass_equivariantMaps_prod, specClass_equivariantMaps_prod,
      specClass_equivariantMaps_prod, specClass_equivariantMaps_prod]
    ring
  map_zero' := by
    let : MulAction (D ≃ₐ[k] D) PEmpty.{u + 1} := trivialMulAction _ _
    rw [realizationFun_eq k D 0 (X := PEmpty.{u + 1}) (Y := PEmpty.{u + 1}) (sub_self _).symm,
      sub_self]
  map_add' f f' := by
    obtain ⟨X, Y, _, _, _, _, rfl⟩ := exists_eq_burnsideClass_sub _ f
    obtain ⟨X', Y', _, _, _, _, rfl⟩ := exists_eq_burnsideClass_sub _ f'
    rw [realizationFun_eq k D _ rfl, realizationFun_eq k D _ rfl,
      realizationFun_eq k D _ (X := X ⊕ X') (Y := Y ⊕ Y') (by
        rw [burnsideClass_sum, burnsideClass_sum]
        ring)]
    rw [specClass_equivariantMaps_sum, specClass_equivariantMaps_sum]
    ring

theorem realization_burnsideClass (S : Type u) [Finite S] [MulAction (D ≃ₐ[k] D) S] :
    realization k D (burnsideClass (D ≃ₐ[k] D) S) = specClass k (equivariantMaps k D S) := by
  let : MulAction (D ≃ₐ[k] D) PEmpty.{u + 1} := trivialMulAction _ _
  change realizationFun k D _ = _
  rw [realizationFun_eq k D _ (X := S) (Y := PEmpty.{u + 1})
    (by rw [burnsideClass_empty _ PEmpty, sub_zero]), specClass_equivariantMaps_empty k D PEmpty,
    sub_zero]

theorem realization_sub (S T : Type u) [Finite S] [Finite T] [MulAction (D ≃ₐ[k] D) S]
    [MulAction (D ≃ₐ[k] D) T] :
    realization k D (burnsideClass (D ≃ₐ[k] D) S - burnsideClass (D ≃ₐ[k] D) T) =
      specClass k (equivariantMaps k D S) - specClass k (equivariantMaps k D T) := by
  rw [map_sub, realization_burnsideClass, realization_burnsideClass]

def realizationEval : (burnsideRing (D ≃ₐ[k] D))[X] →+* GrothendieckRing k :=
  eval₂RingHom (realization k D) (lefschetzClass k)

end B0081
