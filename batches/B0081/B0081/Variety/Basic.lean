module

public import B0081.Statements.Main
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

@[expose] public noncomputable section

namespace B0081

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

variable {k : Type u} [Field k]

theorem varietyClass_eq_of_iso {X Y : Variety k} (e : X ≅ Y) :
    varietyClass X = varietyClass Y := by
  rw [varietyClass, varietyClass, show toSkeleton X = toSkeleton Y from Quotient.sound ⟨e⟩]

theorem varietyClass_tensor (X Y : Variety k) :
    varietyClass (X ⊗ Y) = varietyClass X * varietyClass Y := by
  rw [varietyClass, varietyClass, varietyClass, Skeleton.toSkeleton_tensorObj, map_mul, map_mul]

theorem varietyClass_unit : varietyClass (𝟙_ (Variety k)) = 1 := by
  rw [varietyClass, ← Skeleton.one_eq, map_one, map_one]

theorem varietyClass_scissor {X Z U : Variety k} (i : Z ⟶ X) (j : U ⟶ X)
    (hi : IsClosedImmersion i.hom.left) (hj : IsOpenImmersion j.hom.left)
    (h : Set.range j.hom.left = (Set.range i.hom.left)ᶜ) :
    varietyClass X = varietyClass Z + varietyClass U := by
  have hr := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (show _ ∈ scissorRelations k from ⟨X, Z, U, i, j, hi, hj, h, rfl⟩))
  rw [map_sub, map_sub] at hr
  simp only [varietyClass]
  linear_combination hr

theorem varietyClass_eq_zero (X : Variety k) [IsEmpty X.obj.left] : varietyClass X = 0 := by
  have h := varietyClass_scissor (𝟙 X) (𝟙 X) inferInstance inferInstance
    (Set.ext fun x ↦ isEmptyElim x)
  linear_combination -h

variable (k) in
def Variety.empty : Variety k :=
  ⟨Over.mk (Scheme.emptyTo (Spec (.of k))),
    inferInstanceAs (LocallyOfFiniteType (Scheme.emptyTo _)),
    inferInstanceAs (QuasiCompact (Scheme.emptyTo _)),
    inferInstanceAs (IsSeparated (Scheme.emptyTo _))⟩

instance : IsEmpty (Variety.empty k).obj.left :=
  inferInstanceAs (IsEmpty (∅ : Scheme.{u}))

def Variety.emptyHom (X : Variety k) : Variety.empty k ⟶ X :=
  ObjectProperty.homMk (Over.homMk (Scheme.emptyTo _) (Scheme.empty_ext _ _))

theorem varietyClass_eq_of_isClosedImmersion_of_surjective {X Z : Variety k} (i : Z ⟶ X)
    (hi : IsClosedImmersion i.hom.left) (hs : Function.Surjective i.hom.left) :
    varietyClass Z = varietyClass X := by
  rw [varietyClass_scissor i (Variety.emptyHom X) hi inferInstance,
    varietyClass_eq_zero (Variety.empty k), add_zero]
  rw [Set.range_eq_univ.mpr hs, Set.compl_univ]
  exact Set.range_eq_empty _

end B0081
