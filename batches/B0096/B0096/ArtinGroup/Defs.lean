module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

namespace B0096

section ArtinGroups

variable {W : Type*} (Gr : SimpleGraph W)

def commutatorRelators : Set (FreeGroup W) :=
  {r | ∃ u v, Gr.Adj u v ∧
    r = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹}

abbrev RightAngledArtinGroup : Type _ :=
  PresentedGroup (commutatorRelators Gr)

variable {Gr}

def RightAngledArtinGroup.ofIso (f : Gr ≃g Gr) :
    RightAngledArtinGroup Gr →* RightAngledArtinGroup Gr :=
  PresentedGroup.toGroup (f := fun w => PresentedGroup.of (f w)) (by
    rintro _ ⟨u, v, h, rfl⟩
    have hr : FreeGroup.of (f u) * FreeGroup.of (f v) * (FreeGroup.of (f u))⁻¹ *
        (FreeGroup.of (f v))⁻¹ ∈ commutatorRelators Gr := ⟨f u, f v, f.map_rel_iff.2 h, rfl⟩
    simpa [PresentedGroup.of] using PresentedGroup.one_of_mem hr)

theorem RightAngledArtinGroup.ofIso_of (f : Gr ≃g Gr) (w : W) :
    RightAngledArtinGroup.ofIso f (PresentedGroup.of w) = PresentedGroup.of (f w) :=
  PresentedGroup.toGroup.of _

theorem RightAngledArtinGroup.ofIso_mul (f g : Gr ≃g Gr) :
    RightAngledArtinGroup.ofIso (f * g) =
      (RightAngledArtinGroup.ofIso f).comp (RightAngledArtinGroup.ofIso g) :=
  PresentedGroup.ext fun w => by
    simp [RightAngledArtinGroup.ofIso_of, RelIso.mul_apply]

theorem RightAngledArtinGroup.ofIso_one :
    RightAngledArtinGroup.ofIso (1 : Gr ≃g Gr) = MonoidHom.id _ :=
  PresentedGroup.ext fun w => by
    simp [RightAngledArtinGroup.ofIso_of, RelIso.one_apply]

def RightAngledArtinGroup.autHom : (Gr ≃g Gr) →* MulAut (RightAngledArtinGroup Gr) where
  toFun f :=
    { toFun := RightAngledArtinGroup.ofIso f
      invFun := RightAngledArtinGroup.ofIso f⁻¹
      left_inv := fun x => by
        rw [← MonoidHom.comp_apply, ← RightAngledArtinGroup.ofIso_mul, inv_mul_cancel,
          RightAngledArtinGroup.ofIso_one, MonoidHom.id_apply]
      right_inv := fun x => by
        rw [← MonoidHom.comp_apply, ← RightAngledArtinGroup.ofIso_mul, mul_inv_cancel,
          RightAngledArtinGroup.ofIso_one, MonoidHom.id_apply]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun x => by
    simp [RightAngledArtinGroup.ofIso_one]
  map_mul' f g := MulEquiv.ext fun x => by
    simp [RightAngledArtinGroup.ofIso_mul]

end ArtinGroups

end B0096
