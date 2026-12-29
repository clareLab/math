module

public import B0177.Envelope.Retraction
public import Mathlib.Algebra.Group.End

@[expose] public noncomputable section

namespace B0177

universe u

variable {W G : Type u} [Ring W] [Ring G]

def triangularAction (f : W →+* G) (g : W →+ G) : W →+* AddMonoid.End (W × G) where
  toFun a :=
    { toFun := fun x => (a * x.1, f a * (x.2 - g x.1) + g (a * x.1))
      map_zero' := by simp
      map_add' := by
        rintro ⟨x, y⟩ ⟨z, t⟩
        simp only [Prod.mk_add_mk, mul_add, map_add, mul_sub]
        exact Prod.ext rfl (by dsimp; abel) }
  map_one' := by
    apply AddMonoidHom.ext
    rintro ⟨x, y⟩
    change ((1 : W) * x, f 1 * (y - g x) + g (1 * x)) = (x, y)
    simp
  map_zero' := by
    apply AddMonoidHom.ext
    rintro ⟨x, y⟩
    change ((0 : W) * x, f 0 * (y - g x) + g (0 * x)) = (0, 0)
    simp
  map_add' := by
    intro a b
    apply AddMonoidHom.ext
    rintro ⟨x, y⟩
    change ((a + b) * x, f (a + b) * (y - g x) + g ((a + b) * x)) =
      (a * x + b * x, (f a * (y - g x) + g (a * x)) + (f b * (y - g x) + g (b * x)))
    simp only [add_mul, map_add]
    exact Prod.ext rfl (by dsimp; abel)
  map_mul' := by
    intro a b
    apply AddMonoidHom.ext
    rintro ⟨x, y⟩
    change (a * b * x, f (a * b) * (y - g x) + g (a * b * x)) =
      (a * (b * x), f a * (f b * (y - g x) + g (b * x) - g (b * x)) + g (a * (b * x)))
    rw [add_sub_cancel_right, map_mul, mul_assoc, mul_assoc]

theorem IsRingEpi.commutes_of_comp {R V : Type u} [Ring R] [Ring V] {i : R →+* V} (hi : IsRingEpi i)
    (j : V →+* W) (f : W →+* G) (g : W →+ G) (h1 : g 1 = 1)
    (h : ∀ a x, g (j (i a) * x) = f (j (i a)) * g x) (v : V) :
    g (j v) = f (j v) := by
  have he : (triangularAction f g).comp j = (triangularAction f 0).comp j := by
    apply hi
    apply RingHom.ext
    intro a
    apply AddMonoidHom.ext
    rintro ⟨x, y⟩
    change (j (i a) * x, f (j (i a)) * (y - g x) + g (j (i a) * x)) =
      (j (i a) * x, f (j (i a)) * (y - 0) + 0)
    rw [h, mul_sub, sub_add_cancel, sub_zero, add_zero]
  have hv := congrArg (fun q : AddMonoid.End (W × G) => (q (1, 1)).2)
    (RingHom.congr_fun he v)
  change f (j v) * (1 - g 1) + g (j v * 1) = f (j v) * (1 - 0) + 0 at hv
  simpa [h1] using hv

end B0177
