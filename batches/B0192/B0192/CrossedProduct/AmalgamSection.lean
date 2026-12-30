module

public import B0192.CrossedProduct.CyclicTransversal

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B G P : Type u} [Group A] [Group B] [Group G] [Group P]
  {l : A →* G} {r : B →* G} {a : A} {b : B}

def twistedTranslation (l : A →* G) (i : A →* P) (d : G → P) :
    A →* Equiv.Perm (G → P) where
  toFun x :=
    { toFun := fun f g => d g * i x * (d (g * l x))⁻¹ * f (g * l x)
      invFun := fun f g => d g * i x⁻¹ * (d (g * l x⁻¹))⁻¹ * f (g * l x⁻¹)
      left_inv := fun f => funext fun g => by simp [mul_assoc]
      right_inv := fun f => funext fun g => by simp [mul_assoc] }
  map_one' := by
    apply Equiv.ext
    intro f
    funext g
    simp
  map_mul' := by
    intro x y
    apply Equiv.ext
    intro f
    funext g
    simp [mul_assoc]

theorem IsAmalgam.exists_section (h : IsAmalgam l r a b)
    (i : A →* P) (j : B →* P) (d : G → P)
    (hd : ∀ g, d (g * l a) = (i a)⁻¹ * d g * j b) :
    ∃ s : G → P, s 1 = 1 ∧ (∀ g x, s (g * l x) = s g * i x) ∧
      ∀ g y, s (g * r y) * d (g * r y) = s g * d g * j y := by
  let L := twistedTranslation l i 1
  let R := twistedTranslation r j d
  have he : L a = R b := by
    apply Equiv.ext
    intro f
    funext g
    simp [L, R, twistedTranslation, ← h.eq, hd, mul_assoc]
  obtain ⟨t, hl, hr⟩ := h.lift _ L R he
  have ht (x : G) (f : G → P) (g : G) : t x f g = t x 1 g * f (g * x) := by
    revert f g
    refine h.induction (fun x => ∀ (f : G → P) (g : G), t x f g = t x 1 g * f (g * x))
      ?_ ?_ ?_ x
    · intro v f g
      rw [hl]
      simp [L, twistedTranslation]
    · intro v f g
      rw [hr]
      simp [R, twistedTranslation]
    · intro y z hy hz f g
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy, hy (t z 1), hz f,
        mul_assoc, mul_assoc]
  refine ⟨fun g => t g 1 1, by simp, fun g x => ?_, fun g y => ?_⟩
  all_goals dsimp only
  · rw [map_mul, Equiv.Perm.mul_apply, ht, hl]
    simp [L, twistedTranslation]
  · rw [map_mul, Equiv.Perm.mul_apply, ht, hr]
    simp [R, twistedTranslation, mul_assoc]

theorem IsAmalgam.induction_right (h : IsAmalgam l r a b) (p : G → Prop) (h1 : p 1)
    (hl : ∀ g x, p g → p (g * l x)) (hr : ∀ g y, p g → p (g * r y)) (g : G) : p g := by
  have hh := h.induction (fun y => ∀ g, p g → p (g * y)) (fun x g => hl g x)
    (fun y g => hr g y) (fun x y hx hy g h => by rw [← mul_assoc]; exact hy _ (hx _ h)) g
  simpa only [one_mul] using hh 1 h1

end B0192
