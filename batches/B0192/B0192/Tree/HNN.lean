module

public import B0192.Tree.CosetGraph

@[expose] public section

namespace B0192

universe u

variable {A G P : Type u} [Group A] [Group G] [Group P]

structure IsHNN (l : A →* G) (t : G) (R : A → A → Prop) : Prop where
  eq : ∀ a b, R a b → l a * t = t * l b
  induction : ∀ (S : G → Prop) (_h1 : S 1) (_hl : ∀ g x, S g → S (g * l x))
    (_ht : ∀ g, S g → S (g * t)) (_hi : ∀ g, S g → S (g * t⁻¹)) (g : G), S g
  lift : ∀ (H : Type u) [Group H] (i : A →* H) (s : H),
    (∀ a b, R a b → i a * s = s * i b) →
      ∃ f : G →* H, (∀ a, f (l a) = i a) ∧ f t = s

namespace IsHNN

variable {l : A →* G} {t : G} {R : A → A → Prop} (h : IsHNN l t R)

def translation (t : G) (d : G → P) : Equiv.Perm (G → P) where
  toFun f x := d x * f (x * t)
  invFun f x := (d (x * t⁻¹))⁻¹ * f (x * t⁻¹)
  left_inv f := funext fun x => by simp
  right_inv f := funext fun x => by simp

def constantTranslation (l : A →* G) (i : A →* P) : A →* Equiv.Perm (G → P) where
  toFun a := translation (l a) (fun _ => i a)
  map_one' := by
    apply Equiv.ext
    intro f
    funext g
    simp [translation]
  map_mul' := by
    intro x y
    apply Equiv.ext
    intro f
    funext g
    simp [translation, mul_assoc]

include h

theorem exists_section (i : A →* P) (d : G → P)
    (hd : ∀ g a b, R a b → i a * d (g * l a) = d g * i b) :
    ∃ s : G → P, s 1 = 1 ∧ (∀ g x, s (g * l x) = s g * i x) ∧
      ∀ g, s (g * t) = s g * d g := by
  let L := constantTranslation l i
  let T := translation t d
  have he (a b) (hab : R a b) : L a * T = T * L b := by
    apply Equiv.ext
    intro f
    funext g
    change i a * (d (g * l a) * f (g * l a * t)) = d g * (i b * f (g * t * l b))
    rw [← mul_assoc, hd g a b hab, mul_assoc g, h.eq a b hab, mul_assoc, mul_assoc g]
  obtain ⟨p, hp, ht⟩ := h.lift _ L T he
  have hmul (x : G) (f : G → P) (g : G) : p x f g = p x 1 g * f (g * x) := by
    revert f g
    induction x using h.induction with
    | _h1 => simp
    | _hl x a ih =>
      intro f g
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hp, ih, ih (L a 1)]
      simp [L, constantTranslation, translation, mul_assoc]
    | _ht x ih =>
      intro f g
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht, ih, ih (T 1)]
      simp [T, translation, mul_assoc]
    | _hi x ih =>
      intro f g
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht, ih, ih (T⁻¹ 1)]
      change _ * ((d _)⁻¹ * f _) = _ * ((d _)⁻¹ * 1) * _
      simp only [mul_one, mul_assoc]
  refine ⟨fun g => p g 1 1, by simp, fun g x => ?_, fun g => ?_⟩
  all_goals dsimp only
  · rw [map_mul, Equiv.Perm.mul_apply, hmul, hp]
    simp [L, constantTranslation, translation]
  rw [map_mul, Equiv.Perm.mul_apply, hmul, ht]
  simp [T, translation]

end IsHNN

end B0192
