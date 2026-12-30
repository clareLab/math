module

public import B0192.Tree.GroupPushout

@[expose] public section

namespace B0192

universe u

variable {A B C P G D : Type u} [Group A] [Group B] [Group C] [Group P] [Group G] [Group D]

def cocycleTranslation (t : A →* G) (d : G → A → D)
    (hd : ∀ g a b, d g (a * b) = d g a * d (g * t a) b) :
    A →* Equiv.Perm (G → D) := by
  have he (g) : d g 1 = 1 := by
    have hh := hd g 1 1
    rw [map_one, mul_one, mul_one] at hh
    exact mul_left_cancel (show d g 1 * d g 1 = d g 1 * 1 by rw [← hh, mul_one])
  exact
    { toFun := fun a =>
        { toFun := fun f g => d g a * f (g * t a)
          invFun := fun f g => d g a⁻¹ * f (g * t a⁻¹)
          left_inv := fun f => funext fun g => by
            dsimp only
            rw [← mul_assoc, ← hd, inv_mul_cancel, he, map_inv, inv_mul_cancel_right, one_mul]
          right_inv := fun f => funext fun g => by
            dsimp only
            rw [← mul_assoc, ← hd, mul_inv_cancel, he, map_inv, mul_inv_cancel_right, one_mul] }
      map_one' := by
        apply Equiv.ext
        intro f
        funext g
        simp [he]
      map_mul' := by
        intro a b
        apply Equiv.ext
        intro f
        funext g
        simp [hd, mul_assoc] }

namespace IsGroupPushout

variable {i : C →* A} {j : C →* B} {l : A →* P} {r : B →* P}
  (h : IsGroupPushout i j l r)

include h

theorem induction_right (S : P → Prop) (h1 : S 1)
    (hl : ∀ x a, S x → S (x * l a)) (hr : ∀ x b, S x → S (x * r b)) (x : P) : S x := by
  have hh := h.induction (fun y => ∀ x, S x → S (x * y)) (fun a x => hl x a)
    (fun b x => hr x b) (fun x y hx hy g hg => by rw [← mul_assoc]; exact hy _ (hx _ hg)) x
  simpa only [one_mul] using hh 1 h1

theorem exists_cocycle (q : P →* G) (d : G → A → D) (e : G → B → D)
    (hd : ∀ g a b, d g (a * b) = d g a * d (g * q (l a)) b)
    (he : ∀ g a b, e g (a * b) = e g a * e (g * q (r a)) b)
    (hc : ∀ g c, d g (i c) = e g (j c)) :
    ∃ f : P → D, f 1 = 1 ∧ (∀ x a, f (x * l a) = f x * d (q x) a) ∧
      (∀ x b, f (x * r b) = f x * e (q x) b) ∧
      ∀ k ∈ q.ker, ∀ x, f (k * x) = f k * f x := by
  let L := cocycleTranslation (q.comp l) d hd
  let R := cocycleTranslation (q.comp r) e he
  have ht (c) : L (i c) = R (j c) := by
    apply Equiv.ext
    intro f
    funext g
    change d g (i c) * f (g * q (l (i c))) = e g (j c) * f (g * q (r (j c)))
    rw [hc, h.eq]
  obtain ⟨t, hl, hr⟩ := h.lift _ L R ht
  have hf (x : P) (v : G → D) (g : G) : t x v g = t x 1 g * v (g * q x) := by
    revert v g
    refine h.induction (fun x => ∀ v g, t x v g = t x 1 g * v (g * q x)) ?_ ?_ ?_ x
    · intro a v g
      rw [hl]
      simp [L, cocycleTranslation]
    · intro b v g
      rw [hr]
      simp [R, cocycleTranslation]
    intro x y hx hy v g
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, hx (t y 1),
      hy v, map_mul, mul_assoc, mul_assoc]
  refine ⟨fun x => t x 1 1, by simp, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro x a
    rw [map_mul, Equiv.Perm.mul_apply, hf, hl]
    simp [L, cocycleTranslation]
  · intro x b
    rw [map_mul, Equiv.Perm.mul_apply, hf, hr]
    simp [R, cocycleTranslation]
  intro k hk x
  rw [map_mul, Equiv.Perm.mul_apply, hf, MonoidHom.mem_ker.mp hk, one_mul]

end IsGroupPushout

end B0192
