module

public import B0192.Tree.GroupPushout

@[expose] public section

namespace B0192

universe u

local infixr:65 " ⊻ᵦ " => xor

variable {A B P G : Type u} [Group A] [Group B] [Group P] [Group G]

def signedTranslation (c : G → Bool) : G →* Equiv.Perm (G → Bool) where
  toFun x :=
    { toFun := fun f g => c g ⊻ᵦ (c (g * x) ⊻ᵦ f (g * x))
      invFun := fun f g => c g ⊻ᵦ (c (g * x⁻¹) ⊻ᵦ f (g * x⁻¹))
      left_inv := fun f => funext fun g => by
        dsimp only
        rw [inv_mul_cancel_right]
        cases c g <;> cases c (g * x⁻¹) <;> cases f g <;> rfl
      right_inv := fun f => funext fun g => by
        dsimp only
        rw [mul_inv_cancel_right]
        cases c g <;> cases c (g * x) <;> cases f g <;> rfl }
  map_one' := by
    apply Equiv.ext
    intro f
    funext g
    change c g ⊻ᵦ (c (g * 1) ⊻ᵦ f (g * 1)) = f g
    rw [mul_one]
    cases c g <;> cases f g <;> rfl
  map_mul' := by
    intro x y
    apply Equiv.ext
    intro f
    funext g
    change c g ⊻ᵦ (c (g * (x * y)) ⊻ᵦ f (g * (x * y))) =
      c g ⊻ᵦ (c (g * x) ⊻ᵦ (c (g * x) ⊻ᵦ (c (g * x * y) ⊻ᵦ f (g * x * y))))
    rw [← mul_assoc]
    cases c (g * x) <;> cases c (g * x * y) <;> cases f (g * x * y) <;> rfl

theorem signedTranslation_pair (c : G → Bool) (x y : G) (he : x * y = 1)
    (f : G → Bool) (g : G) :
    (signedTranslation c x * signedTranslation (fun _ => false) y) f g =
      (c g ⊻ᵦ (c (g * x) ⊻ᵦ f g)) := by
  change c g ⊻ᵦ (c (g * x) ⊻ᵦ (false ⊻ᵦ (false ⊻ᵦ f (g * x * y)))) = _
  rw [mul_assoc, he, mul_one]
  cases f g <;> rfl

theorem IsAmalgam.mem_zpowers_of_two_pairs {l : A →* P} {r : B →* P}
    (h : IsAmalgam l r 1 1) (q : P →* G) (a c : A) (b d : B)
    (hq : q.ker = Subgroup.normalClosure {l a * r b * (l c * r d)})
    (hab : q (l a) * q (r b) = 1) (hcd : q (l c) * q (r d) = 1) :
    q (l a) ∈ Subgroup.zpowers ((q (l a))⁻¹ * q (l c)) := by
  classical
  let N := Subgroup.zpowers ((q (l a))⁻¹ * q (l c))
  let v (g : G) := decide (g ∈ N)
  have hv (g) : v (g * q (l a)) = v (g * q (l c)) := by
    have hh : (g * q (l a))⁻¹ * (g * q (l c)) ∈ N := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact Subgroup.mem_zpowers _
    have hi : g * q (l a) ∈ N ↔ g * q (l c) ∈ N :=
      ⟨fun h => by simpa using N.mul_mem h hh,
        fun h => by simpa using N.mul_mem h (N.inv_mem hh)⟩
    simp [v, hi]
  let L := (signedTranslation v).comp (q.comp l)
  let R := (signedTranslation (fun _ => false)).comp (q.comp r)
  obtain ⟨t, hl, hr⟩ := h.lift _ L R (by rw [map_one, map_one])
  have ht : q.ker ≤ t.ker := by
    rw [hq]
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_mul,
      map_mul, hl, hr, hl, hr]
    apply Equiv.ext
    intro f
    funext g
    rw [Equiv.Perm.mul_apply, show (1 : Equiv.Perm (G → Bool)) f = f from rfl]
    rw [show (L a * R b) ((L c * R d) f) g = _ from
      signedTranslation_pair v _ _ hab ((L c * R d) f) g,
      show (L c * R d) f g = _ from signedTranslation_pair v _ _ hcd f g, hv]
    cases v g <;> cases v (g * q (l c)) <;> cases f g <;> rfl
  have he : t (l a * r b) = 1 := ht (MonoidHom.mem_ker.mpr ((map_mul q _ _).trans hab))
  rw [map_mul, hl, hr] at he
  have hh : (L a * R b) (fun _ => false) 1 = false := by rw [he]; rfl
  have hk := signedTranslation_pair v _ _ hab (fun _ => false) 1
  change (L a * R b) (fun _ => false) 1 = _ at hk
  rw [hh, one_mul] at hk
  by_contra hn
  change q (l a) ∉ N at hn
  simp [v, hn] at hk

end B0192
