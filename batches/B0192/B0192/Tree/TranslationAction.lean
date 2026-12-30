module

public import B0192.Tree.EdgeLabels

@[expose] public section

namespace B0192

open FreeGroup (mk mk_eq_inv_of mk_eq_of)

universe u

variable {A B P G H : Type u} [Group A] [Group B] [Group P] [Group G] [Group H]

def translationAction (c : G → H) : G →* Equiv.Perm (G → H) where
  toFun a :=
    { toFun := fun f g => c g * (c (g * a))⁻¹ * f (g * a)
      invFun := fun f g => c g * (c (g * a⁻¹))⁻¹ * f (g * a⁻¹)
      left_inv := fun f => funext fun g => by simp [mul_assoc]
      right_inv := fun f => funext fun g => by simp [mul_assoc] }
  map_one' := by
    apply Equiv.ext
    intro f
    funext g
    change c g * (c (g * 1))⁻¹ * f (g * 1) = f g
    simp
  map_mul' := by
    intro a b
    apply Equiv.ext
    intro f
    funext g
    change c g * (c (g * (a * b)))⁻¹ * f (g * (a * b)) =
      c g * (c (g * a))⁻¹ * (c (g * a) * (c (g * a * b))⁻¹ * f (g * a * b))
    simp [mul_assoc]

variable {l : A →* P} {r : B →* P} (p : P →* G) (q : FreeGroup G →* H)

theorem exists_edge_labels (h : IsAmalgam l r 1 1) (hs : Function.Surjective p)
    (L : List (A × B)) (hk : p.ker = Subgroup.normalClosure {alternatingProduct l r L})
    (hq : ∀ g, q (mk (alternatingEdges (p.comp l) (p.comp r) g L)) = 1) :
    ∃ f : G → H, f 1 = 1 ∧ (∀ g a, f (g * p (l a)) = f g) ∧
      ∀ g b, f (g * p (r b)) = f g * q (FreeGroup.of g) * (q (FreeGroup.of (g * p (r b))))⁻¹ := by
  let c (g : G) := q (FreeGroup.of g)
  let i := (translationAction (fun _ : G => (1 : H))).comp (p.comp l)
  let j := (translationAction c).comp (p.comp r)
  obtain ⟨t, hl, hr⟩ := h.lift _ i j (by rw [map_one, map_one])
  have hi (a : A) (f : G → H) (g : G) : t (l a) f g = f (g * p (l a)) := by
    rw [hl]
    simp [i, translationAction]
  have hj (b : B) (f : G → H) (g : G) :
      t (r b) f g = c g * (c (g * p (r b)))⁻¹ * f (g * p (r b)) := by rw [hr]; rfl
  have hw (M : List (A × B)) (f : G → H) (g : G) :
      t (alternatingProduct l r M) f g =
        q (mk (alternatingEdges (p.comp l) (p.comp r) g M)) *
          f (g * p (alternatingProduct l r M)) := by
    induction M generalizing g with
    | nil =>
      rw [alternatingProduct_nil, map_one, map_one, mul_one, alternatingEdges,
        show mk ([] : List (G × Bool)) = 1 from rfl, map_one, one_mul]
      rfl
    | cons x M ih =>
      have he (a b : G) (V : List (G × Bool)) :
          q (mk ((a, true) :: (b, false) :: V)) = c a * (c b)⁻¹ * q (mk V) := by
        rw [show mk ((a, true) :: (b, false) :: V) = mk [(a, true)] *
          (mk [(b, false)] * mk V) from rfl, mk_eq_of, mk_eq_inv_of, map_mul, map_mul,
          map_inv, ← mul_assoc]
      rw [alternatingProduct_cons, map_mul, map_mul, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hi, hj, ih, alternatingEdges, he]
      simp only [MonoidHom.comp_apply, map_mul, mul_assoc]
  have ht : p.ker ≤ t.ker := by
    rw [hk]
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker]
    have hz : p (alternatingProduct l r L) = 1 := by
      rw [← MonoidHom.mem_ker, hk]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    apply Equiv.ext
    intro f
    funext g
    rw [hw, hq, hz, mul_one, one_mul]
    rfl
  let u := p.liftOfSurjective hs ⟨t, ht⟩
  have hu (x : P) : u (p x) = t x :=
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) ⟨t, ht⟩ x
  have hc (x : P) : ∀ (f : G → H) (g : G), t x f g = t x 1 g * f (g * p x) := by
    refine h.induction (fun x => ∀ (f : G → H) (g : G), t x f g = t x 1 g * f (g * p x))
      ?_ ?_ ?_ x
    · intro a f g
      simp only [hi, Pi.one_apply, one_mul]
    · intro b f g
      simp only [hj, Pi.one_apply, mul_one]
    intro x y hx hy f g
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx (t y f), hx (t y 1),
      hy f, map_mul]
    simp only [mul_assoc]
  refine ⟨fun g => u g 1 1, by simp, ?_, ?_⟩
  · intro g a
    obtain ⟨x, rfl⟩ := hs g
    simp only [map_mul, Equiv.Perm.mul_apply, hu, hc x (t (l a) 1), hi, Pi.one_apply, mul_one]
  intro g b
  obtain ⟨x, rfl⟩ := hs g
  simp only [map_mul, Equiv.Perm.mul_apply, hu, hc x (t (r b) 1), hj, Pi.one_apply,
    mul_one, one_mul, c, mul_assoc]

end B0192
