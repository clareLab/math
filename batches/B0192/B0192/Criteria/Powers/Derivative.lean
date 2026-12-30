module

public import B0192.Criteria.RelativeDerivative

public section

namespace B0192

open MonoidAlgebra Monoid.Coprod

universe u

variable {A B G Q k : Type u} [Group A] [Group B] [Group G] [Group Q] [Field k]

theorem exists_coprod_derivative (k : Type u) [Field k] (p : Monoid.Coprod A B →* G) :
    ∃ d : Monoid.Coprod A B → MonoidAlgebra k G,
      (∀ a b, d (a * b) = d a + of k G (p a) * d b) ∧ (∀ a, d (inl a) = 0) ∧
        ∀ b, d (inr b) = 1 - of k G (p (inr b)) := by
  let m := (of k G).comp p
  let f (g : Monoid.Coprod A B) : Equiv.Perm (MonoidAlgebra k G) :=
    { toFun := fun x => m g * x
      invFun := fun x => m g⁻¹ * x
      left_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] }
  let i : A →* Equiv.Perm (MonoidAlgebra k G) :=
    MonoidHom.mk' (fun a => f (inl a)) (by
      intro a b
      apply Equiv.ext
      intro x
      change m (inl (a * b)) * x = m (inl a) * (m (inl b) * x)
      rw [map_mul, map_mul, mul_assoc])
  let t : Equiv.Perm (MonoidAlgebra k G) := Equiv.addLeft 1
  let j : B →* Equiv.Perm (MonoidAlgebra k G) :=
    MonoidHom.mk' (fun b => t * f (inr b) * t⁻¹) (by
      intro a b
      have hh : f (inr (a * b)) = f (inr a) * f (inr b) := by
        apply Equiv.ext
        intro x
        change m (inr (a * b)) * x = m (inr a) * (m (inr b) * x)
        rw [map_mul, map_mul, mul_assoc]
      rw [hh]
      simp only [mul_assoc, inv_mul_cancel_left])
  let ρ := Monoid.Coprod.lift i j
  have hr (b : B) (x) : ρ (inr b) x = 1 - m (inr b) + m (inr b) * x := by
    change 1 + m (inr b) * (-1 + x) = _
    rw [mul_add, mul_neg, mul_one]
    abel
  have ha (a : Monoid.Coprod A B) : ∀ x, ρ a x = ρ a 0 + m a * x := by
    induction a using Monoid.Coprod.induction_on with
    | inl a =>
      intro x
      change m (inl a) * x = m (inl a) * 0 + m (inl a) * x
      rw [mul_zero, zero_add]
    | inr b => intro x; rw [hr, hr b 0, mul_zero, add_zero]
    | mul a b ha hb =>
      intro x
      rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, ha (ρ b 0), hb x,
        mul_add, add_assoc, map_mul, mul_assoc]
  refine ⟨fun g => ρ g 0, fun a b => ?_, fun a => mul_zero (m (inl a)), fun b => ?_⟩
  · dsimp only
    rw [map_mul, Equiv.Perm.mul_apply]
    exact ha a (ρ b 0)
  dsimp only
  rw [hr, mul_zero, add_zero]
  rfl

theorem map_syllablePrefixes (l : A →* G) (r : B →* G) (π : G →* Q) (g : G)
    (L : List (A × B)) : (syllablePrefixes l r g L).map π =
      syllablePrefixes (π.comp l) (π.comp r) (π g) L := by
  induction L generalizing g with
  | nil => rfl
  | cons a L ih => simp only [syllablePrefixes, List.map_cons, ih, map_mul, MonoidHom.comp_apply]

theorem exists_derivative_of_prefixes (k : Type u) [Field k] (p : Monoid.Coprod A B →* G)
    (π : G →* Q) (L : List (A × B)) (hn : 0 < L.length)
    (hp : (syllablePrefixes ((π.comp p).comp inl) ((π.comp p).comp inr) 1 L).Nodup) :
    ∃ d : Monoid.Coprod A B → MonoidAlgebra k G,
      (∀ a b, d (a * b) = d a + of k G (p a) * d b) ∧
      d (coprodWord L) ≠ 0 ∧ Set.InjOn π ↑(d (coprodWord L)).coeff.support := by
  obtain ⟨d, hd, hl, hr⟩ := exists_coprod_derivative k p
  let T := syllablePrefixes (p.comp inl) (p.comp inr) 1 L
  have ht : (T.map π).Nodup := by
    unfold T
    rw [map_syllablePrefixes, map_one]
    exact hp
  refine ⟨d, hd, derivative_ne_zero_of_nodup hd hl hr L hn (ht.of_map _), ?_⟩
  have hm (x : G) (hx : x ∈ (d (coprodWord L)).coeff.support) : x ∈ T := by
    by_contra he
    have hz := derivative_coeff_of_notMem hd hl hr L 1 x he
    rw [map_one, one_mul] at hz
    exact Finsupp.mem_support_iff.mp hx hz
  exact fun x hx y hy he => List.inj_on_of_nodup_map ht (hm x hx) (hm y hy) he

end B0192
