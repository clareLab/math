module

public import B0192.Tree.CyclicFactors
public import B0192.Tree.RootOrder

public section

namespace B0192

universe u

open FreeGroup (of)

variable {ι : Type u} {G : Type u} [Group G] {Q : Type} [Group Q]

theorem exists_free_embedding_of_generator_power (a : ι) (n : ℕ)
    (p : FreeGroup ι →* G) (hp : Function.Surjective p)
    (hk : p.ker = Subgroup.normalClosure {of a ^ n})
    (q : G →* Q) (hq : orderOf (q (p (of a))) = n) :
    ∃ j : q.ker →* FreeGroup (ι × Q), Function.Injective j := by
  classical
  have ho : orderOf (p (of a)) = n := by
    refine Nat.dvd_antisymm ?_ (hq ▸ orderOf_map_dvd q (p (of a)))
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← MonoidHom.mem_ker, hk]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  obtain ⟨b, hb⟩ := exists_equivariant_zpowers q (p (of a)) (hq.trans ho.symm)
  let B := FreeGroup (ι × Q)
  let e : B →* G := FreeGroup.lift fun j =>
    b j.2 * p (of j.1) * (b (j.2 * q (p (of j.1))))⁻¹
  let c (i : ι) (x : Q) : B := if i = a then 1 else of (i, x)
  have hc (i : ι) (x : Q) : e (c i x) = b x * p (of i) * (b (x * q (p (of i))))⁻¹ := by
    by_cases h : i = a
    · subst i
      rw [hb, mul_inv_cancel]
      simp [c]
    · unfold c
      rw [ite_eq_right h]
      exact FreeGroup.lift_apply_of
  let v (i : ι) : Equiv.Perm (Q → B) :=
    { toFun := fun f x => c i x * f (x * q (p (of i)))
      invFun := fun f x =>
        (c i (x * (q (p (of i)))⁻¹))⁻¹ * f (x * (q (p (of i)))⁻¹)
      left_inv := fun f => funext fun x => by simp
      right_inv := fun f => funext fun x => by simp }
  let t := FreeGroup.lift v
  have hv : v a = conjugateTranslation (1 : Q → B) (q (p (of a))) := by
    apply Equiv.ext
    intro f
    funext x
    simp [v, c, conjugateTranslation]
  have ht : p.ker ≤ t.ker := by
    rw [hk]
    apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change t (of a ^ n) = 1
    rw [map_pow, show t (of a) = v a from FreeGroup.lift_apply_of, hv,
      ← map_pow, ← hq, pow_orderOf_eq_one, map_one]
  let r := p.liftOfSurjective hp ⟨t, ht⟩
  have hr (w : FreeGroup ι) : r (p w) = t w :=
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) ⟨t, ht⟩ _
  have he (w : FreeGroup ι) (x : Q) (f : Q → B) :
      t w f x = t w 1 x * f (x * q (p w)) ∧
        e (t w 1 x) = b x * p w * (b (x * q (p w)))⁻¹ := by
    induction w generalizing x f with
    | one => simp
    | of i =>
      rw [show t (of i) = v i from FreeGroup.lift_apply_of]
      simp [v, hc]
    | inv_of i _ =>
      rw [map_inv t, map_inv p, map_inv q,
        show t (of i) = v i from FreeGroup.lift_apply_of]
      change _ ∧ e ((c i (x * (q (p (of i)))⁻¹))⁻¹ * (1 : B)) = _
      constructor
      · let y := x * (q (p (of i)))⁻¹
        change (c i y)⁻¹ * f y = ((c i y)⁻¹ * 1) * f y
        rw [mul_one]
      · rw [mul_one, map_inv, hc, inv_mul_cancel_right, mul_inv_rev, inv_inv,
          mul_inv_rev, mul_assoc]
    | mul z w hz hw =>
      rw [map_mul t, map_mul p, map_mul q, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        (hz _ _).1, (hz _ (t w 1)).1, (hw _ f).1]
      constructor
      · rw [mul_assoc, mul_assoc]
      · rw [map_mul e, (hz _ 1).2, (hw _ 1).2]
        simp [mul_assoc]
  have hh (g : q.ker) (f : Q → B) :
      r g.val f 1 = r g.val 1 1 * f 1 ∧ e (r g.val 1 1) = b 1 * g.val * (b 1)⁻¹ := by
    obtain ⟨w, hw⟩ := hp g.val
    have hg : q (p w) = 1 := (congrArg q hw).trans (MonoidHom.mem_ker.mp g.2)
    rw [← hw, hr]
    simpa only [hg, one_mul] using he w 1 f
  let j : q.ker →* B :=
    { toFun := fun g => r g.val 1 1
      map_one' := by simp
      map_mul' := fun g h => by
        rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, (hh _ _).1] }
  refine ⟨j, fun x y h => Subtype.ext ?_⟩
  apply (MulAut.conj (b 1)).injective
  exact (hh x 1).2.symm.trans ((congrArg e h).trans (hh y 1).2)

end B0192
