module

public import B0192.CrossedProduct.VirtualFreeness
public import B0192.Tree.GeneratorPower

public section

namespace B0192

universe u

variable {ι : Type u} {G : Type u} [Group G]

theorem exists_free_subgroup_of_generator_power (a : ι) (n : ℕ)
    (p : FreeGroup ι →* G) (hp : Function.Surjective p)
    (hk : p.ker = Subgroup.normalClosure {FreeGroup.of a ^ n}) :
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ IsFreeGroup H := by
  classical
  by_cases hn : n = 0
  · have hi : Function.Injective p := by
      rw [← MonoidHom.ker_eq_bot_iff, hk, hn, pow_zero, Subgroup.normalClosure_eq_bot_iff]
    have : IsFreeGroup G := IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective p ⟨hi, hp⟩)
    exact ⟨⊤, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨F, fG, fF, r, hr⟩ := exists_finite_order_image (FreeGroup.of_ne_one a)
    (Nat.pos_of_ne_zero hn)
  have he : p.ker ≤ r.ker := by
    rw [hk]
    apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change r (FreeGroup.of a ^ n) = 1
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, hr]
  let q := p.liftOfSurjective hp ⟨r, he⟩
  have hq : q (p (FreeGroup.of a)) = r (FreeGroup.of a) :=
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) ⟨r, he⟩ _
  obtain ⟨j, hj⟩ := exists_free_embedding_of_generator_power a n p hp hk q
    (by rw [hq, hr])
  exact ⟨q.ker, inferInstance, inferInstance,
    IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hj).symm⟩

theorem oneRelatorCoherence_of_primitive_power (k : Type*) [Field k]
    (a : ι) (n : ℕ) (e : FreeGroup ι ≃* FreeGroup ι) (r : FreeGroup ι)
    (hr : Subgroup.normalClosure {r} = Subgroup.normalClosure {e (FreeGroup.of a) ^ n}) :
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {r})) := by
  let p := (QuotientGroup.mk' (Subgroup.normalClosure {r})).comp e.toMonoidHom
  have hp : Function.Surjective p := QuotientGroup.mk_surjective.comp e.surjective
  have hk : p.ker = Subgroup.normalClosure {FreeGroup.of a ^ n} := by
    have hm : (Subgroup.normalClosure {FreeGroup.of a ^ n}).map e.toMonoidHom =
        Subgroup.normalClosure {r} := by
      rw [Subgroup.map_normalClosure _ _ e.surjective, Set.image_singleton, map_pow, hr]
      rfl
    unfold p
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', ← hm,
      Subgroup.comap_map_eq_self_of_injective e.injective]
  obtain ⟨H, _, hi, hf⟩ := exists_free_subgroup_of_generator_power a n p hp hk
  exact isCoherent_groupAlgebra_of_free_subgroup k H

theorem oneRelatorCoherence_of_one (ι : Type u) (k : Type*) [Field k] :
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {1})) := by
  let p := QuotientGroup.mk' (Subgroup.normalClosure {(1 : FreeGroup ι)})
  have hi : Function.Injective p := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', Subgroup.normalClosure_eq_bot_iff]
  have : IsFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {1}) :=
    IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective p ⟨hi, QuotientGroup.mk_surjective⟩)
  exact isCoherent_groupAlgebra_of_free _

end B0192
