module

public import B0192.Tree.GroupPushout

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B C G : Type u} [Group A] [Group B] [Group C] [Group G]

theorem IsGroupPushout.quotient {i : C →* A} {j : C →* B} {l : A →* G} {r : B →* G}
    (h : IsGroupPushout i j l r) (w : A) :
    let p := QuotientGroup.mk' (Subgroup.normalClosure {w})
    let q := QuotientGroup.mk' (Subgroup.normalClosure {l w})
    ∃ f : (A ⧸ Subgroup.normalClosure {w}) →* (G ⧸ Subgroup.normalClosure {l w}),
      (∀ a, f (p a) = q (l a)) ∧ IsGroupPushout (p.comp i) j f (q.comp r) := by
  intro p q
  have hw : q (l w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hk : Subgroup.normalClosure {w} ≤ (q.comp l).ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hw)
  let f := QuotientGroup.lift _ (q.comp l) hk
  have hf (a) : f (p a) = q (l a) := rfl
  refine ⟨f, hf, fun c => congrArg q (h.eq c), ?_, ?_⟩
  · intro P hl hr hm y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    refine h.induction (fun x => P (q x)) (fun a => hl (p a)) hr ?_ x
    intro a b ha hb
    rw [map_mul]
    exact hm _ _ ha hb
  intro H _ s t he
  obtain ⟨u, hu, hv⟩ := h.lift H (s.comp p) t he
  have hp : p w = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hm : Subgroup.normalClosure {l w} ≤ u.ker := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, hu,
      MonoidHom.comp_apply, hp, map_one]
  refine ⟨QuotientGroup.lift _ u hm, ?_, hv⟩
  intro y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  exact hu a

def coprodMap (i : A →* B) (j : C →* G) :
    Monoid.Coprod A C →* Monoid.Coprod B G :=
  lift (inl.comp i) (inr.comp j)

theorem isGroupPushout_inl (i : C →* A) :
    IsGroupPushout (inl : C →* Monoid.Coprod C B) i
      (coprodMap i (MonoidHom.id B)) inl := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro P hl hr hm g
    exact Monoid.Coprod.induction_on g hr (fun b => hl (inr b)) hm
  intro H _ p q he
  refine ⟨lift q (p.comp inr), ?_, fun _ => rfl⟩
  intro x
  induction x using Monoid.Coprod.induction_on with
  | inl c => exact (he c).symm
  | inr b => rfl
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

theorem isGroupPushout_inr (j : C →* B) :
    IsGroupPushout (inr : C →* Monoid.Coprod A C) j
      (coprodMap (MonoidHom.id A) j) inr := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro P hl hr hm g
    exact Monoid.Coprod.induction_on g (fun a => hl (inl a)) hr hm
  intro H _ p q he
  refine ⟨lift (p.comp inl) q, ?_, fun _ => rfl⟩
  intro x
  induction x using Monoid.Coprod.induction_on with
  | inl a => rfl
  | inr c => exact (he c).symm
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

theorem coprodMap_eq {D : Type u} [Group D] (i : A →* B) (j : C →* D)
    (w : Monoid.Coprod A C) :
    coprodMap (MonoidHom.id B) j (coprodMap i (MonoidHom.id C) w) = coprodMap i j w := by
  induction w using Monoid.Coprod.induction_on with
  | inl a => rfl
  | inr c => rfl
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

end B0192
