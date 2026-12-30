module

public import B0192.Propositions

public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B I J U V G : Type u} [Group A] [Group B] [Group G]

theorem lift_of_relations {P : Type u} [Group P] {p : P →* A} {w : J → P}
    (hs : Function.Surjective p) (hp : p.ker = Subgroup.normalClosure (Set.range w))
    (f : P →* G) (hf : ∀ j, f (w j) = 1) :
    ∃ r : A →* G, ∀ x, r (p x) = f x := by
  have hh : p.ker ≤ f.ker := by
    rw [hp]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact hf j
  let d : {t : P →* G // p.ker ≤ t.ker} := ⟨f, hh⟩
  exact ⟨p.liftOfSurjective hs d, fun x => p.liftOfRightInverse_comp_apply _ _ d x⟩

theorem exists_free_product_presentation (p : FreeGroup I →* A) (q : FreeGroup U →* B)
    (w : J → FreeGroup I) (z : V → FreeGroup U) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (hw : p.ker = Subgroup.normalClosure (Set.range w))
    (hz : q.ker = Subgroup.normalClosure (Set.range z)) :
    ∃ (l : FreeGroup I →* FreeGroup (I ⊕ U)) (r : FreeGroup U →* FreeGroup (I ⊕ U))
      (s : FreeGroup (I ⊕ U) →* Monoid.Coprod A B),
      (∀ a, l (FreeGroup.of a) = FreeGroup.of (Sum.inl a)) ∧
      (∀ b, r (FreeGroup.of b) = FreeGroup.of (Sum.inr b)) ∧
      (∀ a, s (l a) = inl (p a)) ∧ (∀ b, s (r b) = inr (q b)) ∧
      Function.Surjective s ∧
      s.ker = Subgroup.normalClosure (Set.range (Sum.elim (l ∘ w) (r ∘ z))) := by
  let l : FreeGroup I →* FreeGroup (I ⊕ U) := FreeGroup.lift (FreeGroup.of ∘ Sum.inl)
  let r : FreeGroup U →* FreeGroup (I ⊕ U) := FreeGroup.lift (FreeGroup.of ∘ Sum.inr)
  let s : FreeGroup (I ⊕ U) →* Monoid.Coprod A B :=
    FreeGroup.lift (Sum.elim (inl ∘ p ∘ FreeGroup.of) (inr ∘ q ∘ FreeGroup.of))
  have hl (a) : l (FreeGroup.of a) = FreeGroup.of (Sum.inl a) := FreeGroup.lift_apply_of
  have hr (b) : r (FreeGroup.of b) = FreeGroup.of (Sum.inr b) := FreeGroup.lift_apply_of
  have hsl : s.comp l = inl.comp p := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, hl]
    exact FreeGroup.lift_apply_of
  have hsr : s.comp r = inr.comp q := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, hr]
    exact FreeGroup.lift_apply_of
  have ha (a) : s (l a) = inl (p a) := DFunLike.congr_fun hsl a
  have hb (b) : s (r b) = inr (q b) := DFunLike.congr_fun hsr b
  refine ⟨l, r, s, hl, hr, ha, hb, ?_, le_antisymm ?_ ?_⟩
  · intro x
    induction x using Monoid.Coprod.induction_on with
    | inl a =>
      obtain ⟨a, rfl⟩ := hp a
      exact ⟨_, ha a⟩
    | inr b =>
      obtain ⟨b, rfl⟩ := hq b
      exact ⟨_, hb b⟩
    | mul x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨_, map_mul s a b⟩
  · let N := Subgroup.normalClosure (Set.range (Sum.elim (l ∘ w) (r ∘ z)))
    let f := QuotientGroup.mk' N
    obtain ⟨i, hi⟩ := lift_of_relations hp hw (f.comp l) (fun j =>
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inl j, rfl⟩))
    obtain ⟨j, hj⟩ := lift_of_relations hq hz (f.comp r) (fun a =>
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨Sum.inr a, rfl⟩))
    let g := lift i j
    have hg : g.comp s = f := by
      apply FreeGroup.ext_hom
      rintro (a | b)
      · rw [← hl, MonoidHom.comp_apply, ha]
        exact hi _
      rw [← hr, MonoidHom.comp_apply, hb]
      exact hj _
    intro x hx
    apply (QuotientGroup.eq_one_iff _).mp
    change f x = 1
    rw [← hg, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨a | b, rfl⟩
  · have hh : w a ∈ p.ker := hw.symm ▸ Subgroup.subset_normalClosure (Set.mem_range_self a)
    change s (l (w a)) = 1
    rw [ha, MonoidHom.mem_ker.mp hh, map_one]
  have hh : z b ∈ q.ker := hz.symm ▸ Subgroup.subset_normalClosure (Set.mem_range_self b)
  change s (r (z b)) = 1
  rw [hb, MonoidHom.mem_ker.mp hh, map_one]

end B0192
