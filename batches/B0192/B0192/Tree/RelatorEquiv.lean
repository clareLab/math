module

public import B0192.GraphRing.RelatorBasis

public section

namespace B0192

universe u

open Monoid.Coprod

variable {A B P G : Type u} [Group A] [Group B] [Group P] [Group G]

theorem IsAmalgam.exists_coprod_equiv {i : A →* P} {j : B →* P} (h : IsAmalgam i j 1 1) :
    ∃ e : Monoid.Coprod A B ≃* P, (∀ a, e (inl a) = i a) ∧ (∀ b, e (inr b) = j b) ∧
      ∀ L, e (coprodWord L) = alternatingProduct i j L := by
  let f := Monoid.Coprod.lift i j
  obtain ⟨g, hg, hk⟩ := h.lift (Monoid.Coprod A B) inl inr (by simp)
  have he : g.comp f = MonoidHom.id _ :=
    Monoid.Coprod.hom_ext (MonoidHom.ext hg) (MonoidHom.ext hk)
  have ht (x : P) : f (g x) = x := by
    refine h.induction (fun y => f (g y) = y) ?_ ?_ ?_ x
    · intro a
      rw [hg]
      rfl
    · intro b
      rw [hk]
      rfl
    intro x y hx hy
    rw [map_mul, map_mul, hx, hy]
  let e : Monoid.Coprod A B ≃* P :=
    { f with invFun := g
             left_inv := fun x => DFunLike.congr_fun he x
             right_inv := ht }
  refine ⟨e, fun _ => rfl, fun _ => rfl, fun L => ?_⟩
  unfold coprodWord
  induction L with
  | nil => exact map_one _
  | cons x L ih =>
    rw [alternatingProduct_cons, alternatingProduct_cons, map_mul, map_mul, ih]
    rfl

theorem exists_equiv_relator (e : P ≃* G) (w : P) :
    let M := Subgroup.normalClosure {w}
    let N := Subgroup.normalClosure {e w}
    ∃ (d : (P ⧸ M) ≃* (G ⧸ N)) (t : M ≃* N),
      (∀ x, d (QuotientGroup.mk' M x) = QuotientGroup.mk' N (e x)) ∧
      ∀ x : M, (t x).val = e x.val := by
  intro M N
  have he : M.map e.toMonoidHom = N := by
    unfold M N
    rw [Subgroup.map_normalClosure _ _ e.surjective, Set.image_singleton]
    rfl
  have ht (L : Subgroup G) (hl : M.map e.toMonoidHom = L) :
      ∃ t : M ≃* L, ∀ x : M, (t x).val = e x.val := by
    subst L
    exact ⟨M.equivMapOfInjective e.toMonoidHom e.injective, fun _ => rfl⟩
  obtain ⟨t, hh⟩ := ht N he
  exact ⟨QuotientGroup.congr M N e he, t, fun _ => rfl, hh⟩

theorem HasCohenLyndonBasis.map_equiv {w : P} (h : HasCohenLyndonBasis w)
    (e : P ≃* G) : HasCohenLyndonBasis (e w) := by
  obtain ⟨d, t, hd, ht⟩ := exists_equiv_relator e w
  obtain ⟨s, b, hs, hb⟩ := h
  refine ⟨fun g => e (s (d.symm g)), (FreeGroup.freeGroupCongr d.symm.toEquiv).trans
    (b.trans t), fun g => ?_, fun g => ?_⟩
  · rw [← hd, hs, d.apply_symm_apply]
  change (t (b (FreeGroup.map d.symm (FreeGroup.of g)))).val = _
  rw [FreeGroup.map.of, ht, hb, map_mul, map_mul, map_inv]

end B0192
