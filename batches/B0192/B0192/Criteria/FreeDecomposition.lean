module

public import B0192.Descent.FreeProduct
public import B0192.Descent.FreeProductRank

public section

namespace B0192

open Module Monoid.Coprod

universe u

variable {G H A B D K : Type u} [Group G] [Group H] [Group A] [Group B]
  [DivisionRing D] [DivisionRing K]

namespace crossedHomomorphisms

theorem finrank_comp_equiv_le [IsMulFG H] [IsMulFG G] (ρ : H →* D) (e : G ≃* H) :
    finrank D (crossedHomomorphisms (ρ.comp e.toMonoidHom)) ≤
      finrank D (crossedHomomorphisms ρ) := by
  let f := restriction (ρ.comp e.toMonoidHom) e.symm.toMonoidHom
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext x
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    exact congrFun (congrArg Subtype.val hab) y
  have he : (ρ.comp e.toMonoidHom).comp e.symm.toMonoidHom = ρ := by
    ext x
    exact congrArg ρ (e.apply_symm_apply x)
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [he] at h
  exact h

theorem finrank_factors_lt [Nontrivial A] [Nontrivial B] [IsMulFG A] [IsMulFG B]
    [IsMulFG (Monoid.Coprod A B)] (ρ : Monoid.Coprod A B →* D) (hi : Function.Injective ρ) :
    finrank D (crossedHomomorphisms (ρ.comp inl)) < finrank D (crossedHomomorphisms ρ) ∧
    finrank D (crossedHomomorphisms (ρ.comp inr)) < finrank D (crossedHomomorphisms ρ) := by
  refine ⟨?_, finrank_lt ρ hi⟩
  have hp := positive (ρ.comp (inr : B →* Monoid.Coprod A B)) (hi.comp inr_injective)
  have hs := LinearMap.finrank_le_finrank_of_surjective (restriction_surjective ρ)
  rw [finrank_prod] at hs
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hp) hs

end crossedHomomorphisms

theorem virtualIndicability_and_linnell_of_indecomposable (ht : IsTorsionFreeGroup G)
    (ρ : G →* D) (hr : Function.Injective ρ)
    (h : ∀ (J : Type u) [Group J] [IsMulFG J] [Nontrivial J] (i : J →* G),
      Function.Injective i → IsFreelyIndecomposable J →
        IsVirtuallyLocallyIndicable J ∧ HasLinnellDivisionRings K J)
    (n : ℕ) (H : Type u) [Group H] [IsMulFG H] (i : H →* G) (hi : Function.Injective i)
    (hn : finrank D (crossedHomomorphisms (ρ.comp i)) ≤ n) :
    IsVirtuallyLocallyIndicable H ∧ HasLinnellDivisionRings K H := by
  induction n using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    cases subsingleton_or_nontrivial H with
    | inl hH =>
      exact virtualIndicability_and_linnell_of_hughesFree K
        (isLewin_of_subsingleton H).isHughesFreeEmbeddable
    | inr hH =>
      by_cases hs : IsFreelyIndecomposable H
      · exact h H i hi hs
      by_contra hbad
      apply hs
      intro A B _ _ _ _ hd
      obtain ⟨e⟩ := hd
      have hf : IsMulFG (Monoid.Coprod A B) :=
        IsMulFG.of_surjective e.symm.toMonoidHom e.symm.surjective
      have hfa : IsMulFG A := IsMulFG.of_surjective
        (lift (MonoidHom.id A) (1 : B →* A)) (fun a => ⟨inl a, rfl⟩)
      have hfb : IsMulFG B := IsMulFG.of_surjective
        (lift (1 : A →* B) (MonoidHom.id B)) (fun b => ⟨inr b, rfl⟩)
      let j := i.comp e.toMonoidHom
      have hj : Function.Injective j := hi.comp e.injective
      have hle := (crossedHomomorphisms.finrank_comp_equiv_le (ρ.comp i) e).trans hn
      obtain ⟨ha, hb⟩ := crossedHomomorphisms.finrank_factors_lt (ρ.comp j) (hr.comp hj)
      have hx := ih _ (ha.trans_le hle) A (j.comp inl) (hj.comp inl_injective) le_rfl
      have hy := ih _ (hb.trans_le hle) B (j.comp inr) (hj.comp inr_injective) le_rfl
      exact hbad (virtualIndicability_and_linnell_of_equiv e
        (virtualIndicability_and_linnell_coprod (isTorsionFreeGroup_of_injective j hj ht) hx hy))

end B0192
