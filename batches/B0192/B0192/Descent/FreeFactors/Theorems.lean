module

public import B0192.Descent.FreeProduct
public import B0192.Descent.FreeProductRank

public section

namespace B0192

open Module Monoid.Coprod

universe u

variable {K G : Type u} [DivisionRing K] [Group G]

theorem exists_retract_of_large_rank (ht : IsTorsionFreeGroup G)
    (h : ∀ (H : Type u) [Group H] [IsMulFG H] [Nontrivial H] (i : H →* G),
      Function.Injective i →
      ∃ (A B : Type u) (_ : Group A) (_ : Group B), Nontrivial A ∧
        Nonempty (Monoid.Coprod A B ≃* H) ∧ IsVirtuallyLocallyIndicable A ∧
        HasLinnellDivisionRings K A)
    (n : ℕ) (H : Type u) [Group H] [IsMulFG H] (i : H →* G) (hi : Function.Injective i)
    (hb : ¬ (IsVirtuallyLocallyIndicable H ∧ HasLinnellDivisionRings K H)) :
    ∃ (F : Type u) (_ : Group F) (q : H →* F) (s : F →* H),
      (∀ y, q (s y) = y) ∧ IsVirtuallyLocallyIndicable F ∧ HasLinnellDivisionRings K F ∧
      ∀ (D : Type u) [DivisionRing D] (ρ : F →* D), Function.Injective ρ →
        n ≤ finrank D (crossedHomomorphisms ρ) := by
  induction n generalizing H with
  | zero =>
    let F := (⊥ : Subgroup H)
    have hh := virtualIndicability_and_linnell_of_hughesFree K
      (isLewin_of_subsingleton F).isHughesFreeEmbeddable
    exact ⟨F, inferInstance, 1, F.subtype, fun y => Subsingleton.elim _ _, hh.1, hh.2,
      fun _ _ _ _ => Nat.zero_le _⟩
  | succ n ih =>
    have : Nontrivial H := by
      by_contra! h₁
      exact hb (virtualIndicability_and_linnell_of_hughesFree K
        (isLewin_of_subsingleton H).isHughesFreeEmbeddable)
    obtain ⟨A, B, _, _, hA, ⟨e⟩, ha, hl⟩ := h H i hi
    have hfg : IsMulFG (Monoid.Coprod A B) :=
      IsMulFG.of_surjective e.symm.toMonoidHom e.symm.surjective
    have hfa : IsMulFG A := IsMulFG.of_surjective
      (lift (MonoidHom.id A) (1 : B →* A)) (fun a => ⟨inl a, rfl⟩)
    have hfb : IsMulFG B := IsMulFG.of_surjective
      (lift (1 : A →* B) (MonoidHom.id B)) (fun b => ⟨inr b, rfl⟩)
    have ht' := isTorsionFreeGroup_of_injective (i.comp e.toMonoidHom)
      (hi.comp e.injective) ht
    have hbad : ¬ (IsVirtuallyLocallyIndicable B ∧ HasLinnellDivisionRings K B) := fun hh =>
      hb (virtualIndicability_and_linnell_of_equiv e
        (virtualIndicability_and_linnell_coprod ht' ⟨ha, hl⟩ hh))
    obtain ⟨F, _, q, s, hs, hv, hd, hn⟩ := ih B (i.comp (e.toMonoidHom.comp inr))
      (hi.comp (e.injective.comp inr_injective)) hbad
    obtain ⟨f, t, he⟩ := freeProduct_retraction e q s hs
    have hF : IsMulFG F := IsMulFG.of_surjective q (fun y => ⟨s y, hs y⟩)
    have hAF : IsMulFG (Monoid.Coprod A F) :=
      IsMulFG.of_surjective f (fun y => ⟨t y, he y⟩)
    have ht'' := isTorsionFreeGroup_of_injective (i.comp t)
      (hi.comp (show Function.LeftInverse f t from he).injective) ht
    have hh := virtualIndicability_and_linnell_coprod ht'' ⟨ha, hl⟩ ⟨hv, hd⟩
    refine ⟨_, inferInstance, f, t, he, hh.1, hh.2, fun D _ ρ hρ => ?_⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (hn D (ρ.comp inr) (hρ.comp inr_injective))
      (crossedHomomorphisms.finrank_lt ρ hρ))

theorem freeFactorDescent : FreeFactorDescent.{u} := by
  intro K G _ _ ht h
  have hh (H : Subgroup G) (hf : H.FG) :
      IsVirtuallyLocallyIndicable H ∧ HasLinnellDivisionRings K H := by
    let _ : IsMulFG H := hf
    obtain ⟨s, hs⟩ := Group.isMulFG_iff.mp (inferInstance : IsMulFG H)
    by_contra hb
    obtain ⟨F, _, q, t, he, _, hl, hn⟩ := exists_retract_of_large_rank ht h
      (s.card + 1) H H.subtype H.subtype_injective hb
    obtain ⟨D, _, ρ, hρ⟩ := hl.representation
    have hu := crossedHomomorphisms.finrank_le_generators hs q (fun y => ⟨t y, he y⟩) ρ
    exact (Nat.not_succ_le_self s.card) ((hn D ρ hρ).trans hu)
  exact ⟨fun H hf => (hh H hf).1, fun X =>
    X.hasUniqueLinnell_of_fg fun H hf => (hh H hf).2 (X.restrict H)⟩


end B0192
