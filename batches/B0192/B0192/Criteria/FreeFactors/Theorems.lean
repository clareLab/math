module

public import B0192.Criteria.EdgeContraction
public import B0192.Criteria.EdgeSubdivision
public import B0192.Descent.FreeProduct
public import B0192.Topology.ManifoldCover
public import B0192.CrossedProduct.LocalUniqueness

public section

namespace B0192

open Monoid.Coprod PermutationEquations

universe u

theorem freeProductGeneratorBound : FreeProductGeneratorBound.{u} := by
  intro A B _ _ s hs
  obtain ⟨V, E, F, hv, he, hf, hc, hr⟩ := exists_rigid hs
  obtain ⟨a, b, ha, hb, ht⟩ := generator_bound hv he hf hr
  exact ⟨a, b, ha, hb, by omega⟩


variable {G K : Type u} [Group G] [DivisionRing K]

theorem card_pos_of_generates [Nontrivial G] {s : Finset G}
    (hs : Subgroup.closure (s : Set G) = ⊤) : 0 < s.card := by
  by_contra! h
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  rw [he, Finset.coe_empty, Subgroup.closure_empty] at hs
  exact bot_ne_top hs

theorem virtualIndicability_and_linnell_by_generators (ht : IsTorsionFreeGroup G)
    (h : ∀ (J : Type u) [Group J] [IsMulFG J] [Nontrivial J] (i : J →* G),
      Function.Injective i → IsFreelyIndecomposable J →
        IsVirtuallyLocallyIndicable J ∧ HasLinnellDivisionRings K J)
    (n : ℕ) (H : Type u) [Group H] (i : H →* G) (hi : Function.Injective i)
    (s : Finset H) (hs : Subgroup.closure (s : Set H) = ⊤) (hn : s.card ≤ n) :
    IsVirtuallyLocallyIndicable H ∧ HasLinnellDivisionRings K H := by
  classical
  induction n using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    cases subsingleton_or_nontrivial H with
    | inl hH =>
      exact virtualIndicability_and_linnell_of_hughesFree K
        (isLewin_of_subsingleton H).isHughesFreeEmbeddable
    | inr hH =>
      have hfg : IsMulFG H := Group.isMulFG_iff.mpr ⟨s, hs⟩
      by_cases hu : IsFreelyIndecomposable H
      · exact h H i hi hu
      by_contra hbad
      apply hu
      intro A B _ _ _ _ hd
      obtain ⟨e⟩ := hd
      let q := e.symm.toMonoidHom
      have hq : Function.Surjective q := e.symm.surjective
      have hfg' : IsMulFG (Monoid.Coprod A B) := IsMulFG.of_surjective q hq
      have hg : Subgroup.closure (↑(s.image q) : Set (Monoid.Coprod A B)) = ⊤ := by
        rw [Finset.coe_image, ← MonoidHom.map_closure, hs, Subgroup.map_top_of_surjective _ hq]
      obtain ⟨a, b, ha, hb, hc⟩ := freeProductGeneratorBound A B _ hg
      have hle : a.card + b.card ≤ n := hc.trans (Finset.card_image_le.trans hn)
      have h₁ := card_pos_of_generates ha
      have h₂ := card_pos_of_generates hb
      let j := i.comp e.toMonoidHom
      have hj : Function.Injective j := hi.comp e.injective
      have hA := ih a.card (by omega) A (j.comp inl) (hj.comp inl_injective) a ha le_rfl
      have hB := ih b.card (by omega) B (j.comp inr) (hj.comp inr_injective) b hb le_rfl
      exact hbad (virtualIndicability_and_linnell_of_equiv e
        (virtualIndicability_and_linnell_coprod (isTorsionFreeGroup_of_injective j hj ht) hA hB))

theorem freeDecompositionDescent : FreeDecompositionDescent.{u} := by
  intro X _ _ _ _ o K _ hm ht h
  have hu (H : Type u) [Group H] [IsMulFG H] [Nontrivial H]
      (i : H →* FundamentalGroup X o) (hi : Function.Injective i)
      (hind : IsFreelyIndecomposable H) :
      IsVirtuallyLocallyIndicable H ∧ HasLinnellDivisionRings K H := by
    obtain ⟨E, t, p, e, hp, he, _, _, hE, _, ⟨d⟩⟩ := hm.exists_cover o i.range
    let _ := t
    let _ := hE
    let a := d.trans (MonoidHom.ofInjective hi).symm
    have hf : IsMulFG (FundamentalGroup E e) :=
      IsMulFG.of_surjective a.symm.toMonoidHom a.symm.surjective
    refine virtualIndicability_and_linnell_of_equiv a
      (h E p e hp he a.symm.injective.nontrivial hf ?_)
    rintro A B _ _ _ _ ⟨b⟩
    exact hind A B ⟨b.trans a⟩
  have hv (H : Subgroup (FundamentalGroup X o)) (hf : H.FG) :
      IsVirtuallyLocallyIndicable H ∧ HasLinnellDivisionRings K H := by
    obtain ⟨s, hs⟩ := Group.isMulFG_iff.mp (show IsMulFG H from hf)
    exact virtualIndicability_and_linnell_by_generators ht hu s.card H H.subtype
      H.subtype_injective s hs le_rfl
  exact ⟨hv, fun Y => Y.hasUniqueLinnell_of_fg fun H hf => (hv H hf).2 (Y.restrict H)⟩


end B0192
