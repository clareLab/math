module

public import B0192.CrossedProduct.DirectedUnion
public import B0192.GraphRing.FactorInclusion
public import B0192.Tree.FiniteFactors

@[expose] public section

namespace B0192

universe u

open Monoid.Coprod

variable {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]

def IsMixed (w : Monoid.Coprod A B) : Prop :=
  (∀ a : A, ¬ IsConj w (inl a)) ∧ ∀ b : B, ¬ IsConj w (inr b)

def IsProperPower {G : Type u} [Group G] (w : G) : Prop :=
  ∃ (y : G) (n : ℕ), 2 ≤ n ∧ w = y ^ n

theorem isMixed_of_coprodMap (i : A →* C) (j : B →* D) {w : Monoid.Coprod A B}
    (h : IsMixed (coprodMap i j w)) : IsMixed w :=
  ⟨fun a ha => h.1 (i a) ((coprodMap i j).map_isConj ha),
    fun b hb => h.2 (j b) ((coprodMap i j).map_isConj hb)⟩

theorem IsProperPower.map {G H : Type u} [Group G] [Group H] {w : G}
    (h : IsProperPower w) (f : G →* H) : IsProperPower (f w) := by
  obtain ⟨y, n, hn, rfl⟩ := h
  exact ⟨f y, n, hn, map_pow _ _ _⟩

theorem exists_fg_relator_inclusion {w : Monoid.Coprod A B}
    (L : Subgroup (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})) (hl : L.FG)
    (h : ∀ (U : Subgroup A) (V : Subgroup B) (v : Monoid.Coprod U V),
      U.FG → V.FG → coprodMap U.subtype V.subtype v = w → HasFactorInjections v) :
    ∃ (U : Subgroup A) (V : Subgroup B) (v : Monoid.Coprod U V)
      (t : (Monoid.Coprod U V ⧸ Subgroup.normalClosure {v}) →*
        (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})),
      U.FG ∧ V.FG ∧ coprodMap U.subtype V.subtype v = w ∧
      Function.Injective t ∧ L ≤ t.range ∧
      ∀ x, t (relatorProjection v x) = relatorProjection w (coprodMap U.subtype V.subtype x) := by
  obtain ⟨U, V, v, hu, hv, he, hm⟩ := exists_fg_factors_of_quotient w L hl
  have ht := (h U V v hu hv he).map U.subtype V.subtype U.subtype_injective V.subtype_injective
  rw [he] at ht
  obtain ⟨_, ⟨t, hi, hf⟩, _⟩ := ht
  refine ⟨U, V, v, t, hu, hv, he, hi, hm.trans ?_, hf⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨_, hf x⟩

theorem isLocallyIndicable_of_fg_factors (w : Monoid.Coprod A B)
    (h : ∀ (U : Subgroup A) (V : Subgroup B) (v : Monoid.Coprod U V),
      U.FG → V.FG → coprodMap U.subtype V.subtype v = w →
      HasFactorInjections v ∧ IsLocallyIndicable (Monoid.Coprod U V ⧸ Subgroup.normalClosure {v})) :
    IsLocallyIndicable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}) := by
  apply isLocallyIndicable_of_cofinal
  intro L hl
  obtain ⟨U, V, v, t, hu, hv, he, hi, hm, _⟩ :=
    exists_fg_relator_inclusion L hl (fun U V v hu hv he => (h U V v hu hv he).1)
  let e := MonoidHom.ofInjective hi
  exact ⟨t.range, hm, isLocallyIndicable_of_injective e.symm.toMonoidHom e.symm.injective
    (h U V v hu hv he).2⟩

theorem hasRelativeCombination_of_fg_factors (w : Monoid.Coprod A B)
    (h : ∀ (U : Subgroup A) (V : Subgroup B) (v : Monoid.Coprod U V),
      U.FG → V.FG → coprodMap U.subtype V.subtype v = w →
      HasFactorInjections v ∧ HasRelativeCombination v) :
    HasFactorInjections w ∧ HasRelativeCombination w := by
  obtain ⟨U, V, hu, hv, v, he⟩ := exists_fg_factors w
  obtain ⟨hi, hc⟩ := h U V v hu hv he
  obtain ⟨ha, _, hb⟩ := hi.map U.subtype V.subtype U.subtype_injective V.subtype_injective
  rw [← he]
  exact ⟨ha, hb hc⟩

end B0192
