module

public import B0192.GraphRing.RelativeCombination
public import B0192.Tree.PushoutQuotient

@[expose] public section

namespace B0192

universe u

open Monoid.Coprod

variable {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]

abbrev relatorProjection (w : Monoid.Coprod A B) :=
  QuotientGroup.mk' (Subgroup.normalClosure {w})

def HasFactorInjections (w : Monoid.Coprod A B) : Prop :=
  Function.Injective ((relatorProjection w).comp (inl : A →* Monoid.Coprod A B)) ∧
  Function.Injective ((relatorProjection w).comp (inr : B →* Monoid.Coprod A B))

def HasRelativeCombination (w : Monoid.Coprod A B) : Prop :=
  RelativeCombination ((relatorProjection w).comp (inl : A →* Monoid.Coprod A B))
    ((relatorProjection w).comp (inr : B →* Monoid.Coprod A B))

def IsRelatorInclusion (w : Monoid.Coprod A B) (v : Monoid.Coprod C D)
    (f : Monoid.Coprod A B →* Monoid.Coprod C D) : Prop :=
  ∃ t : (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w}) →*
    (Monoid.Coprod C D ⧸ Subgroup.normalClosure {v}),
    Function.Injective t ∧ ∀ x, t (relatorProjection w x) = relatorProjection v (f x)

theorem HasFactorInjections.map_left {w : Monoid.Coprod A B} (hw : HasFactorInjections w)
    (i : A →* C) (hi : Function.Injective i) :
    let f := coprodMap i (MonoidHom.id B)
    HasFactorInjections (f w) ∧ IsRelatorInclusion w (f w) f ∧
      (HasRelativeCombination w → HasRelativeCombination (f w)) := by
  intro f
  obtain ⟨t, ht, h⟩ := (isGroupPushout_inl (B := B) i).quotient w
  obtain ⟨hl, hr⟩ := h.injective hw.1 hi
  have et : t.comp ((relatorProjection w).comp inr) = (relatorProjection (f w)).comp inr :=
    MonoidHom.ext fun b => ht (inr b)
  refine ⟨⟨hr, ?_⟩, ⟨t, hl, ht⟩, ?_⟩
  · rw [← et]
    exact hl.comp hw.2
  intro hc
  unfold HasRelativeCombination
  rw [← et]
  exact h.relativeCombination hw.1 hi ((relatorProjection w).comp inr) hc

theorem HasFactorInjections.map_right {w : Monoid.Coprod A B} (hw : HasFactorInjections w)
    (j : B →* D) (hj : Function.Injective j) :
    let f := coprodMap (MonoidHom.id A) j
    HasFactorInjections (f w) ∧ IsRelatorInclusion w (f w) f ∧
      (HasRelativeCombination w → HasRelativeCombination (f w)) := by
  intro f
  obtain ⟨t, ht, h⟩ := (isGroupPushout_inr (A := A) j).quotient w
  obtain ⟨hl, hr⟩ := h.injective hw.2 hj
  have et : t.comp ((relatorProjection w).comp inl) = (relatorProjection (f w)).comp inl :=
    MonoidHom.ext fun a => ht (inl a)
  refine ⟨⟨?_, hr⟩, ⟨t, hl, ht⟩, ?_⟩
  · rw [← et]
    exact hl.comp hw.1
  intro hc
  unfold HasRelativeCombination
  rw [← et]
  exact (h.relativeCombination hw.2 hj ((relatorProjection w).comp inl)
    (RelativeCombination.symm hc)).symm

theorem HasFactorInjections.map {w : Monoid.Coprod A B} (hw : HasFactorInjections w)
    (i : A →* C) (j : B →* D) (hi : Function.Injective i) (hj : Function.Injective j) :
    HasFactorInjections (coprodMap i j w) ∧ IsRelatorInclusion w (coprodMap i j w)
      (coprodMap i j) ∧ (HasRelativeCombination w → HasRelativeCombination (coprodMap i j w)) := by
  obtain ⟨ha, ⟨s, hs, he⟩, hu⟩ := hw.map_left i hi
  obtain ⟨hb, ⟨t, ht, hf⟩, hv⟩ := ha.map_right j hj
  rw [← coprodMap_eq i j w]
  refine ⟨hb, ⟨t.comp s, ht.comp hs, fun x => ?_⟩, fun h => hv (hu h)⟩
  rw [MonoidHom.comp_apply, he, hf, coprodMap_eq i j x]

end B0192
