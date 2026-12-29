module

public import B0188.ProP.QuotientTransition
public import B0188.ProP.RestrictionComplex

public section

open B0176 B0183

namespace B0188

open FoxDerivatives

universe u v

attribute [local instance] Level.quotientFintype

theorem restrictionComplex : RestrictionComplex.{u, v} := by
  classical
  intro p hprime G _ _ _ _ _ hG _ _ H _ ho hb e R _ _ U hu hu' a c T N J hT hj
  obtain ⟨f, hf, hs, X, _, ⟨b⟩⟩ := hb
  obtain ⟨g, hg⟩ := hs (Multiplicative.ofAdd 1)
  have hH := IsProPGroup.subgroup H hG
  obtain ⟨t, ht, he, _⟩ := exists_padic_section hH f hf g hg
  have hc : IsClosed (f.ker : Set H) := isClosed_eq hf continuous_const
  have : CompactSpace f.ker := isCompact_iff_compactSpace.mp hc.isCompact
  have hp : (p : R) ∈ (⊥ : Ideal R) := Ideal.mem_bot.mpr (CharP.cast_eq_zero R p)
  obtain ⟨D⟩ := nonempty_foxDerivatives f t (ht.comp hf) he hp hH b
  obtain ⟨P, hP, _, _⟩ := D.exists_presentation (subgroupIntersection H U) ∅ ∅
  let i : Level D U := ⟨U, le_rfl, P, hP⟩
  let _ := Fintype.ofEquiv _ e
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hprime.out.ne_zero
  have : NeZero n := ⟨by have := hprime.out.one_lt; omega⟩
  let F := fun l : Level D U => (l.rowDifferential T hu hn ht).complex
  refine ⟨Level D U, F, i, (i.rowDifferential T hu hn ht).bound + 1, ?_, ?_, ?_, ?_⟩
  · intro l
    exact l.exists_transition hu hn ht T hG (ht.comp hf) e N J hT hj
  · exact i.injective hu hn ht T hG hu'
  · exact (i.rowDifferential T hu hn ht).complex_bounded
  · exact ⟨scalarRowEquiv (T.map (quotientEvaluation R U))⟩

theorem virtualApproximation : Statements.VirtualApproximation.{u, v} :=
  virtualApproximation_of_restrictionComplex restrictionComplex

end B0188
