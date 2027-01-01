module

public import B0198.Arithmetic.NormPlaces
public import B0198.Arithmetic.QuadraticRayCharacter

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem hilbertSymbol_support_subset (a b : Kˣ) (S : Finset (PrimeIdeal K))
    (hS : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S)
    (hb : isSUnit S b) :
    Function.support (hilbertSymbol a b) ⊆ ↑((allPlaces S).filter (nonsplit a)) := by
  intro v hv
  have hn : nonsplit a v := by
    by_contra hp
    exact hv (ite_eq_left (localNorm_symm b a v (localNorm_of_square_right b a v hp)))
  apply mem_filter.mpr
  refine ⟨?_, hn⟩
  cases v with
  | inr w => exact inr_mem_disjSum.mpr (mem_univ w)
  | inl p =>
    apply inl_mem_disjSum.mpr
    by_contra hp
    have hh := mt (hS p) hp
    push Not at hh
    exact hv (by simp [hilbertSymbol_odd a p hh.1 hh.2 b, hb p hp])

universe u

theorem quadraticReciprocity_of_uniqueNormRelation (h : Statements.NormRelations.{u,u}) :
    Statements.QuadraticReciprocity.{u} := by
  intro K _ _ a b
  refine ⟨finiteHilbertSupport K a b, ?_⟩
  by_cases ha : IsSquare a.val
  · obtain ⟨z, hz⟩ := ha
    have hn : quadraticNorm a.val b.val := by
      rw [hz, ← sq]
      exact quadraticNorm_split _ _ fun e => a.ne_zero (by simp [hz, e])
    simp [hilbertSymbol_of_norm a b hn]
  obtain ⟨L, _, _, _, hd, hs⟩ := exists_quadratic_extension a ha
  obtain ⟨S, T, hS, he, hc, ht, hb⟩ := exists_norm_places L a b
  let U := (allPlaces S).filter (nonsplit a)
  rw [finsum_eq_sum_of_support_subset _ (hilbertSymbol_support_subset a b S hS hb)]
  exact (h K L hd a ha hs S T hS he hc ht U (Subset.refl _)).mpr (Or.inr rfl) b hb

end B0198.Arithmetic
