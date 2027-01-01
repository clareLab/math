module

public import B0198.Arithmetic.NormRelationCoefficients

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem reciprocity_of_squareClasses
    (h : ∀ S : Finset (PrimeIdeal K), (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S) →
      Nat.card (LocalClasses S) ≤ (2 ^ (S.card + Fintype.card (InfinitePlace K))) ^ 2)
    (a b : Kˣ) : ∑ᶠ v, hilbertSymbol a b v = 0 := by
  by_cases ha : IsSquare a.val
  · obtain ⟨z, hz⟩ := ha
    have hn : quadraticNorm a.val b.val := by
      rw [hz, ← sq]
      exact quadraticNorm_split _ _ fun e => a.ne_zero (by simp [hz, e])
    simp [hilbertSymbol_of_norm a b hn]
  obtain ⟨D, hd⟩ := exists_dyadic_set K
  let S := D ∪ (ord_support_finite a).toFinset ∪ (ord_support_finite b).toFinset
  have ha' : a ∈ sUnits S := by
    rw [mem_sUnits]
    intro p hp
    by_contra hn
    exact hp (mem_union_left _ (mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hn)))
  have hb : isSUnit S b := by
    intro p hp
    by_contra hn
    exact hp (mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hn))
  have hs (p : PrimeIdeal K) (hp : (2 : 𝓞 K) ∈ p.asIdeal) : p ∈ S :=
    mem_union_left _ (mem_union_left _ ((hd p).mp hp))
  obtain ⟨T, ht, he⟩ := exists_unit_injection S
  obtain ⟨W, hw, hc, _, _, hi⟩ := normPlaces_extension a ha T
  have hsw := ht.trans hw
  have hd' (p : PrimeIdeal K) (hp : (2 : 𝓞 K) ∈ p.asIdeal) : p ∈ W := hsw (hs p hp)
  have hu : a ∈ sUnits W := (mem_sUnits W a).mpr fun p hp =>
    (mem_sUnits S a).mp ha' p fun e => hp (hsw e)
  obtain ⟨V, hV⟩ := normRelation_exists a W hi
  have hv : Function.support (hilbertSymbol a b) ⊆ ↑V := by
    intro v h'
    have h₁ := hilbertSymbol_support_subset a b S (containsRamification_of_sUnit hs ha') hb h'
    obtain ⟨hp, hn⟩ := mem_filter.mp h₁
    exact full_normRelation hc hd' hi (h W hd') hu hV
      (mem_filter.mpr ⟨disjSum_mono hsw (Subset.refl _) hp, hn⟩) (he W hw v hp)
  rw [finsum_eq_sum_of_support_subset _ hv]
  exact hV.2.2 b (fun p hp => hb p fun e => hp (hsw e))

universe u v

theorem normRelations_of_global (h : Statements.QuadraticReciprocity.{u}) :
    Statements.NormRelations.{u,v} := by
  intro K L _ _ _ _ _ _ hd a ha hs S T hS he hc ht
  exact normRelations_of_reciprocity a S (fun b => (h K a b).2)
    (normSubgroup_indices hd a ha hs hS he hc ht).2 hS

end B0198.Arithmetic
