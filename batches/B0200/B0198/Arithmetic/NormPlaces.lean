module

public import B0198.Arithmetic.DiscriminantBound
public import B0198.Arithmetic.PrimeFibers
public import B0198.Arithmetic.SUnitExtension

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem outsidePrincipal.mono {S U : Finset (PrimeIdeal K)} (hc : outsidePrincipal S)
    (h : S ⊆ U) : outsidePrincipal U := by
  intro p hp
  obtain ⟨x, hx⟩ := hc p (fun e => hp (h e))
  exact ⟨x, fun q hq => hx q (fun e => hq (h e))⟩

theorem principalPlacesAbove (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (U : Finset (PrimeIdeal K)) :
    ∃ (S : Finset (PrimeIdeal K)) (T : Finset (PrimeIdeal L)),
      U ⊆ S ∧ ↑T = placesAbove L S ∧ outsidePrincipal S ∧ outsidePrincipal T := by
  obtain ⟨V, _, hV⟩ := principalOutsideFinite L ∅
  obtain ⟨S, h, hS⟩ := principalOutsideFinite K (U ∪ V.image (primeBelow K))
  let T := S.biUnion (primesAbove L)
  have he : ↑T = placesAbove L S := by
    ext q
    change q ∈ S.biUnion (primesAbove L) ↔ ∃ p ∈ S, _
    simp only [mem_biUnion, mem_primesAbove, primeBelow_eq_iff]
  refine ⟨S, T, subset_union_left.trans h, he, hS, hV.mono ?_⟩
  intro q hq
  exact (above_mem_iff he ((primeBelow_eq_iff _ _).mp rfl)).mpr
    (h (mem_union_right _ (mem_image_of_mem _ hq)))

theorem exists_norm_places (L : Type*) [Field L] [NumberField L] [Algebra K L] (a b : Kˣ) :
    ∃ (S : Finset (PrimeIdeal K)) (T : Finset (PrimeIdeal L)),
      (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S) ∧
      ↑T = placesAbove L S ∧ outsidePrincipal S ∧ outsidePrincipal T ∧ isSUnit S b := by
  obtain ⟨D, hD⟩ := exists_dyadic_set K
  let A := (ord_support_finite a).toFinset
  let B := (ord_support_finite b).toFinset
  obtain ⟨S, T, h, he, hS, hT⟩ := principalPlacesAbove L (D ∪ A ∪ B)
  refine ⟨S, T, ?_, he, hS, hT, ?_⟩
  · intro p hp
    apply h
    apply mem_union_left
    rcases hp with hp | hp
    · exact mem_union_left _ ((hD p).mp hp)
    · exact mem_union_right _ ((Set.Finite.mem_toFinset _).mpr
        (show ord p a ≠ 0 from fun e => hp (by simp [e])))
  · intro p hp
    by_contra hn
    exact hp (h (mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hn)))

end B0198.Arithmetic
