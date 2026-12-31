module

public import B0198.Arithmetic.QuadraticNormTheorem

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L]
variable {S : Finset (PrimeIdeal K)} {T : Finset (PrimeIdeal L)}

theorem normSubgroup_indices (hd : Module.finrank K L = 2)
    (a : Kˣ) (ha : ¬ IsSquare a.val) (hs : IsSquare (algebraMap K L a.val))
    (hS : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S)
    (hT : ↑T = placesAbove L S) (hc : outsidePrincipal S) (ht : outsidePrincipal T) :
    (localNormSubgroup a (allPlaces S)).index =
      2 ^ ((allPlaces S).filter (nonsplit a)).card ∧
    (localNormSubgroup a (allPlaces S) ⊔ sUnits S).index = 2 := by
  let : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  obtain ⟨hm, hi⟩ := normIndex K L hd a ha hs S T hS hT hc ht
  refine (normIntersection ?_ ?_ _ hm hi (localNormSubgroup_index_sup hd a ha hs hT hc ht)
    (localNormSubgroup_index_lower a S (fun v _ => exists_local_nonNorm a v))).2
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨σ, hσ, hu⟩ := exists_conjugation hd
    apply (mem_sUnits_extension hT _).mp
    have e : Units.map (algebraMap K L : K →* L) (Units.map (Algebra.norm K : L →* K) y) =
        y * Units.map (σ : L →* L) y := Units.ext (norm_conjugate hσ hu y.val)
    rw [e]
    exact (sUnits T).mul_mem hy (mem_sUnits_conjugate hT σ y hy)
  · rintro _ ⟨y, _, rfl⟩
    exact fun v _ => localNorm_of_quadraticNorm a _ (quadraticNorm_norm hd a ha hs y.val) v


theorem normPlaces_extension (a : Kˣ) (ha : ¬ IsSquare a.val)
    (U : Finset (PrimeIdeal K)) :
    ∃ S : Finset (PrimeIdeal K), U ⊆ S ∧ outsidePrincipal S ∧
      (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S) ∧
      (localNormSubgroup a (allPlaces S)).index =
        2 ^ ((allPlaces S).filter (nonsplit a)).card ∧
      (localNormSubgroup a (allPlaces S) ⊔ sUnits S).index = 2 := by
  obtain ⟨L, _, _, _, hd, hs⟩ := exists_quadratic_extension a ha
  obtain ⟨V, _, hV, _⟩ := exists_norm_places L a a
  obtain ⟨S, T, h, hT, hc, ht⟩ := principalPlacesAbove L (U ∪ V)
  have hS (p : PrimeIdeal K) (hp : (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a)) : p ∈ S :=
    h (mem_union_right _ (hV p hp))
  exact ⟨S, subset_union_left.trans h, hc, hS, normSubgroup_indices hd a ha hs hS hT hc ht⟩

end B0198.Arithmetic
