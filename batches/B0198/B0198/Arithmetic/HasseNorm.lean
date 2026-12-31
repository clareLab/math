module

public import B0198.Arithmetic.LocalNormIndexBound
public import B0198.Arithmetic.NormIntersection
public import B0198.Arithmetic.NormPatterns
public import B0198.Arithmetic.QuadraticNormIndex

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L]
variable {S : Finset (PrimeIdeal K)} {T : Finset (PrimeIdeal L)}

theorem localNormSubgroup_index_sup (hd : Module.finrank K L = 2)
    (a : Kˣ) (ha : ¬ IsSquare a.val) (hs : IsSquare (algebraMap K L a.val))
    (hT : ↑T = placesAbove L S) (hc : outsidePrincipal S) (ht : outsidePrincipal T) :
    (localNormSubgroup a (allPlaces S) ⊔ sUnits S).index ≤ 2 := by
  let H := localNormSubgroup a (allPlaces S) ⊔ sUnits S
  have he : (localSquareClasses S).ker ≤ H :=
    (localSquareClasses_ker a S).trans le_sup_left
  rw [← Subgroup.index_map_eq (G' := LocalClasses S) H (f := localSquareClasses S)
    (localSquareClasses_surjective S) he]
  apply localNormIndexBound K L hd a ha hs S T hT hc ht
  intro b hb
  refine ⟨b, ?_, rfl⟩
  rcases hb with hb | hb
  · exact Subgroup.mem_sup_right ((mem_sUnits S b).mpr hb)
  · exact Subgroup.mem_sup_left (fun v _ => localNorm_of_quadraticNorm a b hb v)

theorem normSubgroup_eq (hd : Module.finrank K L = 2)
    (a : Kˣ) (ha : ¬ IsSquare a.val) (hs : IsSquare (algebraMap K L a.val))
    (hS : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S)
    (hT : ↑T = placesAbove L S) (hc : outsidePrincipal S) (ht : outsidePrincipal T)
    (hf : ∀ v ∈ allPlaces S, nonsplit a v → ∃ b : Kˣ, ¬ localNorm a b v) :
    localNormSubgroup a (allPlaces S) ⊓ sUnits S =
      (sUnits T).map (Units.map (Algebra.norm K : L →* K)) := by
  let : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  obtain ⟨hm, hi⟩ := normIndex K L hd a ha hs S T hS hT hc ht
  refine (normIntersection ?_ ?_ _ hm hi (localNormSubgroup_index_sup hd a ha hs hT hc ht)
    (localNormSubgroup_index_lower a S hf)).1
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨σ, hσ, hu⟩ := exists_conjugation hd
    apply (mem_sUnits_extension hT _).mp
    have e : Units.map (algebraMap K L : K →* L) (Units.map (Algebra.norm K : L →* K) y) =
        y * Units.map (σ : L →* L) y := Units.ext (norm_conjugate hσ hu y.val)
    rw [e]
    exact (sUnits T).mul_mem hy (mem_sUnits_conjugate hT σ y hy)
  · rintro _ ⟨y, _, rfl⟩
    exact fun v _ => localNorm_of_quadraticNorm a _ (quadraticNorm_norm hd a ha hs y.val) v

universe u

theorem quadraticNormTheorem_of_local
    (hf : ∀ (K : Type u) [Field K] [NumberField K] (a : Kˣ) (v : Place K),
      nonsplit a v → ∃ b : Kˣ, ¬ localNorm a b v) : Statements.QuadraticNormTheorem.{u} := by
  intro K _ _ a b
  refine ⟨localNorm_of_quadraticNorm a b, fun hb => ?_⟩
  by_cases ha : IsSquare a.val
  · obtain ⟨z, hz⟩ := ha
    rw [hz, ← sq]
    exact quadraticNorm_split _ _ fun e => a.ne_zero (by simp [hz, e])
  obtain ⟨L, _, _, _, hd, hs⟩ := exists_quadratic_extension a ha
  let : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  obtain ⟨S, T, hS, he, hc, ht, hu⟩ := exists_norm_places L a b
  have hm : b ∈ localNormSubgroup a (allPlaces S) ⊓ sUnits S :=
    ⟨fun v _ => hb v, (mem_sUnits S b).mpr hu⟩
  rw [normSubgroup_eq hd a ha hs hS he hc ht (fun v _ => hf K a v)] at hm
  obtain ⟨y, _, rfl⟩ := hm
  exact quadraticNorm_norm hd a ha hs y.val

end B0198.Arithmetic
