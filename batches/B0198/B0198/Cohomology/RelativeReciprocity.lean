module

public import B0198.Cohomology.SimultaneousLocalSplitting
public import B0198.Cohomology.GlobalParity
public import B0198.Cohomology.LocalGlobal

public section

namespace B0198.Cohomology

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] {S T : Set (Place K)}

theorem TamePlaces.mono (ht : TamePlaces S) (h : T ⊆ S) : TamePlaces T :=
  ⟨fun p hp => ht.1 p (h hp), fun v hv => ht.2 v (h hv)⟩

theorem TamePlaces.unique (ht : TamePlaces S) : ∀ v ∈ S, UniqueTwoTorsion (localUnits K v) := by
  rintro (p | v) hv
  · have := completion_charZero p
    exact (ht.1 p hv).subgroup.1
  · exact (ht.2 v hv).elim

theorem relativeReciprocity : Statements.RelativeReciprocity := by
  intro K _ _ r hr S ht
  have eq := globalParity K (AlgebraicClosure K) (Place K) (localUnits K) r S ht.unique
  rw [eq, show BrauerInjectivity ↔ QuadraticNormPrinciple from localGlobalEquivalence]
  constructor
  · rintro ⟨norm, h⟩
    refine ⟨norm, fun a b hf hs => ?_⟩
    obtain ⟨c, hc, h2, _, test⟩ := quadraticFactor K a b
    rw [← hr.support_eq hc a b test] at hf hs ⊢
    apply h c hc 1 _ hf hs
    · intro v
      rw [← map_add]
      exact (r v).pull_boundary h2
    · simpa only [pow_one, two_smul] using h2
  · rintro ⟨norm, h⟩
    refine ⟨norm, fun c hc n hn hf hs hb => ?_⟩
    rcases (ramificationSet r c).eq_empty_or_nonempty with he | he
    · rw [he, Set.ncard_empty]
      exact ⟨0, rfl⟩
    obtain ⟨H, ho, hi, nf, hp, hv⟩ :=
      simultaneousLocalSplitting K r hr c hc he hf (ht.mono hs) hb
    rcases quadraticDescent K H ho hi c hc n hn hp hv with bad | good
    · obtain ⟨L, _, _, a, b, loc, neg⟩ := bad
      exact (neg (norm L a b loc)).elim
    · obtain ⟨a, b, test⟩ := good
      rw [hr.support_eq hc a b test] at hf hs ⊢
      exact h a b hf hs

end B0198.Cohomology
