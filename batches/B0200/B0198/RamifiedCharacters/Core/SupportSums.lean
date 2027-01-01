module

public import B0198.RamifiedCharacters.Core.SupportCounts
public import B0198.Moment.ReferencePairs

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

def supportTwist (D : Datum) (U : Finset (PrimeIdeal D.F)) : SquareClass D.F :=
  Classical.epsilon fun a => oddSupport (enlargedSet D) a = ↑U

def regularSupports (D : Datum) (X : ℕ) : Set (Finset (PrimeIdeal D.F)) :=
  {U | (∃ a : SquareClass D.F, oddSupport (enlargedSet D) a = ↑U) ∧
    ∃ ξ : LocalClasses (enlargedSet D), RegularSupport (enlargedSet D) (referenceFields' D)
      lowIntervals (regConst' D).1 (regConst' D).2 X ξ ↑U}

variable {D : Datum}

theorem oddSupport_supportTwist {U : Finset (PrimeIdeal D.F)}
    (h : ∃ a : SquareClass D.F, oddSupport (enlargedSet D) a = ↑U) :
    oddSupport (enlargedSet D) (supportTwist D U) = ↑U :=
  Classical.epsilon_spec h

theorem finite_supports {F : Type} [Field F] [NumberField F] (X : ℝ) :
    ({U : Finset (PrimeIdeal F) | ∏ q ∈ U, primeNorm q ≤ X} : Set _).Finite := by
  refine ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F) ⌊X⌋₊).preimage
    prod_asIdeal_injective.injOn).subset fun U hU => ?_
  have h : (Ideal.absNorm (∏ q ∈ U, q.asIdeal) : ℝ) ≤ X := by
    rw [absNorm_prod_asIdeal]
    exact hU
  exact Nat.le_floor h

theorem regularSupports_subset (X : ℕ) :
    regularSupports D X ⊆ {U | ∏ q ∈ U, primeNorm q ≤ X} :=
  fun _ hU => prod_primeNorm_le_of_regularSupport hU.2.choose_spec

theorem regularSupports_finite (X : ℕ) : (regularSupports D X).Finite :=
  (finite_supports (X : ℝ)).subset (regularSupports_subset X)

end B0198.Moment
