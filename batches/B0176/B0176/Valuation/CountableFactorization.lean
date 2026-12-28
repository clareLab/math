module

public import B0176.Valuation.BoundedCriterion

@[expose] public section

noncomputable section

namespace B0176

universe u v w

def CountableFactorization : Prop :=
  ∀ (K : Type u) [Field K] (Γ : Type v) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Nontrivial Γ] (v : AddValuation K (WithTop Γ)), (∀ γ : Γ, ∃ x, v x = γ) →
    InterpolationOver Γ ℕ → NestedBallsCondition v → ¬ BoundedBallChainsIntersect v →
    ∀ (X : Type w) [Nonempty X] [Countable X], Series.IntegralFactorization v X

theorem valuationCriterion_of (hc : CountableFactorization.{u, v, w}) :
    Statements.ValuationCriterion.{u, v, w} := by
  intro K _ Γ _ _ _ _ v hsurj X _ _ P
  have hsuff : P → Series.IntegralFactorization v X := by
    rintro ⟨hI, hn⟩
    by_cases hb : BoundedBallChainsIntersect v
    · exact Series.integralFactorization_of_bounded hb hsurj hI.nat_sum
    · exact hc K Γ v hsurj hI hn hb X
  have h12 : FinitelyGeneratedInterpolation v 1 ∧ FinitelyGeneratedInterpolation v 2 → P :=
    fun h => ⟨interpolationOver_of_finitelyGeneratedInterpolation hsurj h.1,
      nestedBallsCondition_of_finitelyGeneratedInterpolation hsurj h.2⟩
  have hall : P → ∀ r, FinitelyGeneratedInterpolation v r := fun hp =>
    finitelyGeneratedInterpolation_of_weakDimension (hsuff hp).weakDimension
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨properties_of_factorization hsurj hsuff
    (fun hp => not_criterion_properties hsurj hp X x), ⟨fun h => h12 ⟨h 1, h 2⟩, hall⟩,
    ⟨h12, fun h => ⟨hall h 1, hall h 2⟩⟩⟩

end B0176
