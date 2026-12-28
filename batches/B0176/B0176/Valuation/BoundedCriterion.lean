module

public import B0176.Valuation.FactorizationCriterion

@[expose] public section

noncomputable section

namespace B0176

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w}

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
theorem InterpolationOver.nat_sum [Countable X] (hI : InterpolationOver Γ ℕ) :
    InterpolationOver Γ (ℕ ⊕ X) := by
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ ⊕ X)
  exact hI.interpolationBetween s hs s hs

theorem not_properties_of_not_interpolation [Nontrivial Γ] [Nonempty X]
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hP : ¬ InterpolationOver Γ (ℕ ⊕ X)) :
    ¬ WeakDimensionLETwo (Series (integer v) X) ∧ ¬ IsSylvesterDomain (Series (integer v) X) ∧
      ¬ InnerRanksPreserved v X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  by_cases hfin : Finite X
  · refine not_criterion_properties hsurj (fun h => hP ?_) X x
    obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ ⊕ X)
    intro α β hαβ
    exact h.1.interpolationBetween s hs s hs α β hαβ
  · have hinf : Infinite X := not_finite_iff_infinite.mp hfin
    obtain ⟨e, he⟩ := exists_letters (X := X)
    exact Series.not_properties_of_letters hsurj hP e he

theorem boundedCriterion : Statements.BoundedCriterion := by
  intro K _ Γ _ _ _ _ v hsurj hb
  constructor
  · intro X _
    exact properties_of_factorization hsurj (Series.integralFactorization_of_bounded hb hsurj)
      (not_properties_of_not_interpolation hsurj)
  · have hgen : InterpolationOver Γ ℕ → ∀ r, FinitelyGeneratedInterpolation v r := by
      intro hI
      have h := Series.integralFactorization_of_bounded hb hsurj (X := Unit) hI.nat_sum
      exact finitelyGeneratedInterpolation_of_weakDimension h.weakDimension
    exact ⟨⟨fun h => interpolationOver_of_finitelyGeneratedInterpolation hsurj (h 1), hgen⟩,
      ⟨fun h => interpolationOver_of_finitelyGeneratedInterpolation hsurj h.1,
        fun h => ⟨hgen h 1, hgen h 2⟩⟩⟩

end B0176
