module

public import B0176.Series.PrincipalDimension
public import B0176.Series.PrincipalRank

@[expose] public section

noncomputable section

namespace B0176

universe u v w

def FiniteSubalphabetRank (K : Type u) [Field K] (X : Type w) : Prop :=
  ∀ {a b : ℕ} (P : Mat (Series K X) a b),
    ∃ J : Finset X, innerRank (P.map (Series.restrict J)) = innerRank P

namespace Series

variable {B : Type u} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] {K : Type v} [Field K]
  [Algebra B K] [IsFractionRing B K] {X : Type w}

theorem innerRankByFiniteSubalphabets_of {a b : ℕ} (A : Mat (Series B X) a b)
    (h : FiniteSubalphabetRank K X) :
    InnerRankByFiniteSubalphabets (A.map (map (algebraMap B K))) (innerRank A) := by
  refine ⟨innerRank_map_eq A, fun J => ?_, ?_⟩
  · rw [← innerRank_map_eq (K := K) A]
    exact innerRank_map_le (restrictRingHom J) _
  · obtain ⟨J, hJ⟩ := h (A.map (map (algebraMap B K)))
    exact ⟨J, hJ.trans (innerRank_map_eq A)⟩

open scoped Classical in
theorem principalSeriesProperties_of (h : FiniteSubalphabetRank K X) :
    PrincipalSeriesProperties K (Series B X) id
      ((if IsField B then 0 else 1) + (if Nonempty X then 1 else 0)) :=
  ⟨isSylvesterDomain_principal, hasFreeRightKernels, hasFreeRightKernels_op,
    hasWeakGlobalDimension_principal B X, fun A => by
      rw [Matrix.map_id]
      exact innerRankByFiniteSubalphabets_of A h⟩

end Series

end B0176
