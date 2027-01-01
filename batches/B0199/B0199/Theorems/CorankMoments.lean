module

public import B0199.Moment.Generating
public import B0199.Theorems.DualMoments
public import B0199.Realizations.LieBettiIdentity

@[expose] public section

namespace B0199.Cyclic

def NewCorankMomentsP : Prop :=
  (∀ 𝒜 : CyclicRealizationClass, MomentHypotheses 𝒜 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
    ∀ A ∈ 𝒜 p F L, 0 < A.dimension → A.SelfDualConstituents → A.NewCorankMomentsBounded) ∧
  ∀ 𝒜 : CyclicRealizationClass, GeneralMomentHypotheses 𝒜 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
    ∀ A ∈ 𝒜 p F L, 0 < A.dimension → A.NewCorankMomentsBounded

theorem newCorankMoments : NewCorankMomentsP :=
  ⟨fun _ hE _ _ hp2 _ _ _ _ _ _ _ _ hA _ hS =>
    newCorankMomentsBounded_of_selfDual Moment.Assembly.generatingClassesOdd hE hp2 hA hS,
  fun _ hE _ _ hp2 _ _ _ _ _ _ _ _ hA _ =>
    boundedNewRankMoments_of_dualSelmer Moment.Assembly.generatingClassesOdd
      hE.toMomentHypotheses hp2 hA
      (dualSelmer_of_lieBetti hE.toGeneralSelmerHypotheses hp2 hA
        (lieBettiIdentity hE.toGeneralSelmerHypotheses hA))⟩

end B0199.Cyclic
