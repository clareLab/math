module

public import B0198.RamifiedCharacters.Core.MatchingSets
public import B0198.RamifiedCharacters.Core.SupportSums

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

open scoped Classical in
def SupportOffMatchingSums : Prop :=
  ∀ (D : Datum) (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D), HasReferencePair d →
    ∃ Dstar C : ℝ, ∀ᶠ X : ℕ in atTop,
      ∑ᶠ U ∈ regularSupports D X,
        B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
          ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
            offMatching d X (supportTwist D U) Dstar zS /
              ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ) ≤
        C * X

end B0198.Moment
