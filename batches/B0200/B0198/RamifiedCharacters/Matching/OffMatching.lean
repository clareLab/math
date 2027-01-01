module

public import B0198.RamifiedCharacters.Core.MatchingSets

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

open scoped Classical in
def OffMatchingMeans : Prop :=
  ∀ (D : Datum) (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D), HasReferencePair d →
    ∃ Dstar C : ℝ, ∀ᶠ X : ℕ in atTop,
      average Set.univ (fun a => B0198.Sums.indicator (Arith.Regular (enlargedSet D)
          (referenceFields' D) lowIntervals (regConst' D).1 (regConst' D).2 X a ∧
            SmallRank' D X a) *
        ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
          offMatching d X a Dstar zS /
            ∏ i : LargePosition D X a, (annihilatorCard d i.1.1 : ℝ)) X ≤ C

end B0198.Moment
