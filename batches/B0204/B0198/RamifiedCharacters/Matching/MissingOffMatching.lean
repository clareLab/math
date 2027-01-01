module

public import B0198.RamifiedCharacters.Core.MissingLabels
public import B0198.RamifiedCharacters.Core.SupportSums

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

def levelRegularSupports (D : Datum) (k X : ℕ) : Set (Finset (PrimeIdeal D.F)) :=
  {U | U ∈ regularSupports D X ∧ ∃ ξ : LocalClasses (enlargedSet D),
    RegularSupport (enlargedSet D) (levelFields' D (k + 1)) (intervalList k)
      (regConstK' D k).1 (regConstK' D k).2 X ξ ↑U}

open scoped Classical in
def MissingOffMatchingSums : Prop :=
  ∀ (D : Datum) (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D), HasReferencePair d →
    ∀ k : ℕ, 7 ≤ k → ∀ I ∈ intervalList k, ∀ (v : Residue D d.lattice 1) (M : ℕ),
    ∃ Dstar C : ℝ, ∀ᶠ X : ℕ in atTop,
      ∑ᶠ U ∈ levelRegularSupports D k X,
        B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
          ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
            offMissing d k X (supportTwist D U) Dstar zS I v /
              ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ) ≤
        C * X / bOf X ^ M

end B0198.Moment
