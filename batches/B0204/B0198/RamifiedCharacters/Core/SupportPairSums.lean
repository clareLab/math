module

public import B0198.RamifiedCharacters.Core.SupportFirstPairs
public import B0198.RamifiedCharacters.Core.SectionDecomposition

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

variable {D : Datum}

open scoped Classical in
def supportPairTerm (d : LowDatum D) (hS : IsEnlargedSet D (enlargedSet D)) (X : ℕ)
    (Dstar : ℝ) (U : Finset (PrimeIdeal D.F)) (p q : PrimeIdeal D.F) : ℝ :=
  B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
    ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
      firstPairTerm d X U (largePrimes D X (supportTwist D U)) Dstar zS p q /
        ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ)

open scoped Classical in
theorem supportOffMatching_eq_sum_pairs (d : LowDatum D) (hS : IsEnlargedSet D (enlargedSet D))
    {X : ℕ} (hb : 0 < bOf X) {Dstar : ℝ} (hD : 0 < Dstar) :
    ∑ᶠ U ∈ regularSupports D X,
        B0198.Sums.indicator (SmallRank' D X (supportTwist D U)) *
          ∑ zS ∈ (finite_unramifiedCocycles hS d).toFinset,
            offMatching d X (supportTwist D U) Dstar zS /
              ∏ i : LargePosition D X (supportTwist D U), (annihilatorCard d i.1.1 : ℝ) =
      ∑ U ∈ (regularSupports_finite X).toFinset, ∑ p ∈ U, ∑ q ∈ U.erase p,
        supportPairTerm d hS X Dstar U p q := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (regularSupports_finite X)]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hU' : U ∈ regularSupports D X := (Set.Finite.mem_toFinset _).1 hU
  unfold supportPairTerm
  simp only [offMatching_supportTwist_eq_sum d hb hU' hD, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => Finset.sum_comm)

end B0198.Moment
