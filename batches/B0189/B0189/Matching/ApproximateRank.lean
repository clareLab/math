module

public import B0189.Matching.Ranks
public import B0189.ApproximateRank.Ultraproduct
public import B0189.Petz.ApproximationLimit

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

theorem spectralPoint_strongPower {R : Graph → Graph → Prop} {φ : Graph → ℝ}
    (h : φ ∈ asymptoticSpectrum R) (G : Graph) (l : ℕ) :
    φ (strongPower G l) = φ G ^ l := by
  induction l with
  | zero => rw [strongPower, h.1, pow_zero]
  | succ l ih => rw [strongPower, h.2.2.1, ih, pow_succ]

theorem matchingApproximateRank : MatchingApproximateRank := by
  intro G hG hM l
  obtain ⟨hp, ht, _⟩ := triangleFreeMatchingRanks G hG hM
  have he : complementApproximateProjectiveRank G = (G.n : ℝ) / 2 :=
    le_antisymm ((approximateProjectiveRankBounds.2.2 G).trans hp.le)
      (ht.ge.trans (approximateProjectiveRankBounds.2.1 G))
  rw [spectralPoint_strongPower approximateProjectiveRankLimit.2.2, he]

end B0189

end
