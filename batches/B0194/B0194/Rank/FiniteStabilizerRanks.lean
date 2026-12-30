module

public import B0194.Rank.LocalSubgroups

public section

namespace B0194

universe u

theorem finite_stabilizer_ranks : Statements.FiniteStabilizerRanks.{u} := by
  intro G _ h k
  have hm (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n) : vnRank A ∈ finiteOrderGroup G := by
    refine vnRank_mem_of_local ?_ A
    intro S
    obtain ⟨H, hs, T, hf⟩ := h S
    exact ⟨H, hs, vnRank_mem_of_finite_stabilizers T hf⟩
  have he := rankGroup_eq_of_vnRank_mem hm k
  refine ⟨he, fun d hd => ?_⟩
  have he' := he.trans (finiteOrderGroup_eq_zmultiples hd)
  exact ⟨fun _ _ => tau_integral_of_rankGroup_eq k hd he', he'⟩

end B0194
