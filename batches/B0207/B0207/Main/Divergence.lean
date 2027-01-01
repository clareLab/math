module

public import B0207.Divergence.Rescale
public import B0207.Recovery.LOneEmbedding
public import B0207.Main.Reduction

@[expose] public section

namespace B0207

noncomputable section

open Filter Statements

theorem eventually_not_ballEmbedsWith_of_centralLOneMaps (X : Type*) [NormedAddCommGroup X]
    (h : ∀ L₀ : ℝ, 1 ≤ L₀ → (∀ N, BallEmbedsWith X N L₀) → ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ K : Finset (ℝ × ℝ × ℝ), (∀ g ∈ K, g ∈ dyadicPoints) → CentralLOneMaps C c K) :
    ∀ D : ℝ, ∀ᶠ N in atTop, ¬ BallEmbedsWith X N D := by
  intro D
  by_contra hD
  rw [not_eventually] at hD
  simp only [not_not] at hD
  have hall : ∀ N, BallEmbedsWith X N (max D 1) := by
    intro N
    obtain ⟨M, hNM, hM⟩ := (frequently_atTop.mp hD) N
    exact ballEmbedsWith_of_le (ballEmbedsWith_mono hM (le_max_left _ _)) hNM
  obtain ⟨C, c, hC, hc, hK⟩ := h (max D 1) (le_max_right _ _) hall
  refine not_forall_lOneMaps (C := 2 + C) (c := min (1 / 2) (c / (2 * (C + 1))) / 10)
    (by linarith) (by positivity) fun K hKd => ?_
  exact lOneMaps_of_centralLOneMaps hC hc (hK _ (centralCompletion_dyadic hKd))

end

end B0207
