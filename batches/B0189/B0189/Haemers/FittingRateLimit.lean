module

public import B0189.Haemers.RelativeLimit

public section

namespace B0189

open Statements

theorem fittingRateLimit : FittingRateLimit := by
  intro G hG
  refine ⟨fun _ hE => conversionRate_limit G hG hE, ?_⟩
  intro R g hl hu hg hh
  have h := relativeCapacity_limit hl hu hg hh G hG
  rw [relativeCapacity_eq_of_bounds hl hu hg hh] at h
  exact h

end B0189
