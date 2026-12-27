module

public import B0154.Parity.Forward

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

theorem sharp_deficit_forces_induced_matchings : SharpDeficitForcesInducedMatchings := by
  intro c hc
  refine ⟨parity_all_scales c hc, fun h => ?_⟩
  obtain ⟨α₀, L₂, hα₀, hone⟩ := parity_one_scale c hc
  have hE : 0 < exp (-8 / c) / 2 := half_pos (exp_pos _)
  have hapos : 0 < c * (exp (-8 / c) / 2) / 2 / 2 * (c * (exp (-8 / c) / 2)) :=
    mul_pos (half_pos (half_pos (mul_pos hc hE))) (mul_pos hc hE)
  refine ⟨α₀, hα₀, fun N₀ => ?_⟩
  set a := c * (exp (-8 / c) / 2) / 2 / 2 * (c * (exp (-8 / c) / 2)) with ha
  set M := max L₂ (log ((N₀ : ℝ) + 2) / a) + 1 with hM
  obtain ⟨ε, hε, hεM, τ, hτ, hlaw⟩ := h (exp (-M)) (exp_pos _)
  have hLj : M < log (1 / ε) := by
    have := (log_lt_iff_lt_exp hε).2 hεM
    rw [one_div, log_inv]
    linarith
  have hL₂ : L₂ ≤ log (1 / ε) := by linarith [le_max_left L₂ (log ((N₀ : ℝ) + 2) / a)]
  obtain ⟨n, hn1, -, Hn⟩ := hone ε τ hε hL₂ hτ hlaw
  have hlogN₀ : log ((N₀ : ℝ) + 2) ≤ log n := by
    have h1 : log ((N₀ : ℝ) + 2) / a ≤ M := by
      linarith [le_max_right L₂ (log ((N₀ : ℝ) + 2) / a)]
    have h2 := (div_le_iff₀ hapos).1 h1
    have h3 := mul_le_mul_of_nonneg_left hLj.le hapos.le
    linarith
  have hlog2 : 0 < log ((N₀ : ℝ) + 2) :=
    log_pos (by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)])
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, log_zero] at hlogN₀
      linarith
    · exact_mod_cast h0
  have hnN : (N₀ : ℝ) + 2 ≤ n := (log_le_log_iff (by positivity) hnpos).1 hlogN₀
  refine ⟨n, by exact_mod_cast (by linarith : (N₀ : ℝ) ≤ n), ?_⟩
  have hexp : (n : ℝ) ^ (1 / 2 + c * exp (-8 / c) / 128) ≤
      (n : ℝ) ^ (1 / 2 + c * (exp (-8 / c) / 2) / 2 / 32) := by
    refine rpow_le_rpow_of_exponent_le (by linarith) ?_
    have := mul_pos hc (exp_pos (-8 / c))
    linarith
  exact ruzsaSzemerediGraph_of_hasInducedMatchings (Hn.mono hexp le_rfl)
    (Fintype.card_fin n).le (Fintype.card_fin n).le

end

end B0154
