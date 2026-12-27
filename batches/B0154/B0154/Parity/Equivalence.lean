module

public import B0154.Parity.Forward
public import B0154.Parity.GraphLaw

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

theorem sharp_deficit_equivalence : SharpDeficitEquivalence := by
  have h12 : (∃ c > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → PaletteParityLaw c ε 0) →
      ∃ c > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ τ ≥ 0, PaletteParityLaw c ε τ :=
    fun ⟨c, hc, ε₀, hε₀, h⟩ => ⟨c, hc, ε₀, hε₀, fun ε h1 h2 => ⟨0, le_rfl, h ε h1 h2⟩⟩
  have h23 : (∃ c > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ τ ≥ 0, PaletteParityLaw c ε τ) →
      ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        RuzsaSzemerediGraph N ((N : ℝ) ^ (1 / 2 + δ)) (α * N) := by
    rintro ⟨c, hc, h⟩
    obtain ⟨α, hα, N₀, hN⟩ := parity_all_scales c hc h
    exact ⟨α, _, hα, div_pos (mul_pos hc (exp_pos _)) (by norm_num), N₀, hN⟩
  have h34 : (∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        RuzsaSzemerediGraph N ((N : ℝ) ^ (1 / 2 + δ)) (α * N)) →
      ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        RuzsaSzemerediGraphAvg N ((N : ℝ) ^ (1 / 2 + δ)) (α * N) :=
    fun ⟨α, δ, hα, hδ, N₀, hN⟩ =>
      ⟨α, δ, hα, hδ, N₀, fun N hN' => ruzsaSzemerediGraphAvg_of_ruzsaSzemerediGraph (hN N hN')⟩
  have h41 : (∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        RuzsaSzemerediGraphAvg N ((N : ℝ) ^ (1 / 2 + δ)) (α * N)) →
      ∃ c > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → PaletteParityLaw c ε 0 :=
    fun ⟨_, _, hα, hδ, _, hN⟩ =>
      (paletteParityLaw_of_graphs hα hδ hN).imp fun _ ⟨hc, _, h⟩ => ⟨hc, h⟩
  refine ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩, ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩, fun α δ hα hδ ⟨N₀, hN⟩ => ?_⟩
  obtain ⟨_, -, rfl, h⟩ := paletteParityLaw_of_graphs hα hδ hN
  exact h

end

end B0154
