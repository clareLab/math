module

public import B0199.Moment.Means.FibreExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0199.Moment.Means

open Finset

theorem fibre_bound {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq Ω] (B : I → Type)
    [∀ i, Fintype (B i)] (τ : ∀ i, B i → Ω) (κ : I → ℂ) (F : ∀ i, B i → ℂ) (w : Ω → ℂ)
    (G : Finset Ω) (R δ : ℝ)
    (hG : ∀ a ∈ G, w a = ∑ i, κ i * ∑ t ∈ univ.filter (fun t => τ i t = a), F i t)
    (hw : ∀ a, ‖w a‖ ≤ R)
    (hbad : ∀ a ∉ G, ‖∑ i, κ i * ∑ t ∈ univ.filter (fun t => τ i t = a), F i t‖ ≤ R)
    (hF : ∀ i, ‖∑ t, F i t‖ ≤ Fintype.card (B i) * δ) :
    ‖∑ a, w a‖ ≤ 2 * R * (univ \ G).card + (∑ i, ‖κ i‖ * Fintype.card (B i)) * δ := by
  have h := norm_sum_le_of_fibres B τ κ F w G R hG hw hbad
  have h2 : ∑ i, ‖κ i‖ * ‖∑ t, F i t‖ ≤ ∑ i, ‖κ i‖ * (Fintype.card (B i) * δ) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hF i) (norm_nonneg _)
  have h3 : ∑ i, ‖κ i‖ * (Fintype.card (B i) * δ) =
      (∑ i, ‖κ i‖ * Fintype.card (B i)) * δ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end B0199.Moment.Means
