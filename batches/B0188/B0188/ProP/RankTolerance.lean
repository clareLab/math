module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0188

theorem dimension_gap_le {w o u d q l δ r α η : ℝ} (ho : 0 < o) (hq : 0 < q)
    (hu : 0 ≤ u) (hα : 0 ≤ α) (ha : r < α) (hl : l = q * α)
    (hw : w / o ≤ r) (hd : (r - η) * u ≤ d) (hδ : 0 ≤ δ)
    (h : (o * l - w * q) * δ ≤ (w * u - o * d) * l) :
    δ ≤ α / (α - r) * η * u := by
  have he := (div_le_iff₀ ho).mp hw
  have h₁ : o * q * (α - r) ≤ o * l - w * q := by
    rw [hl]
    linarith only [mul_le_mul_of_nonneg_right he hq.le]
  have h₂ : w * u - o * d ≤ o * η * u := by
    linarith only [mul_le_mul_of_nonneg_right he hu, mul_le_mul_of_nonneg_left hd ho.le]
  have h₃ := ((mul_le_mul_of_nonneg_right h₁ hδ).trans h).trans
    (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ l by rw [hl]; positivity))
  rw [hl] at h₃
  have h₄ : (α - r) * δ ≤ α * η * u := by
    apply le_of_mul_le_mul_left _ (mul_pos ho hq)
    linarith only [h₃]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr ha), mul_comm δ]
  exact h₄

theorem cyclic_rank_le {u d B b i s y δ r α η γ : ℝ} (hb : 0 < B) (hi : 0 < i)
    (hγ : 0 < γ) (hu : u = (s + i) * B) (he : i = γ * (s + i))
    (hs : 0 ≤ s) (hη : 0 ≤ η) (hd : d ≤ r * u) (hl : (r - η) * B ≤ b)
    (hδ : δ ≤ α * η * u) (h : i * y + s * b ≤ δ + d) :
    y / B ≤ r + ((α + 1) / γ) * η := by
  have ht := mul_le_mul_of_nonneg_left hl hs
  have h₁ : i * (y - r * B) ≤ (α + 1) * η * u := by
    rw [hu] at hδ hd ⊢
    linarith only [h, ht, hd, hδ, mul_nonneg (mul_nonneg hi.le hη) hb.le]
  have h₂ : i * (y - r * B) ≤ i * (((α + 1) / γ) * η * B) := by
    refine h₁.trans (le_of_eq ?_)
    rw [hu]
    conv_rhs => lhs; rw [he]
    field_simp
  have h₃ := le_of_mul_le_mul_left h₂ hi
  rw [div_le_iff₀ hb]
  linarith only [h₃]

end B0188
