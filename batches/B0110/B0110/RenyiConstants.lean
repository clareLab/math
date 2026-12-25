module

public import B0110.Statements.Main
public import B0042.Renyi
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0110

open B0042 B0042.Statements Statements
open scoped ENNReal

noncomputable section

section LineExponent

theorem one_lt_toReal {α : ℝ≥0∞} (hα : 1 < α) (htop : α ≠ ⊤) : 1 < α.toReal := by
  have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hα
  rwa [ENNReal.toReal_one] at h

theorem toReal_lt_one {α : ℝ≥0∞} (hα : α < 1) : α.toReal < 1 := by
  have h := (ENNReal.toReal_lt_toReal (ne_top_of_lt hα) ENNReal.one_ne_top).2 hα
  rwa [ENNReal.toReal_one] at h

theorem lineExponent_pos {α : ℝ≥0∞} (hα : α ≠ 1) : 0 < lineExponent α := by
  unfold lineExponent
  split_ifs with h0 h1
  · norm_num
  · have htop : α ≠ ⊤ := fun h => h0 (Or.inr h)
    have ha := one_lt_toReal h1 htop
    exact lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  · have hlt : α < 1 := lt_of_le_of_ne (not_lt.1 h1) hα
    have hne : α ≠ 0 := fun h => h0 (Or.inl h)
    have ha0 : 0 < α.toReal := ENNReal.toReal_pos hne (ne_top_of_lt hlt)
    have ha1 := toReal_lt_one hlt
    exact lt_min (by norm_num) (div_pos (by linarith) (by linarith))

theorem lineExponent_le (α : ℝ≥0∞) : lineExponent α ≤ 1 / 4 := by
  unfold lineExponent
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
  · exact min_le_left _ _

theorem lineExponent_upper {α : ℝ≥0∞} (hα : 1 < α) (htop : α ≠ ⊤) :
    1 / (1 - 2 * lineExponent α) ≤ α.toReal := by
  have ha := one_lt_toReal hα htop
  have hle : lineExponent α ≤ (α.toReal - 1) / (2 * α.toReal) := by
    unfold lineExponent
    rw [ite_eq_right (not_or.2 ⟨(lt_trans zero_lt_one hα).ne', htop⟩), ite_eq_left hα]
    exact min_le_right _ _
  have h1 : 1 / α.toReal ≤ 1 - 2 * lineExponent α := by
    have h2 : 2 * lineExponent α ≤ (α.toReal - 1) / α.toReal := by
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
      calc 2 * lineExponent α ≤ 2 * ((α.toReal - 1) / (2 * α.toReal)) := this
        _ = (α.toReal - 1) / α.toReal := by field_simp
    have h3 : (α.toReal - 1) / α.toReal = 1 - 1 / α.toReal := by field_simp
    linarith
  have hpos : 0 < 1 / α.toReal := by positivity
  calc 1 / (1 - 2 * lineExponent α) ≤ 1 / (1 / α.toReal) :=
        one_div_le_one_div_of_le hpos h1
    _ = α.toReal := one_div_one_div _

theorem lineExponent_lower {α : ℝ≥0∞} (hα : α < 1) :
    α.toReal ≤ 1 / (1 + 2 * lineExponent α) := by
  have ha1 := toReal_lt_one hα
  have hapos := lineExponent_pos hα.ne
  by_cases h0 : α = 0
  · subst h0
    rw [ENNReal.toReal_zero]
    exact (div_pos one_pos (by linarith)).le
  have ha0 : 0 < α.toReal := ENNReal.toReal_pos h0 (ne_top_of_lt hα)
  have hle : lineExponent α ≤ (1 - α.toReal) / (2 * α.toReal) := by
    unfold lineExponent
    rw [ite_eq_right (not_or.2 ⟨h0, ne_top_of_lt hα⟩), ite_eq_right (not_lt.2 hα.le)]
    exact min_le_right _ _
  have h1 : 1 + 2 * lineExponent α ≤ 1 / α.toReal := by
    have h2 : 2 * lineExponent α ≤ (1 - α.toReal) / α.toReal := by
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
      calc 2 * lineExponent α ≤ 2 * ((1 - α.toReal) / (2 * α.toReal)) := this
        _ = (1 - α.toReal) / α.toReal := by field_simp
    have h3 : (1 - α.toReal) / α.toReal = 1 / α.toReal - 1 := by field_simp
    linarith
  calc α.toReal = 1 / (1 / α.toReal) := (one_div_one_div _).symm
    _ ≤ 1 / (1 + 2 * lineExponent α) := one_div_le_one_div_of_le (by positivity) h1

end LineExponent

section Window

variable {K L J : ℝ} {β : ℝ≥0∞} {DX DY : ℕ}

theorem windowCenter_of_one_lt (hβ : 1 < β) :
    windowCenter K L J β DX DY = t0 K L J DX DY := by
  rw [windowCenter, ite_eq_left hβ]

theorem windowRadius_of_one_lt (hβ : 1 < β) :
    windowRadius K L J β DX DY = tau K (t0 K L J DX DY) (upperDrop K L J β DX DY) DY := by
  rw [windowRadius, ite_eq_left hβ]

theorem windowGain_of_one_lt (hβ : 1 < β) :
    windowGain K L J β DX DY =
      sExp (upperDrop K L J β DX DY) DY * upperDrop K L J β DX DY / 4 := by
  rw [windowGain, ite_eq_left hβ]

theorem windowSlack_of_one_lt (hβ : 1 < β) :
    windowSlack K L J β DX DY = upperDrop K L J β DX DY / 4 := by
  rw [windowSlack, ite_eq_left hβ]

theorem windowRadius_of_lt_one (hβ : β < 1) :
    windowRadius K L J β DX DY = lowerTime K L J DX / 2 := by
  rw [windowRadius, ite_eq_right (not_lt.2 hβ.le)]

theorem windowGain_of_lt_one (hβ : β < 1) :
    windowGain K L J β DX DY =
      lowerExponent K L J β DX * (3 * lowerTime K L J DX * |J| / 16) / 2 := by
  rw [windowGain, ite_eq_right (not_lt.2 hβ.le)]

theorem windowSlack_of_lt_one (hβ : β < 1) :
    windowSlack K L J β DX DY = 3 * lowerTime K L J DX * |J| / 16 / 2 := by
  rw [windowSlack, ite_eq_right (not_lt.2 hβ.le)]

theorem upperDrop_pos (hβ : 1 < β) (hΔ : 0 < Delta K L J DX DY) (hD : 0 < DY) :
    0 < upperDrop K L J β DX DY := by
  unfold upperDrop
  refine lt_min hΔ (mul_pos (mul_pos (by norm_num) (by exact_mod_cast hD)) ?_)
  split_ifs with htop
  · norm_num
  · have hb := one_lt_toReal hβ htop
    exact div_pos (by linarith) (by linarith)

theorem upperDrop_le (K L J : ℝ) (β : ℝ≥0∞) (DX DY : ℕ) :
    upperDrop K L J β DX DY ≤ Delta K L J DX DY := min_le_left _ _

theorem sExp_upperDrop_le (htop : β ≠ ⊤) (hD : 0 < DY) :
    2 * sExp (upperDrop K L J β DX DY) DY ≤ (β.toReal - 1) / β.toReal := by
  have h1 : sExp (upperDrop K L J β DX DY) DY ≤ upperDrop K L J β DX DY / (8 * DY) :=
    min_le_right _ _
  have h2 : upperDrop K L J β DX DY ≤ 4 * DY * ((β.toReal - 1) / β.toReal) := by
    unfold upperDrop
    rw [ite_eq_right htop]
    exact min_le_right _ _
  have hD' : (0 : ℝ) < 8 * DY := by positivity
  have h3 : upperDrop K L J β DX DY / (8 * DY) ≤ (β.toReal - 1) / β.toReal / 2 := by
    rw [div_le_iff₀ hD']
    nlinarith
  linarith

theorem lowerTime_pos (hK : 0 < K) (hJ : J ≠ 0) (hL : 0 ≤ L) : 0 < lowerTime K L J DX := by
  unfold lowerTime
  have hA : 0 < L * DX + Real.exp L := by
    have := Real.exp_pos L
    have : 0 ≤ L * DX := mul_nonneg hL (Nat.cast_nonneg _)
    linarith
  exact lt_min (by positivity) (div_pos (abs_pos.2 hJ) (by positivity))

theorem lowerExponent_pos (hK : 0 < K) (hJ : J ≠ 0) (hL : 0 ≤ L) (hβ : β < 1) :
    0 < lowerExponent K L J β DX := by
  unfold lowerExponent
  have hθ := lowerTime_pos (DX := DX) hK hJ hL
  refine lt_min (lt_min (by norm_num) ?_) (by positivity)
  split_ifs with h0
  · norm_num
  · have hb0 : 0 < β.toReal := ENNReal.toReal_pos h0 (ne_top_of_lt hβ)
    have hb1 := toReal_lt_one hβ
    exact div_pos (by linarith) (by linarith)

theorem lowerExponent_le (K L J : ℝ) (β : ℝ≥0∞) (DX : ℕ) :
    lowerExponent K L J β DX ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)

theorem lowerExponent_le_time (K L J : ℝ) (β : ℝ≥0∞) (DX : ℕ) :
    lowerExponent K L J β DX ≤ lowerTime K L J DX * |J| / (50 * (1 + L ^ 2)) :=
  min_le_right _ _

theorem toReal_le_lowerExponent (hβ : β < 1) (hs : 0 < lowerExponent K L J β DX) :
    β.toReal ≤ 1 / (1 + 2 * lowerExponent K L J β DX) := by
  by_cases h0 : β = 0
  · subst h0
    rw [ENNReal.toReal_zero]
    exact (div_pos one_pos (by linarith)).le
  have hb0 : 0 < β.toReal := ENNReal.toReal_pos h0 (ne_top_of_lt hβ)
  have hle : lowerExponent K L J β DX ≤ (1 - β.toReal) / (2 * β.toReal) := by
    have h1 : lowerExponent K L J β DX ≤
        (if β = 0 then 1 / 8 else (1 - β.toReal) / (2 * β.toReal)) :=
      (min_le_left _ _).trans (min_le_right _ _)
    rwa [ite_eq_right h0] at h1
  have h1 : 1 + 2 * lowerExponent K L J β DX ≤ 1 / β.toReal := by
    have h2 : 2 * lowerExponent K L J β DX ≤ (1 - β.toReal) / β.toReal := by
      have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
      calc 2 * lowerExponent K L J β DX ≤ 2 * ((1 - β.toReal) / (2 * β.toReal)) := this
        _ = (1 - β.toReal) / β.toReal := by field_simp
    have h3 : (1 - β.toReal) / β.toReal = 1 / β.toReal - 1 := by field_simp
    linarith
  calc β.toReal = 1 / (1 / β.toReal) := (one_div_one_div _).symm
    _ ≤ 1 / (1 + 2 * lowerExponent K L J β DX) :=
        one_div_le_one_div_of_le (by linarith) h1

end Window

end

end B0110
