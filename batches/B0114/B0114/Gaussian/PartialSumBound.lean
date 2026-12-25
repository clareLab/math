module

public import B0114.Statements.Main

@[expose] public section

namespace B0114

theorem sub_mul_pos_of_bounds {δ n a SA Sa Sn : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hn : 0 < n)
    (ha0 : δ * n ≤ a) (ha1 : a ≤ (1 - δ) * n) (h1 : 4 / δ * Real.sqrt n < SA)
    (h2 : |Sa - SA| ≤ 2 * Real.sqrt n) (h3 : |Sn - SA| ≤ 2 * Real.sqrt n) :
    0 < Sa - a / n * Sn := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  set s := Real.sqrt n
  have hp0 : δ ≤ a / n := by rw [le_div_iff₀ hn]; exact ha0
  have hp1 : a / n ≤ 1 - δ := by rw [div_le_iff₀ hn]; exact ha1
  set p := a / n
  have key : Sa - p * Sn = (1 - p) * Sa - p * (Sn - Sa) := by ring
  have h2' := abs_le.mp h2
  have h3' := abs_le.mp h3
  have h8 : 8 < 4 / δ := by
    rw [lt_div_iff₀ hδ0]
    linarith
  have hSa : (4 / δ - 2) * s < Sa := by linarith
  have hSa0 : 0 < Sa := lt_trans (mul_pos (by linarith) hs) hSa
  have hδδ : δ * (4 / δ) = 4 := by field_simp
  have hd : δ * (4 / δ - 2) = 4 - 2 * δ := by rw [mul_sub, hδδ]; ring
  have hA : (4 - 2 * δ) * s ≤ (1 - p) * Sa :=
    calc (4 - 2 * δ) * s = δ * ((4 / δ - 2) * s) := by rw [← mul_assoc, hd]
      _ ≤ δ * Sa := mul_le_mul_of_nonneg_left hSa.le hδ0.le
      _ ≤ (1 - p) * Sa := mul_le_mul_of_nonneg_right (by linarith) hSa0.le
  have hdiff : Sn - Sa ≤ 4 * s := by linarith
  have hB : p * (Sn - Sa) ≤ (1 - δ) * (4 * s) :=
    calc p * (Sn - Sa) ≤ p * (4 * s) := mul_le_mul_of_nonneg_left hdiff (by linarith)
      _ ≤ (1 - δ) * (4 * s) := mul_le_mul_of_nonneg_right hp1 (by positivity)
  rw [key]
  linarith [mul_pos hδ0 hs]

end B0114
