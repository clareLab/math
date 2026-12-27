module

public import B0070.Normal.Quantile
public import B0172.Normal.Basic

@[expose] public section

namespace B0172

open MeasureTheory Real Set Filter Topology

export B0070 (exists_normalCdf_eq normalQuantile normalCdf_normalQuantile normalCdf_mem_Ioo
  normalQuantile_normalCdf normalQuantile_eq_iff strictMonoOn_normalQuantile normalQuantile_one_sub
  continuousAt_normalQuantile continuousOn_normalQuantile measurable_normalQuantile
  hasDerivAt_normalQuantile phi_normalQuantile_one_sub)

theorem normalQuantile_half : normalQuantile (1 / 2) = 0 := by
  rw [← normalCdf_zero, normalQuantile_normalCdf]

theorem normalQuantile_nonneg {q : ℝ} (hq : q ∈ Ioo 0 1) (h : 1 / 2 ≤ q) :
    0 ≤ normalQuantile q := by
  rw [← normalQuantile_half]
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · exact (strictMonoOn_normalQuantile ⟨by norm_num, by norm_num⟩ hq h).le

end B0172
