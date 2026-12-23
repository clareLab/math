module

public import B0071.Statements.Main
public import B0071.TwoSite.Main

@[expose] public section

namespace B0071

theorem cross_polytope_local_minimum : Statements.CrossPolytopeLocalMinimum := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨c₁, hc₁, C, hC, s₁, hs₁, hone⟩ := one_site k
  obtain ⟨c₂, hc₂, s₂, hs₂, htwo⟩ := two_site k
  refine ⟨min c₁ c₂, C, min s₁ s₂, lt_min hc₁ hc₂, hC, lt_min hs₁ hs₂, fun d hd ↦ ?_⟩
  have hm : crossRadius (k + 2) d (by omega) = expectedMaxAbs (k + 2) :=
    crossRadius_eq_integral_maxAbs _ _ _
  rw [hm]
  intro m A p₁ p₂ e s hs hss
  obtain ⟨y₀, hy₀, hmin, hlo, hup⟩ := hone d hd s hs (hss.trans_le (min_le_left _ _)).le
  have h2 := htwo d hd s hs (hss.trans_le (min_le_right _ _)).le
  refine ⟨⟨y₀, hy₀, hmin, le_trans ?_ hlo, hup⟩, le_trans ?_ h2⟩
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hs _).le
  · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_pos hs _).le

end B0071
