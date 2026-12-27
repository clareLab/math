module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace B0142

open Set Filter Topology

theorem eq_zero_of_isLocalMin_max {g g' : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hmin : IsLocalMin (fun τ ↦ g τ (s τ)) 0) (hle : ∀ σ, g 0 σ ≤ g 0 (s 0))
    (hs : ContinuousAt s 0)
    (hd : ∀ᶠ τ in 𝓝 0, ∀ σ, HasDerivAt (fun τ ↦ g τ σ) (g' τ σ) τ)
    (hc : ContinuousAt (fun q : ℝ × ℝ ↦ g' q.1 q.2) (0, s 0)) : g' 0 (s 0) = 0 := by
  by_contra hk
  set k := g' 0 (s 0)
  have hk2 : 0 < k * k := mul_self_pos.2 hk
  have hc' : ContinuousAt (fun q : ℝ × ℝ ↦ g' q.1 q.2 * k) (0, s 0) :=
    hc.mul continuousAt_const
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1 (hc'.eventually (lt_mem_nhds hk2))
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.1 hd
  obtain ⟨ε₃, hε₃, h₃⟩ := Metric.eventually_nhds_iff.1 hmin
  obtain ⟨ε₄, hε₄, h₄⟩ := Metric.continuousAt_iff.1 hs ε₁ hε₁
  set m := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hm : 0 < m := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
  have hm₁ : m ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hm₂ : m ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hm₃ : m ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hm₄ : m ≤ ε₄ := (min_le_right _ _).trans (min_le_right _ _)
  set t := m / 2
  have ht : 0 < t := half_pos hm
  have htm : t < m := half_lt_self hm
  have key : ∀ τ, |τ| ≤ t → g 0 (s 0) ≤ g τ (s τ) ∧ ∀ ξ, |ξ| ≤ t →
      HasDerivAt (fun x ↦ g x (s τ)) (g' ξ (s τ)) ξ ∧ 0 < g' ξ (s τ) * k := by
    intro τ hτ
    have hτ' : dist τ 0 < ε₄ := by
      rw [Real.dist_eq, sub_zero]
      linarith
    have hsτ := h₄ hτ'
    refine ⟨h₃ (by rw [Real.dist_eq, sub_zero]; linarith), fun ξ hξ ↦ ⟨?_, ?_⟩⟩
    · exact h₂ (by rw [Real.dist_eq, sub_zero]; linarith) (s τ)
    · have hq : dist (ξ, s τ) (0, s 0) < ε₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, sub_zero]; linarith, hsτ⟩
      exact h₁ hq
  have hcont : ∀ τ, |τ| ≤ t → ContinuousOn (fun ξ ↦ g ξ (s τ)) (Icc (-t) t) := fun τ hτ ξ hξ ↦
    ((key τ hτ).2 ξ (abs_le.2 hξ)).1.continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hτ : |t| ≤ t := (abs_of_pos ht).le
    obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope (f := fun ξ ↦ g ξ (s t))
      (f' := fun ξ ↦ g' ξ (s t)) (hab := ht)
      (hfc := (hcont t hτ).mono (Icc_subset_Icc (by linarith) le_rfl))
      (hff' := fun ξ hξ ↦ ((key t hτ).2 ξ (abs_le.2 ⟨by linarith [hξ.1], hξ.2.le⟩)).1)
    have hneg' : g' ξ (s t) < 0 := by
      have := ((key t hτ).2 ξ (abs_le.2 ⟨by linarith [hξ.1], hξ.2.le⟩)).2
      by_contra hc
      push Not at hc
      nlinarith
    rw [hξd, sub_zero, div_lt_iff₀ ht, zero_mul] at hneg'
    linarith [(key t hτ).1, hle (s t)]
  · have hτ : |-t| ≤ t := by rw [abs_neg, abs_of_pos ht]
    obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope (f := fun ξ ↦ g ξ (s (-t)))
      (f' := fun ξ ↦ g' ξ (s (-t))) (hab := (by linarith : -t < 0))
      (hfc := (hcont (-t) hτ).mono (Icc_subset_Icc le_rfl ht.le))
      (hff' := fun ξ hξ ↦ ((key (-t) hτ).2 ξ (abs_le.2 ⟨hξ.1.le, by linarith [hξ.2]⟩)).1)
    have hpos' : 0 < g' ξ (s (-t)) := by
      have := ((key (-t) hτ).2 ξ (abs_le.2 ⟨hξ.1.le, by linarith [hξ.2]⟩)).2
      by_contra hc
      push Not at hc
      nlinarith
    rw [hξd, zero_sub, neg_neg, lt_div_iff₀ ht, zero_mul] at hpos'
    linarith [(key (-t) hτ).1, hle (s (-t))]

end B0142
