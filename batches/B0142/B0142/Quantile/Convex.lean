module

public import B0142.Ehrhard.Sets
public import B0142.Quantile.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric

theorem gaussianReal_ball_pos (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    gaussianReal 0 1 (ball x ε) ≠ 0 := by
  intro h0
  have h := gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) one_ne_zero h0
  rw [Real.volume_ball] at h
  simp only [ENNReal.ofReal_eq_zero] at h
  linarith

theorem pi_gaussianReal_pos_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < (Measure.pi fun _ ↦ gaussianReal 0 1) U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  refine lt_of_lt_of_le ?_ (measure_mono hball)
  rw [ball_pi _ hε, Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ gaussianReal_ball_pos _ hε)

theorem eq_univ_of_isClosed_of_measure_eq_one {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsClosed K)
    (h1 : (Measure.pi fun _ ↦ gaussianReal 0 1) K = 1) : K = univ := by
  by_contra hne
  have hc : (Kᶜ).Nonempty := by
    rw [nonempty_compl]
    exact hne
  have hpos := pi_gaussianReal_pos_of_isOpen hK.isOpen_compl hc
  rw [prob_compl_eq_one_sub hK.measurableSet, h1, tsub_self] at hpos
  exact lt_irrefl _ hpos

theorem convexOn_quantile_normalCDF {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (hψ : ConvexOn ℝ univ ψ)
    (hc : Continuous ψ) : ConvexOn ℝ univ
      (fun z ↦ quantile ((Measure.pi fun _ ↦ gaussianReal 0 1).map ψ) (normalCDF z)) := by
  set γ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1 with hγ
  set ν := γ.map ψ with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hF : ∀ s, cdf ν s = γ.real {x | ψ x ≤ s} := by
    intro s
    rw [cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply hc.measurable measurableSet_Iic]
    rfl
  have hFγ : ∀ s, γ {x | ψ x ≤ s} = ENNReal.ofReal (cdf ν s) := by
    intro s
    rw [hF, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hclosed : ∀ s, IsClosed {x | ψ x ≤ s} := fun s ↦ isClosed_le hc continuous_const
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with ha0 | ha0
  · have hb1 : b = 1 := by linarith
    rw [← ha0, hb1]
    simp
  rcases hb.eq_or_lt with hb0 | hb0
  · have ha1 : a = 1 := by linarith
    rw [← hb0, ha1]
    simp
  obtain rfl : b = 1 - a := by linarith
  set s₁ := quantile ν (normalCDF x) with hs₁
  set s₂ := quantile ν (normalCDF y) with hs₂
  rw [quantile_le_iff (normalCDF_mem_Ioo _)]
  have h₁ : normalCDF x ≤ cdf ν s₁ := le_cdf_quantile (normalCDF_mem_Ioo x)
  have h₂ : normalCDF y ≤ cdf ν s₂ := le_cdf_quantile (normalCDF_mem_Ioo y)
  have hsub : ∀ p ∈ {x | ψ x ≤ s₁}, ∀ q ∈ {x | ψ x ≤ s₂},
      a • p + (1 - a) • q ∈ {x | ψ x ≤ a * s₁ + (1 - a) * s₂} := by
    intro p hp q hq
    have h := hψ.2 (mem_univ p) (mem_univ q) ha0.le hb0.le (by ring)
    simp only [mem_ofPred_eq, smul_eq_mul] at hp hq h ⊢
    nlinarith
  have hpos₁ : 0 < cdf ν s₁ := lt_of_lt_of_le (normalCDF_pos x) h₁
  have hpos₂ : 0 < cdf ν s₂ := lt_of_lt_of_le (normalCDF_pos y) h₂
  have hall : ∀ (s t : ℝ), cdf ν s = 1 → 0 < cdf ν t →
      (∀ p ∈ {x | ψ x ≤ s}, ∀ q ∈ {x | ψ x ≤ t}, ∀ c ∈ Ioo (0 : ℝ) 1,
        c • p + (1 - c) • q ∈ {x | ψ x ≤ c * s + (1 - c) * t}) →
      ∀ c ∈ Ioo (0 : ℝ) 1, cdf ν (c * s + (1 - c) * t) = 1 := by
    intro s t hs ht hst c hc'
    have hKs : {x | ψ x ≤ s} = univ := eq_univ_of_isClosed_of_measure_eq_one (hclosed s)
      (by rw [hFγ, hs, ENNReal.ofReal_one])
    have hKt : ({x | ψ x ≤ t}).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := hFγ t
      rw [h, measure_empty] at this
      have := (ENNReal.ofReal_eq_zero.1 this.symm)
      linarith
    obtain ⟨q, hq⟩ := hKt
    have hM : {x | ψ x ≤ c * s + (1 - c) * t} = univ := by
      refine eq_univ_of_forall fun z ↦ ?_
      have hz : c • (c⁻¹ • (z - (1 - c) • q)) + (1 - c) • q = z := by
        rw [smul_smul, mul_inv_cancel₀ hc'.1.ne', one_smul, sub_add_cancel]
      rw [← hz]
      exact hst _ (by rw [hKs]; exact mem_univ _) q hq c hc'
    rw [hF, hM, measureReal_def, measure_univ, ENNReal.toReal_one]
  rcases (cdf_le_one ν s₁).eq_or_lt with hF₁ | hF₁
  · rw [hall s₁ s₂ hF₁ hpos₂ (fun p hp q hq c hc' ↦ by
      have h := hψ.2 (mem_univ p) (mem_univ q) hc'.1.le
        (show (0 : ℝ) ≤ 1 - c by linarith [hc'.2]) (show c + (1 - c) = 1 by ring)
      simp only [mem_ofPred_eq, smul_eq_mul] at hp hq h ⊢
      nlinarith [hc'.1, hc'.2]) a ⟨ha0, by linarith⟩]
    exact (normalCDF_lt_one _).le
  rcases (cdf_le_one ν s₂).eq_or_lt with hF₂ | hF₂
  · have hsym : a * s₁ + (1 - a) * s₂ = (1 - a) * s₂ + (1 - (1 - a)) * s₁ := by ring
    rw [hsym, hall s₂ s₁ hF₂ hpos₁ (fun p hp q hq c hc' ↦ by
      have h := hψ.2 (mem_univ p) (mem_univ q) hc'.1.le
        (show (0 : ℝ) ≤ 1 - c by linarith [hc'.2]) (show c + (1 - c) = 1 by ring)
      simp only [mem_ofPred_eq, smul_eq_mul] at hp hq h ⊢
      nlinarith [hc'.1, hc'.2]) (1 - a) ⟨hb0, by linarith⟩]
    exact (normalCDF_lt_one _).le
  have hE := ehrhard_closed_pi n ⟨ha0, by linarith⟩ (hclosed s₁) (hclosed s₂)
    (hclosed (a * s₁ + (1 - a) * s₂)) hsub (by rw [← hF]; exact ⟨hpos₁, hF₁⟩)
    (by rw [← hF]; exact ⟨hpos₂, hF₂⟩)
  rw [← hF, ← hF, ← hF] at hE
  refine le_trans (strictMono_normalCDF.monotone ?_) hE
  have hx : x ≤ normalQuantile (cdf ν s₁) := by
    rw [← normalQuantile_normalCDF x]
    exact monotoneOn_normalQuantile (normalCDF_mem_Ioo x) ⟨hpos₁, hF₁⟩ h₁
  have hy : y ≤ normalQuantile (cdf ν s₂) := by
    rw [← normalQuantile_normalCDF y]
    exact monotoneOn_normalQuantile (normalCDF_mem_Ioo y) ⟨hpos₂, hF₂⟩ h₂
  have : 0 ≤ 1 - a := hb0.le
  nlinarith

end B0142
