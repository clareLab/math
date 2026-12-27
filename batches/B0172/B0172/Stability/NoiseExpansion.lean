module

public import B0172.OrnsteinUhlenbeck.FirstChaos
public import B0172.OrnsteinUhlenbeck.SpectralGap
public import B0172.Gaussian.ThreePoints
public import B0172.Kernel.Comparison
public import B0172.Stability.Rearrangement

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem integral_comp_neg_of_measurable {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) :
    ∫ x, f (-x) ∂γ = ∫ x, f x ∂γ := by
  conv_rhs => rw [← stdGaussian_map_neg]
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem LinearGrowth.comp_neg {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LinearGrowth g) :
    LinearGrowth (fun y ↦ g (-y)) := by
  have h := hg.comp_affine 0 (-1) (0 : EuclideanSpace ℝ (Fin n))
  simpa using h

theorem ornsteinUhlenbeck_neg_eq {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck (-s) g x = ornsteinUhlenbeck s (fun y ↦ g (-y)) x := by
  unfold ornsteinUhlenbeck
  beta_reduce
  rw [← integral_comp_neg_of_measurable (f := fun y ↦ g ((-s) • x + √(1 - (-s) ^ 2) • y))
    (hg.comp (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [neg_sq, neg_smul, smul_neg, neg_add]

theorem ornsteinUhlenbeck_comp_neg {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck s (fun y ↦ g (-y)) x = ornsteinUhlenbeck s g (-x) := by
  unfold ornsteinUhlenbeck
  beta_reduce
  rw [← integral_comp_neg_of_measurable (f := fun y ↦ g (-(s • x + √(1 - s ^ 2) • y)))
    (hg.comp (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [smul_neg, neg_add, neg_neg]

theorem abs_integral_mul_ornsteinUhlenbeck_neg_le {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr : LinearGrowth r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |∫ x, r x * ornsteinUhlenbeck (-s) r x ∂γ| ≤ ∫ x, r x * ornsteinUhlenbeck s r x ∂γ := by
  set q := √s with hq
  have hq01 : q ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 hs.2⟩
  have hq' : q ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hq01.1], hq01.2⟩
  have hqq : q * q = s := Real.mul_self_sqrt hs.1
  have hrn := LinearGrowth.comp_neg hr
  have hT := linearGrowth_ornsteinUhlenbeck hr (abs_le.2 hq')
  have hTn := linearGrowth_ornsteinUhlenbeck hrn (abs_le.2 hq')
  have e1 : ∫ x, r x * ornsteinUhlenbeck (-s) r x ∂γ =
      ∫ x, ornsteinUhlenbeck q (fun y ↦ r (-y)) x * ornsteinUhlenbeck q r x ∂γ := by
    simp_rw [ornsteinUhlenbeck_neg_eq hr.1 s]
    rw [← hqq, ← ornsteinUhlenbeck_comp hrn hq01 hq01,
      integral_mul_ornsteinUhlenbeck_comm hr hTn hq']
  have e2 : ∫ x, ornsteinUhlenbeck q (fun y ↦ r (-y)) x ^ 2 ∂γ =
      ∫ x, ornsteinUhlenbeck q r x ^ 2 ∂γ := by
    simp_rw [ornsteinUhlenbeck_comp_neg hr.1 q]
    exact integral_comp_neg_of_measurable ((measurable_ornsteinUhlenbeck hr.1 q).pow_const 2)
  have e3 : ∫ x, r x * ornsteinUhlenbeck s r x ∂γ = ∫ x, ornsteinUhlenbeck q r x ^ 2 ∂γ := by
    rw [← hqq]
    exact integral_mul_ornsteinUhlenbeck_eq_integral_sq hr hq01
  have hcs := sq_integral_mul_le (μ := γ) (hTn.integrable_mul hTn |>.congr
    (ae_of_all _ fun x ↦ by simp [sq])) (hT.integrable_mul hT |>.congr
    (ae_of_all _ fun x ↦ by simp [sq])) (hTn.integrable_mul hT)
  rw [e2] at hcs
  rw [e1, e3]
  have h0 : 0 ≤ ∫ x, ornsteinUhlenbeck q r x ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : (∫ x, ornsteinUhlenbeck q (fun y ↦ r (-y)) x * ornsteinUhlenbeck q r x ∂γ) ^ 2 ≤
      (∫ x, ornsteinUhlenbeck q r x ^ 2 ∂γ) ^ 2 := by
    rw [sq (∫ x, ornsteinUhlenbeck q r x ^ 2 ∂γ)]
    exact hcs
  rw [← sq_le_sq₀ (abs_nonneg _) h0, sq_abs]
  exact h1

theorem integral_indicator_one_eq (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) :
    ∫ x, A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ∂γ = (γ).real A := by
  rw [integral_indicator hA]
  simp

theorem integral_indicator_one_sq (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) :
    ∫ x, A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ^ 2 ∂γ = (γ).real A := by
  have e : (fun x ↦ A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ^ 2) =
      A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [e, integral_indicator_one_eq A hA]

theorem abs_cell_term_le (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) :
    |∫ x, A.indicator 1 x * ornsteinUhlenbeck ρ (A.indicator 1) x ∂γ - (γ).real A ^ 2 -
        ρ * ‖moment A‖ ^ 2| ≤ ρ ^ 2 * (γ).real A := by
  have hh := linearGrowth_indicator (n := n) hA
  have ha := integral_indicator_one_eq A hA
  have hw := integral_indicator_smul_id (n := n) hA
  have hsq := integral_indicator_one_sq A hA
  rcases le_total 0 ρ with h0 | h0
  · have h := integral_mul_ornsteinUhlenbeck_sub_mem_Icc hh ⟨h0, (abs_le.1 hρ).2⟩
    rw [ha, hw, hsq] at h
    exact abs_le.2 ⟨by nlinarith [h.1, measureReal_nonneg (μ := γ) (s := A)], h.2⟩
  · have hs : -ρ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [(abs_le.1 hρ).1]⟩
    have hρ' : ρ ∈ Icc (-1 : ℝ) 1 := abs_le.1 hρ
    have hr : LinearGrowth (fun x ↦ A.indicator 1 x - (γ).real A - ⟪moment A, x⟫) :=
      (hh.sub (linearGrowth_const _)).sub (linearGrowth_inner _)
    have e1 := integral_mul_ornsteinUhlenbeck_eq_add hh ha hw hρ'
    have e2 := integral_mul_ornsteinUhlenbeck_eq_add hh ha hw
      (show -ρ ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hs.2], hs.2⟩)
    have h2 := integral_mul_ornsteinUhlenbeck_sub_mem_Icc hh hs
    rw [ha, hw, hsq] at h2
    have h3 := abs_integral_mul_ornsteinUhlenbeck_neg_le hr hs
    rw [neg_neg] at h3
    have h4 : ∫ x, (A.indicator 1 x - (γ).real A - ⟪moment A, x⟫) *
        ornsteinUhlenbeck (-ρ) (fun y ↦ A.indicator 1 y - (γ).real A - ⟪moment A, y⟫) x ∂γ ≤
          ρ ^ 2 * (γ).real A := by
      have := h2.2
      rw [e2] at this
      have e3 : (-ρ) ^ 2 = ρ ^ 2 := neg_sq ρ
      linarith
    have hc : ∀ a b c : ℝ, a + b + c - a - b = c := fun _ _ _ ↦ by ring
    rw [e1, hc]
    exact h3.trans h4

theorem abs_noiseStabilitySlope_sub_le {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    |noiseStabilitySlope ρ A - ∑ i, ‖moment (A i)‖ ^ 2| ≤ |ρ| := by
  unfold noiseStabilitySlope
  split_ifs with h0
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  have hX := fun i ↦ abs_cell_term_le (A i) (hA.1 i) hρ
  set X : Fin k → ℝ := fun i ↦ ∫ x, (A i).indicator 1 x *
    ornsteinUhlenbeck ρ ((A i).indicator 1) x ∂γ - (γ).real (A i) ^ 2 - ρ * ‖moment (A i)‖ ^ 2
  have e : ρ⁻¹ * ∑ i, (∫ x, (A i).indicator 1 x * ornsteinUhlenbeck ρ ((A i).indicator 1) x ∂γ -
      (γ).real (A i) ^ 2) - ∑ i, ‖moment (A i)‖ ^ 2 = ρ⁻¹ * ∑ i, X i := by
    simp only [X, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  rw [e, abs_mul, abs_inv]
  have hsum' : ∑ i, |X i| ≤ ∑ i, ρ ^ 2 * (γ).real (A i) := Finset.sum_le_sum fun i _ ↦ hX i
  have hsum : |∑ i, X i| ≤ ρ ^ 2 * ∑ i, (γ).real (A i) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hsum'
  rw [sum_measureReal_eq_one hA, mul_one] at hsum
  have hρ0 : 0 < |ρ| := abs_pos.2 h0
  rw [inv_mul_le_iff₀ hρ0]
  calc |∑ i, X i| ≤ ρ ^ 2 := hsum
    _ = |ρ| * |ρ| := by rw [sq, abs_mul_abs_self]

end B0172
