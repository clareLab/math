module

public import B0172.Stability.CellDifference

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem sub_sq_le_one_sub_exp_neg {a : ℝ} (ha : 0 ≤ a) : a - a ^ 2 ≤ 1 - exp (-a) := by
  rcases le_or_gt a 1 with h1 | h1
  · have h := Real.abs_exp_sub_one_sub_id_le (x := -a) (by rw [abs_neg, abs_of_nonneg ha]; exact h1)
    rw [neg_sq] at h
    have := (abs_le.1 h).2
    linarith
  · have : exp (-a) ≤ 1 := exp_le_one_iff.2 (by linarith)
    nlinarith

theorem mul_exp_neg_le_one_sub_exp_neg (a : ℝ) : a * exp (-a) ≤ 1 - exp (-a) := by
  have h := add_one_le_exp a
  have h2 : exp a * exp (-a) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  nlinarith [exp_pos (-a)]

theorem sq_le_of_abs_mul_le {y s τ : ℝ} (hs2 : 3 / 4 ≤ s ^ 2) (h : |y * s| ≤ 1 + |τ|) :
    y ^ 2 ≤ 3 * (1 + τ ^ 2) := by
  have h1 : (y * s) ^ 2 ≤ (1 + |τ|) ^ 2 := by
    rw [← sq_abs (y * s)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : (1 + |τ|) ^ 2 ≤ 2 * (1 + τ ^ 2) := by
    nlinarith [sq_abs τ, sq_nonneg (|τ| - 1)]
  rw [mul_pow] at h1
  nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg y)]

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

omit hu hv huv in
theorem indicator_propellerCell_mul_le_one {i : Fin 3} (j : Fin 3) (k : ℝ) (hk : 0 ≤ k)
    (z : EuclideanSpace ℝ (Fin n)) :
    |(propellerCell u v i).indicator 1 z * (1 - exp (-k * ⟪cellNormal u v i j, z⟫))| ≤ 1 ∧
      0 ≤ (propellerCell u v i).indicator 1 z * (1 - exp (-k * ⟪cellNormal u v i j, z⟫)) := by
  by_cases hz : z ∈ propellerCell u v i
  · rw [indicator_of_mem hz, Pi.one_apply, one_mul]
    have h0 := inner_cellNormal_nonneg (u := u) (v := v) (j := j) hz
    have h1 : exp (-k * ⟪cellNormal u v i j, z⟫) ≤ 1 :=
      exp_le_one_iff.2 (by have := mul_nonneg hk h0; linarith)
    have h2 := exp_pos (-k * ⟪cellNormal u v i j, z⟫)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · rw [indicator_of_notMem hz, zero_mul, abs_zero]
    exact ⟨zero_le_one, le_rfl⟩

theorem ornsteinUhlenbeck_propellerCell_sub_ge {i j : Fin 3} (hij : i ≠ j) {ρ : ℝ}
    (hρ : |ρ| ≤ 1 / 2) (x : EuclideanSpace ℝ (Fin n))
    (hτ : 0 ≤ ρ * ⟪cellNormal u v i j, x⟫) :
    exp (-5) / (4 * π) * (ρ * ⟪cellNormal u v i j, x⟫) *
        exp (-5 * (ρ ^ 2 * planeNormSq u v x)) ≤
      ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x := by
  obtain ⟨hρl, hρu⟩ := abs_le.1 hρ
  have hρ' : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hρ2 : ρ ^ 2 ≤ 1 / 4 := by nlinarith
  rw [ornsteinUhlenbeck_propellerCell_sub hu hv huv hij hρ' x]
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  set s := √(1 - ρ ^ 2) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 h1
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  have hs34 : 3 / 4 ≤ s ^ 2 := by rw [hs2]; linarith
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  set N := cellNormal u v i j with hN_def
  set e := propellerPoint u v i + propellerPoint u v j with he_def
  have hN : ‖N‖ = 1 := norm_cellNormal hu hv huv hij
  have he : ‖e‖ = 1 := norm_propellerPoint_add hu hv huv hij
  have hNe : ⟪N, e⟫ = 0 := inner_cellNormal_add hu hv huv hij
  have hY : planeNormSq u v x = ⟪N, x⟫ ^ 2 + ⟪e, x⟫ ^ 2 := planeNormSq_eq (u := u) (v := v) hij x
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = ρ * ⟪N, x⟫ := ⟨_, rfl⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = ρ * ⟪e, x⟫ := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = ρ ^ 2 * planeNormSq u v x := ⟨_, rfl⟩
  rw [← hτdef] at hτ ⊢
  rw [← hrdef]
  have hr0 : 0 ≤ r := by rw [hrdef]; exact mul_nonneg (sq_nonneg ρ) (planeNormSq_nonneg u v x)
  have hτr : τ ^ 2 ≤ r := by
    rw [hτdef, hrdef, hY, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg ρ)
  have hσr : σ ^ 2 ≤ r := by
    rw [hσdef, hrdef, hY, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg ρ)
  have hk : 2 * ρ * ⟪N, x⟫ / (1 - ρ ^ 2) = 2 * τ / (1 - ρ ^ 2) := by rw [hτdef]; ring
  rw [hk]
  have hzN : ∀ g : EuclideanSpace ℝ (Fin n), ⟪N, ρ • x + s • g⟫ = τ + s * ⟪N, g⟫ := fun g ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hτdef]
  have hze : ∀ g : EuclideanSpace ℝ (Fin n), ⟪e, ρ • x + s • g⟫ = σ + s * ⟪e, g⟫ := fun g ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hσdef]
  set B := {g : EuclideanSpace ℝ (Fin n) | ⟪N, g⟫ ∈ Icc ((1 / 2 - τ) / s) ((1 - τ) / s) ∧
    ⟪e, g⟫ ∈ Icc (-σ / s) ((1 - σ) / s)} with hB_def
  have hBm : MeasurableSet B :=
    ((continuous_const.inner continuous_id).measurable measurableSet_Icc).inter
      ((continuous_const.inner continuous_id).measurable measurableSet_Icc)
  have hk0 : 0 ≤ 2 * τ / (1 - ρ ^ 2) := div_nonneg (by linarith) h1.le
  have hmeasF : Measurable fun g : EuclideanSpace ℝ (Fin n) ↦
      (propellerCell u v i).indicator 1 (ρ • x + s • g) *
        (1 - exp (-(2 * τ / (1 - ρ ^ 2)) * ⟪N, ρ • x + s • g⟫)) := by
    have hm1 : Measurable fun g : EuclideanSpace ℝ (Fin n) ↦
        (propellerCell u v i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (ρ • x + s • g) :=
      (measurable_one.indicator (measurableSet_propellerCell u v i)).comp (by fun_prop)
    exact hm1.mul (Continuous.measurable (by fun_prop))
  have hFint : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      (propellerCell u v i).indicator 1 (ρ • x + s • g) *
        (1 - exp (-(2 * τ / (1 - ρ ^ 2)) * ⟪N, ρ • x + s • g⟫)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine (integrable_const (1 : ℝ)).mono' hmeasF.aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (indicator_propellerCell_mul_le_one (u := u) (v := v) j _ hk0 _).1
  have hpt : ∀ g : EuclideanSpace ℝ (Fin n), (1 - exp (-τ)) * B.indicator 1 g ≤
      (propellerCell u v i).indicator 1 (ρ • x + s • g) *
        (1 - exp (-(2 * τ / (1 - ρ ^ 2)) * ⟪N, ρ • x + s • g⟫)) := by
    intro g
    by_cases hg : g ∈ B
    · rw [indicator_of_mem hg, Pi.one_apply, mul_one]
      obtain ⟨⟨h0a, h0b⟩, ⟨h1a, -⟩⟩ := hg
      rw [div_le_iff₀ hs] at h0a h1a
      have hzN' : 1 / 2 ≤ ⟪N, ρ • x + s • g⟫ := by
        rw [hzN, mul_comm s]
        linarith
      have hze' : 0 ≤ ⟪e, ρ • x + s • g⟫ := by
        rw [hze, mul_comm s]
        linarith
      have hz : ρ • x + s • g ∈ propellerCell u v i :=
        mem_propellerCell_of_nonneg (u := u) (v := v) hij (by linarith) hze'
      rw [indicator_of_mem hz, Pi.one_apply, one_mul]
      have hk2 : 2 * τ ≤ 2 * τ / (1 - ρ ^ 2) := by
        rw [le_div_iff₀ h1]
        have : 0 ≤ 2 * τ * ρ ^ 2 := mul_nonneg (by linarith) (sq_nonneg ρ)
        linarith
      have hm := mul_le_mul_of_nonneg_left hzN' hk0
      have hle : τ ≤ 2 * τ / (1 - ρ ^ 2) * ⟪N, ρ • x + s • g⟫ := by linarith
      have hex : exp (-(2 * τ / (1 - ρ ^ 2)) * ⟪N, ρ • x + s • g⟫) ≤ exp (-τ) :=
        exp_le_exp.2 (by rw [neg_mul]; exact neg_le_neg hle)
      linarith
    · rw [indicator_of_notMem hg, mul_zero]
      exact (indicator_propellerCell_mul_le_one (u := u) (v := v) j _ hk0 _).2
  have hlow : (1 - exp (-τ)) * (stdGaussian (EuclideanSpace ℝ (Fin n))).real B ≤
      ∫ g, (propellerCell u v i).indicator 1 (ρ • x + s • g) *
        (1 - exp (-(2 * τ / (1 - ρ ^ 2)) * ⟪N, ρ • x + s • g⟫))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    rw [← integral_indicator_one hBm, ← integral_const_mul]
    exact integral_mono ((integrable_indicator_iff hBm).2 (integrable_const 1).integrableOn
      |>.const_mul _) hFint hpt
  have hrect := measureReal_orthonormal_rectangle_ge hN he hNe (M := 6 * (1 + r))
    (a₀ := (1 / 2 - τ) / s) (b₀ := (1 - τ) / s) (a₁ := -σ / s) (b₁ := (1 - σ) / s)
    (by rw [div_le_div_iff_of_pos_right hs]; linarith)
    (by rw [div_le_div_iff_of_pos_right hs]; linarith) (fun y₀ y₁ hy₀ hy₁ ↦ by
      obtain ⟨a0, b0⟩ := hy₀
      obtain ⟨a1, b1⟩ := hy₁
      rw [div_le_iff₀ hs] at a0 a1
      rw [le_div_iff₀ hs] at b0 b1
      have e0 : |y₀ * s| ≤ 1 + |τ| := abs_le.2 ⟨by linarith [le_abs_self τ, abs_nonneg τ],
        by linarith [neg_abs_le τ]⟩
      have e1 : |y₁ * s| ≤ 1 + |σ| := abs_le.2 ⟨by linarith [le_abs_self σ, abs_nonneg σ],
        by linarith [neg_abs_le σ]⟩
      have f0 := sq_le_of_abs_mul_le hs34 e0
      have f1 := sq_le_of_abs_mul_le hs34 e1
      linarith)
  have hwidth : (1 - τ) / s - (1 / 2 - τ) / s = 1 / (2 * s) := by
    field_simp [hs.ne']
    ring
  have hwidth' : (1 - σ) / s - -σ / s = 1 / s := by
    field_simp [hs.ne']
    ring
  rw [hwidth, hwidth'] at hrect
  have hprod : 1 / 2 ≤ 1 / (2 * s) * (1 / s) := by
    rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
    have : s * s ≤ 1 := (mul_le_of_le_one_left hs.le hs1).trans hs1
    linarith
  have hexp1 : τ * exp (-((1 + r) / 2)) ≤ 1 - exp (-τ) := by
    refine le_trans ?_ (mul_exp_neg_le_one_sub_exp_neg τ)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hτ
    linarith [sq_nonneg (τ - 1)]
  have hB0 : (2 * π)⁻¹ * exp (-(6 * (1 + r)) / 2) * (1 / 2) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real B :=
    le_trans (mul_le_mul_of_nonneg_left hprod (by positivity)) hrect
  have hcomb : exp (-5) / (4 * π) * τ * exp (-5 * r) ≤
      (τ * exp (-((1 + r) / 2))) * ((2 * π)⁻¹ * exp (-(6 * (1 + r)) / 2) * (1 / 2)) := by
    have hle : exp (-5) * exp (-5 * r) ≤ exp (-((1 + r) / 2)) * exp (-(6 * (1 + r)) / 2) := by
      rw [← exp_add, ← exp_add]
      exact exp_le_exp.2 (by linarith)
    have hc : 0 ≤ τ * (4 * π)⁻¹ := mul_nonneg hτ (by positivity)
    calc exp (-5) / (4 * π) * τ * exp (-5 * r) = τ * (4 * π)⁻¹ * (exp (-5) * exp (-5 * r)) := by
          ring
      _ ≤ τ * (4 * π)⁻¹ * (exp (-((1 + r) / 2)) * exp (-(6 * (1 + r)) / 2)) :=
          mul_le_mul_of_nonneg_left hle hc
      _ = (τ * exp (-((1 + r) / 2))) * ((2 * π)⁻¹ * exp (-(6 * (1 + r)) / 2) * (1 / 2)) := by
          ring
  have hpos : 0 ≤ 1 - exp (-τ) :=
    le_trans (mul_nonneg hτ (exp_pos (-τ)).le) (mul_exp_neg_le_one_sub_exp_neg τ)
  calc exp (-5) / (4 * π) * τ * exp (-5 * r)
      ≤ (τ * exp (-((1 + r) / 2))) * ((2 * π)⁻¹ * exp (-(6 * (1 + r)) / 2) * (1 / 2)) := hcomb
    _ ≤ (1 - exp (-τ)) * (stdGaussian (EuclideanSpace ℝ (Fin n))).real B :=
        mul_le_mul hexp1 hB0 (by positivity) hpos
    _ ≤ _ := hlow

end Orthonormal

end B0172
