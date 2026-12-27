module

public import B0172.Stability.CellDifferenceBounds
public import B0172.OrnsteinUhlenbeck.SpectralGap

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n : ℕ}

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

theorem linearGrowth_indicator_mul_inner (i j : Fin 3) :
    LinearGrowth (fun z : EuclideanSpace ℝ (Fin n) ↦
      (propellerCell u v i).indicator 1 z * ⟪cellNormal u v i j, z⟫) := by
  refine ⟨(measurable_one.indicator (measurableSet_propellerCell u v i)).mul
    (Continuous.measurable (by fun_prop)), 1, fun z ↦ ?_⟩
  have h1 : |(propellerCell u v i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z| ≤ 1 := by
    by_cases hz : z ∈ propellerCell u v i <;> simp [hz]
  have h2 : |⟪cellNormal u v i j, z⟫| ≤ ‖z‖ := by
    have := abs_real_inner_le_norm (cellNormal u v i j) z
    by_cases hij : i = j
    · subst hij
      simp [cellNormal]
    · rwa [norm_cellNormal hu hv huv hij, one_mul] at this
  rw [abs_mul]
  have := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  linarith [norm_nonneg z]

theorem inner_cellNormal_eq_of_plane (i j : Fin 3) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪cellNormal u v i j, x⟫ = ⟪cellNormal u v i j, ⟪u, x⟫ • u + ⟪v, x⟫ • v⟫ := by
  rw [cellNormal, real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left,
    inner_propellerPoint_eq_of_plane hu hv huv i x, inner_propellerPoint_eq_of_plane hu hv huv j x]

theorem indicator_mul_inner_shift {i j : Fin 3} {ρ s : ℝ} (hs : 0 < s)
    (x g : EuclideanSpace ℝ (Fin n)) :
    (propellerCell u v i).indicator 1 (ρ • x + s • g) * ⟪cellNormal u v i j, ρ • x + s • g⟫ =
      s * ((propellerCell u v i).indicator 1 (g + (ρ / s) • (⟪u, x⟫ • u + ⟪v, x⟫ • v)) *
        ⟪cellNormal u v i j, g + (ρ / s) • (⟪u, x⟫ • u + ⟪v, x⟫ • v)⟫) := by
  have hsne := hs.ne'
  have key : ∀ a : ℕ, ⟪propellerPoint u v a, ρ • x + s • g⟫ =
      s * ⟪propellerPoint u v a, g + (ρ / s) • (⟪u, x⟫ • u + ⟪v, x⟫ • v)⟫ := by
    intro a
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, inner_propellerPoint_eq_of_plane hu hv huv a x]
    field_simp
    ring
  have keyN : ⟪cellNormal u v i j, ρ • x + s • g⟫ =
      s * ⟪cellNormal u v i j, g + (ρ / s) • (⟪u, x⟫ • u + ⟪v, x⟫ • v)⟫ := by
    rw [inner_cellNormal (u := u) (v := v), inner_cellNormal (u := u) (v := v), key, key]
    ring
  have hmem : ρ • x + s • g ∈ propellerCell u v i ↔
      g + (ρ / s) • (⟪u, x⟫ • u + ⟪v, x⟫ • v) ∈ propellerCell u v i := by
    rw [mem_propellerCell, mem_propellerCell]
    simp only [key]
    exact forall_congr' fun l ↦ mul_le_mul_iff_of_pos_left hs
  rw [keyN]
  by_cases hz : g + (ρ / s) • (⟪u, x⟫ • u + ⟪v, x⟫ • v) ∈ propellerCell u v i
  · rw [indicator_of_mem hz, indicator_of_mem (hmem.2 hz)]
    simp only [Pi.one_apply]
    ring
  · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' ↦ hz (hmem.1 h'))]
    ring

theorem integral_indicator_mul_inner_cellNormal {i j : Fin 3} (hij : i ≠ j) :
    ∫ g, (propellerCell u v i).indicator 1 g * ⟪cellNormal u v i j, g⟫
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 3 * phi 0 / 4 := by
  have hm := measurableSet_propellerCell u v i
  have e : (fun g : EuclideanSpace ℝ (Fin n) ↦
      (propellerCell u v i).indicator 1 g * ⟪cellNormal u v i j, g⟫) =
      (propellerCell u v i).indicator fun g ↦ ⟪cellNormal u v i j, g⟫ := by
    funext g
    by_cases hg : g ∈ propellerCell u v i <;> simp [hg]
  rw [e, integral_indicator hm, ← inner_moment, moment_propellerCell hu hv huv,
    real_inner_smul_right, inner_cellNormal_self hu hv huv hij]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination (phi 0 / 4) * h3

end Orthonormal

theorem integral_inner_affine_sq {N : EuclideanSpace ℝ (Fin n)} (hN : ‖N‖ = 1) (ρ s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ g, ⟪N, ρ • x + s • g⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (ρ * ⟪N, x⟫) ^ 2 + s ^ 2 := by
  have e : (fun g : EuclideanSpace ℝ (Fin n) ↦ ⟪N, ρ • x + s • g⟫ ^ 2) = fun g ↦
      (ρ * ⟪N, x⟫) ^ 2 + 2 * (ρ * ⟪N, x⟫) * s * ⟪N, g⟫ + s ^ 2 * (⟪N, g⟫ * ⟪N, g⟫) := by
    funext g
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have j1 : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ 2 * (ρ * ⟪N, x⟫) * s * ⟪N, g⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (integrable_inner_stdGaussian N).const_mul _
  have j0 : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      (ρ * ⟪N, x⟫) ^ 2 + 2 * (ρ * ⟪N, x⟫) * s * ⟪N, g⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := (integrable_const _).add j1
  have j2 : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ s ^ 2 * (⟪N, g⟫ * ⟪N, g⟫))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ((linearGrowth_inner N).integrable_mul (linearGrowth_inner N)).const_mul _
  rw [e, integral_add j0 j2, integral_add (integrable_const _) j1, integral_const,
    integral_const_mul, integral_const_mul, integral_inner_stdGaussian,
    integral_inner_mul_inner_stdGaussian, real_inner_self_eq_norm_sq, hN]
  simp

theorem local_comparison_inequality {τ s q E φ : ℝ} (hτ : 0 ≤ τ) (hτq : τ ≤ q) (hq1 : q ≤ 1)
    (hs3 : 3 / 4 ≤ s) (hs1 : s ≤ 1) (hs34 : 3 / 4 ≤ s ^ 2) (hφ : 0 ≤ φ)
    (hE : 3 * φ / 4 - 3 * q ≤ E) :
    τ * (3 * φ / 2 - 24 * q) ≤ 2 * τ / s ^ 2 * (s * E) - (2 * τ / s ^ 2) ^ 2 * (τ ^ 2 + s ^ 2) := by
  have hs : 0 < s := by linarith
  have hsne := hs.ne'
  have hq0 : 0 ≤ q := hτ.trans hτq
  have hk2 : 2 * τ / s ^ 2 * (s * E) = 2 * τ / s * E := by
    field_simp
  rw [hk2]
  have hA : τ * (3 * φ / 2) - 8 * τ * q ≤ 2 * τ / s * E := by
    have hw1 : 2 * τ ≤ 2 * τ / s := by
      rw [le_div_iff₀ hs]
      exact mul_le_of_le_one_right (by linarith) hs1
    have hw2 : 2 * τ / s ≤ 8 / 3 * τ := by
      rw [div_le_iff₀ hs]
      have := mul_le_mul_of_nonneg_left hs3 (show 0 ≤ 8 / 3 * τ by linarith)
      linarith
    have hpos : 0 ≤ 2 * τ / s := div_nonneg (by linarith) hs.le
    have e1 := mul_le_mul_of_nonneg_left hE hpos
    have e2 := mul_le_mul_of_nonneg_right hw1 (show 0 ≤ 3 * φ / 4 by positivity)
    have e3 := mul_le_mul_of_nonneg_right hw2 (show 0 ≤ 3 * q by linarith)
    linarith
  have hB : (2 * τ / s ^ 2) ^ 2 * (τ ^ 2 + s ^ 2) ≤ 15 * τ * q := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hτ1 : τ ≤ 1 := hτq.trans hq1
    have hs4 : 9 / 16 ≤ (s ^ 2) ^ 2 := by nlinarith
    have hss : s ^ 2 ≤ 1 := by nlinarith
    have hττ : τ ^ 2 ≤ 1 := by nlinarith
    have a1 : τ ^ 2 + s ^ 2 ≤ 2 := by linarith
    have a2 : (2 * τ) ^ 2 * (τ ^ 2 + s ^ 2) ≤ (2 * τ) ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left a1 (sq_nonneg _)
    have a3 : τ * τ ≤ τ * q := mul_le_mul_of_nonneg_left hτq hτ
    have a4 : 15 * τ * q * (9 / 16) ≤ 15 * τ * q * (s ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hs4 (by positivity)
    linarith [mul_nonneg hτ hq0]
  linarith [mul_nonneg hτ hq0]

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

theorem integral_indicator_mul_inner_comp_add_ge {i j : Fin 3} (hij : i ≠ j)
    {h : EuclideanSpace ℝ (Fin n)} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hh : ‖h‖ ≤ 4 / 3 * q) :
    3 * phi 0 / 4 - 3 * q ≤ ∫ g, (propellerCell u v i).indicator 1 (g + h) *
      ⟪cellNormal u v i j, g + h⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hN : ‖cellNormal u v i j‖ = 1 := norm_cellNormal hu hv huv hij
  have hf := linearGrowth_indicator_mul_inner hu hv huv i j
  set f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun g ↦ (propellerCell u v i).indicator 1 g * ⟪cellNormal u v i j, g⟫ with hf_def
  show 3 * phi 0 / 4 - 3 * q ≤ ∫ g, f (g + h) ∂stdGaussian (EuclideanSpace ℝ (Fin n))
  rw [integral_comp_add_stdGaussian h f]
  have hf0 : ∀ g, 0 ≤ f g := fun g ↦ by
    by_cases hg : g ∈ propellerCell u v i
    · simp only [hf_def, indicator_of_mem hg, Pi.one_apply, one_mul]
      exact inner_cellNormal_nonneg (u := u) (v := v) hg
    · simp only [hf_def, indicator_of_notMem hg, zero_mul, le_refl]
  have hfle : ∀ g, f g ≤ ‖g‖ := fun g ↦ by
    by_cases hg : g ∈ propellerCell u v i
    · simp only [hf_def, indicator_of_mem hg, Pi.one_apply, one_mul]
      exact (real_inner_le_norm _ g).trans (by rw [hN, one_mul])
    · simp only [hf_def, indicator_of_notMem hg, zero_mul]
      exact norm_nonneg g
  have hlinh : LinearGrowth (fun g : EuclideanSpace ℝ (Fin n) ↦ 1 + ⟪h, g⟫ - ‖h‖ ^ 2 / 2) :=
    ((linearGrowth_const 1).add (linearGrowth_inner h)).sub (linearGrowth_const _)
  have hint1 : Integrable (fun g ↦ f g * (1 + ⟪h, g⟫ - ‖h‖ ^ 2 / 2))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := hf.integrable_mul hlinh
  have hint2 : Integrable (fun g ↦ f g * exp (⟪h, g⟫ - ‖h‖ ^ 2 / 2))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine ((integrable_mul_exp_norm (n := n) 1 ‖h‖)).mono'
      (hf.1.mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 g), abs_of_pos (exp_pos _), pow_one]
    have e1 : exp (⟪h, g⟫ - ‖h‖ ^ 2 / 2) ≤ exp (‖h‖ * ‖g‖) :=
      exp_le_exp.2 (by linarith [real_inner_le_norm h g, sq_nonneg ‖h‖])
    exact mul_le_mul (by linarith [hfle g]) e1 (exp_pos _).le (by positivity)
  have hCM : ∫ g, f g * (1 + ⟪h, g⟫ - ‖h‖ ^ 2 / 2) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ g, f g * exp (⟪h, g⟫ - ‖h‖ ^ 2 / 2) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_mono hint1 hint2 fun g ↦ mul_le_mul_of_nonneg_left
      (by linarith [add_one_le_exp (⟪h, g⟫ - ‖h‖ ^ 2 / 2)]) (hf0 g)
  have hEf : ∫ g, f g ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 3 * phi 0 / 4 :=
    integral_indicator_mul_inner_cellNormal hu hv huv hij
  have hff : Integrable (fun g ↦ f g ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (hf.integrable_mul hf).congr (ae_of_all _ fun g ↦ by simp only [sq])
  have hhh : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ⟪h, g⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ((linearGrowth_inner h).integrable_mul (linearGrowth_inner h)).congr
      (ae_of_all _ fun g ↦ by simp only [sq])
  have hfh : Integrable (fun g ↦ f g * ⟪h, g⟫) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    hf.integrable_mul (linearGrowth_inner h)
  have hf2 : ∫ g, f g ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ 1 := by
    have hNN : ∫ g, ⟪cellNormal u v i j, g⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 1 := by
      simp_rw [sq]
      rw [integral_inner_mul_inner_stdGaussian, real_inner_self_eq_norm_sq, hN]
      norm_num
    rw [← hNN]
    have hNi : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ⟪cellNormal u v i j, g⟫ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      ((linearGrowth_inner (cellNormal u v i j)).integrable_mul
        (linearGrowth_inner (cellNormal u v i j))).congr (ae_of_all _ fun g ↦ by simp only [sq])
    refine integral_mono hff hNi fun g ↦ ?_
    by_cases hg : g ∈ propellerCell u v i
    · simp only [hf_def, indicator_of_mem hg, Pi.one_apply, one_mul, le_refl]
    · simp only [hf_def, indicator_of_notMem hg, zero_mul]
      nlinarith [sq_nonneg ⟪cellNormal u v i j, g⟫]
  have hh2' : ∫ g, ⟪h, g⟫ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = ‖h‖ ^ 2 := by
    simp_rw [sq]
    rw [integral_inner_mul_inner_stdGaussian, real_inner_self_eq_norm_sq, sq]
  have hcs : (∫ g, f g * ⟪h, g⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ 2 ≤ ‖h‖ ^ 2 := by
    have hc := sq_integral_mul_le hff hhh hfh
    rw [hh2'] at hc
    calc _ ≤ _ := hc
      _ ≤ 1 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
      _ = ‖h‖ ^ 2 := one_mul _
  have hI : -‖h‖ ≤ ∫ g, f g * ⟪h, g⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    (abs_le_of_sq_le_sq' hcs (norm_nonneg h)).1
  have hsplit : ∫ g, f g * (1 + ⟪h, g⟫ - ‖h‖ ^ 2 / 2) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (1 - ‖h‖ ^ 2 / 2) * (3 * phi 0 / 4) +
        ∫ g, f g * ⟪h, g⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    have e : (fun g ↦ f g * (1 + ⟪h, g⟫ - ‖h‖ ^ 2 / 2)) =
        fun g ↦ (1 - ‖h‖ ^ 2 / 2) * f g + f g * ⟪h, g⟫ := by
      funext g
      ring
    rw [e, integral_add (hf.integrable.const_mul _) hfh, integral_const_mul, hEf]
  have hφ := phi_pos 0
  have hφ2 := phi_zero_le_half
  have hh0 := norm_nonneg h
  have hqq : q ^ 2 ≤ q := by rw [sq]; exact mul_le_of_le_one_left hq0 hq1
  have hhq : ‖h‖ ^ 2 ≤ 16 / 9 * q := by
    have := pow_le_pow_left₀ hh0 hh 2
    rw [mul_pow] at this
    linarith
  have p1 := mul_le_mul_of_nonneg_right hhq hφ.le
  have p2 := mul_le_mul_of_nonneg_left hφ2 hq0
  linarith

theorem integral_cellDifference_ge {i j : Fin 3} (ρ s k : ℝ) (hk : 0 ≤ k)
    (x : EuclideanSpace ℝ (Fin n)) :
    k * ∫ g, (propellerCell u v i).indicator 1 (ρ • x + s • g) *
        ⟪cellNormal u v i j, ρ • x + s • g⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
      k ^ 2 * ∫ g, ⟪cellNormal u v i j, ρ • x + s • g⟫ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      ∫ g, (propellerCell u v i).indicator 1 (ρ • x + s • g) *
        (1 - exp (-k * ⟪cellNormal u v i j, ρ • x + s • g⟫))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hf := linearGrowth_indicator_mul_inner hu hv huv i j
  have hfz := integrable_comp_affine hf ρ s x
  have hlin := (linearGrowth_inner (cellNormal u v i j)).comp_affine ρ s x
  have hsq : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      ⟪cellNormal u v i j, ρ • x + s • g⟫ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (hlin.integrable_mul hlin).congr (ae_of_all _ fun g ↦ by simp only [sq])
  have hmeasF : Measurable fun g : EuclideanSpace ℝ (Fin n) ↦
      (propellerCell u v i).indicator 1 (ρ • x + s • g) *
        (1 - exp (-k * ⟪cellNormal u v i j, ρ • x + s • g⟫)) := by
    have hm1 : Measurable fun g : EuclideanSpace ℝ (Fin n) ↦
        (propellerCell u v i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) (ρ • x + s • g) :=
      (measurable_one.indicator (measurableSet_propellerCell u v i)).comp (by fun_prop)
    exact hm1.mul (Continuous.measurable (by fun_prop))
  have hFint : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      (propellerCell u v i).indicator 1 (ρ • x + s • g) *
        (1 - exp (-k * ⟪cellNormal u v i j, ρ • x + s • g⟫)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine (integrable_const (1 : ℝ)).mono' hmeasF.aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (indicator_propellerCell_mul_le_one (u := u) (v := v) j _ hk _).1
  have hpt : ∀ g : EuclideanSpace ℝ (Fin n),
      k * ((propellerCell u v i).indicator 1 (ρ • x + s • g) *
        ⟪cellNormal u v i j, ρ • x + s • g⟫) - k ^ 2 * ⟪cellNormal u v i j, ρ • x + s • g⟫ ^ 2 ≤
      (propellerCell u v i).indicator 1 (ρ • x + s • g) *
        (1 - exp (-k * ⟪cellNormal u v i j, ρ • x + s • g⟫)) := by
    intro g
    by_cases hz : ρ • x + s • g ∈ propellerCell u v i
    · rw [indicator_of_mem hz, Pi.one_apply, one_mul, one_mul]
      have h0 := inner_cellNormal_nonneg (u := u) (v := v) (j := j) hz
      have ha := sub_sq_le_one_sub_exp_neg (mul_nonneg hk h0)
      rw [neg_mul]
      calc k * ⟪cellNormal u v i j, ρ • x + s • g⟫ -
            k ^ 2 * ⟪cellNormal u v i j, ρ • x + s • g⟫ ^ 2 =
          k * ⟪cellNormal u v i j, ρ • x + s • g⟫ -
            (k * ⟪cellNormal u v i j, ρ • x + s • g⟫) ^ 2 := by ring
        _ ≤ _ := ha
    · rw [indicator_of_notMem hz, zero_mul, mul_zero, zero_mul, zero_sub, neg_nonpos]
      positivity
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hfz.const_mul k)
    (hsq.const_mul _)]
  exact integral_mono ((hfz.const_mul k).sub (hsq.const_mul _)) hFint hpt

theorem ornsteinUhlenbeck_propellerCell_sub_ge_local {i j : Fin 3} (hij : i ≠ j) {ρ R : ℝ}
    (hρ : |ρ| ≤ 1 / 2) (hR : 0 ≤ R) (hρR : |ρ| * R ≤ 1) (x : EuclideanSpace ℝ (Fin n))
    (hx : planeNormSq u v x ≤ R ^ 2) (hτ : 0 ≤ ρ * ⟪cellNormal u v i j, x⟫) :
    ρ * ⟪cellNormal u v i j, x⟫ * (3 * phi 0 / 2 - 24 * (|ρ| * R)) ≤
      ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
        ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x := by
  obtain ⟨hρl, hρu⟩ := abs_le.1 hρ
  have hρ' : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hρ2 : ρ ^ 2 ≤ 1 / 4 := by nlinarith
  rw [ornsteinUhlenbeck_propellerCell_sub hu hv huv hij hρ' x]
  have h1 : 0 < 1 - ρ ^ 2 := by linarith
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 h1
  have hs2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  have hs34 : 3 / 4 ≤ √(1 - ρ ^ 2) ^ 2 := by rw [hs2]; linarith
  have hs1 : √(1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith [sq_nonneg ρ])
  have hs3 : 3 / 4 ≤ √(1 - ρ ^ 2) := by nlinarith
  have hN : ‖cellNormal u v i j‖ = 1 := norm_cellNormal hu hv huv hij
  have hY := planeNormSq_eq (u := u) (v := v) hij x
  have hNxR : |⟪cellNormal u v i j, x⟫| ≤ R := by
    rw [← sq_le_sq₀ (abs_nonneg _) hR, sq_abs]
    have := sq_nonneg ⟪propellerPoint u v i + propellerPoint u v j, x⟫
    linarith
  have hτR : ρ * ⟪cellNormal u v i j, x⟫ ≤ |ρ| * R :=
    calc ρ * ⟪cellNormal u v i j, x⟫ ≤ |ρ * ⟪cellNormal u v i j, x⟫| := le_abs_self _
      _ = |ρ| * |⟪cellNormal u v i j, x⟫| := abs_mul _ _
      _ ≤ |ρ| * R := mul_le_mul_of_nonneg_left hNxR (abs_nonneg ρ)
  have hk0 : 0 ≤ 2 * ρ * ⟪cellNormal u v i j, x⟫ / (1 - ρ ^ 2) :=
    div_nonneg (by linarith) h1.le
  have hD := integral_cellDifference_ge hu hv huv (i := i) (j := j) ρ (√(1 - ρ ^ 2))
    (2 * ρ * ⟪cellNormal u v i j, x⟫ / (1 - ρ ^ 2)) hk0 x
  refine le_trans ?_ hD
  have hshift : ∫ g, (propellerCell u v i).indicator 1 (ρ • x + √(1 - ρ ^ 2) • g) *
      ⟪cellNormal u v i j, ρ • x + √(1 - ρ ^ 2) • g⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      √(1 - ρ ^ 2) * ∫ g, (propellerCell u v i).indicator 1
        (g + (ρ / √(1 - ρ ^ 2)) • (⟪u, x⟫ • u + ⟪v, x⟫ • v)) *
        ⟪cellNormal u v i j, g + (ρ / √(1 - ρ ^ 2)) • (⟪u, x⟫ • u + ⟪v, x⟫ • v)⟫
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simp_rw [indicator_mul_inner_shift hu hv huv hs x]
    rw [integral_const_mul]
  have hhR : ‖(ρ / √(1 - ρ ^ 2)) • (⟪u, x⟫ • u + ⟪v, x⟫ • v)‖ ≤ 4 / 3 * (|ρ| * R) := by
    have hq : 0 ≤ 4 / 3 * (|ρ| * R) := mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg ρ) hR)
    rw [← sq_le_sq₀ (norm_nonneg _) hq, norm_smul, mul_pow, norm_sq_smul_add_smul hu hv huv,
      Real.norm_eq_abs, sq_abs, ← planeNormSq]
    have hw : (ρ / √(1 - ρ ^ 2)) ^ 2 ≤ 16 / 9 * ρ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hs34 (sq_nonneg ρ)
      linarith [sq_nonneg ρ]
    calc (ρ / √(1 - ρ ^ 2)) ^ 2 * planeNormSq u v x ≤ 16 / 9 * ρ ^ 2 * R ^ 2 :=
          mul_le_mul hw hx (planeNormSq_nonneg u v x) (by positivity)
      _ = (4 / 3 * (|ρ| * R)) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
  have hA := integral_indicator_mul_inner_comp_add_ge hu hv huv hij (j := j)
    (mul_nonneg (abs_nonneg ρ) hR) hρR hhR
  rw [hshift, integral_inner_affine_sq hN ρ (√(1 - ρ ^ 2)) x]
  have hk : 2 * ρ * ⟪cellNormal u v i j, x⟫ / (1 - ρ ^ 2) =
      2 * (ρ * ⟪cellNormal u v i j, x⟫) / √(1 - ρ ^ 2) ^ 2 := by
    rw [hs2]
    ring
  rw [hk]
  exact local_comparison_inequality hτ hτR hρR hs3 hs1 hs34 (phi_pos 0).le hA

end Orthonormal

end B0172
