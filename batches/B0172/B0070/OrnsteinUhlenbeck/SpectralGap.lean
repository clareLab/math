module

public import B0070.Gaussian.MehlerIntegrals
public import B0070.OrnsteinUhlenbeck.Semigroup
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

namespace B0070

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ}

theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x, g x ^ 2 ∂μ) * (t * t) + (-2 * ∫ x, f x * g x ∂μ) * t +
      ∫ x, f x ^ 2 ∂μ := by
    intro t
    have e : ∫ x, (f x - t * g x) ^ 2 ∂μ = (∫ x, g x ^ 2 ∂μ) * (t * t) +
        (-2 * ∫ x, f x * g x ∂μ) * t + ∫ x, f x ^ 2 ∂μ := by
      have : (fun x ↦ (f x - t * g x) ^ 2) = fun x ↦ f x ^ 2 + ((-2 * t) * (f x * g x) +
          (t * t) * g x ^ 2) := by
        ext x
        ring
      have h2 : Integrable (fun x ↦ (-2 * t) * (f x * g x) + (t * t) * g x ^ 2) μ :=
        (hfg.const_mul _).add (hg.const_mul _)
      rw [this, integral_add hf h2, integral_add (hfg.const_mul _) (hg.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg fun x ↦ sq_nonneg _
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

theorem integral_norm_sq_stdGaussian :
    ∫ x, ‖x‖ ^ 2 ∂γ[n] = n := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have h : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) = fun x ↦ ∑ i, ⟪b i, x⟫ * ⟪b i, x⟫ := by
    ext x
    rw [← b.sum_sq_inner_right]
    simp [sq]
  rw [h, integral_finsetSum _ fun i _ ↦ ?_]
  · simp_rw [integral_inner_mul_inner_stdGaussian, real_inner_self_eq_norm_sq,
      b.orthonormal.1, one_pow]
    simp
  · exact (memLp_inner_stdGaussian (b i) 2 (by simp)).integrable_mul
      (memLp_inner_stdGaussian (b i) 2 (by simp))

theorem integrable_norm_sq_stdGaussian :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      (γ[n]) :=
  (IsGaussian.memLp_id _ 2 (by simp)).integrable_norm_pow (by simp)

theorem integrable_mehlerKernel {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) {k : EuclideanSpace ℝ (Fin n) → ℝ} (hk : Measurable k)
    {C : ℝ} {m : ℕ} (hb : ∀ z, |k z| ≤ C * (1 + ‖z‖) ^ m) :
    Integrable (fun z ↦ k z * mehlerKernel s x z) (γ[n]) := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  set c0 := ((√(1 - s ^ 2)) ^ n)⁻¹
  have hK : Continuous fun z ↦ mehlerKernel s x z := by unfold mehlerKernel; fun_prop
  refine ((integrable_mul_exp_norm (n := n) m (‖x‖ / (1 - s ^ 2))).const_mul (C * c0)).mono'
    (hk.mul hK.measurable).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mehlerKernel_pos hs x z)]
  have hkz := mehlerKernel_le hs (le_refl ‖x‖) z
  calc |k z| * mehlerKernel s x z ≤ (C * (1 + ‖z‖) ^ m) * (c0 * exp (‖x‖ / (1 - s ^ 2) * ‖z‖)) :=
        mul_le_mul (hb z) hkz (mehlerKernel_pos hs x z).le ((abs_nonneg _).trans (hb z))
    _ = _ := by ring

theorem integral_mehlerKernel_sub_linear_sq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ z, (mehlerKernel s x z - 1 - s * ⟪x, z⟫) ^ 2 ∂γ[n] =
      ((√(1 - s ^ 2) * √(1 + s ^ 2)) ^ n)⁻¹ * exp (s ^ 2 / (1 + s ^ 2) * ‖x‖ ^ 2) -
        1 - s ^ 2 * ‖x‖ ^ 2 := by
  have hK1 : Integrable (fun z ↦ mehlerKernel s x z) (γ[n]) := by
    have := integrable_mehlerKernel hs x (k := fun _ ↦ 1) measurable_const (C := 1) (m := 0)
      (fun z ↦ by simp)
    simpa using this
  have hKl : Integrable (fun z ↦ ⟪x, z⟫ * mehlerKernel s x z)
      (γ[n]) := by
    refine integrable_mehlerKernel hs x (by fun_prop) (C := ‖x‖) (m := 1) fun z ↦ ?_
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [pow_one]
    have := norm_nonneg x
    nlinarith [norm_nonneg z]
  have hl := integrable_inner_stdGaussian (E := EuclideanSpace ℝ (Fin n)) x
  have hl2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪x, z⟫ ^ 2)
      (γ[n]) :=
    (memLp_inner_stdGaussian x 2 (by simp)).integrable_sq
  have hK2 := integrable_mehlerKernel_sq hs x
  have e : (fun z ↦ (mehlerKernel s x z - 1 - s * ⟪x, z⟫) ^ 2) = fun z ↦
      mehlerKernel s x z ^ 2 + ((-2) * mehlerKernel s x z + ((-(2 * s)) * (⟪x, z⟫ *
        mehlerKernel s x z) + (1 + ((2 * s) * ⟪x, z⟫ + s ^ 2 * ⟪x, z⟫ ^ 2)))) := by
    ext z
    ring
  have i5 : Integrable (fun z ↦ (2 * s) * ⟪x, z⟫ + s ^ 2 * ⟪x, z⟫ ^ 2)
      (γ[n]) := (hl.const_mul _).add (hl2.const_mul _)
  have i4 : Integrable (fun z ↦ 1 + ((2 * s) * ⟪x, z⟫ + s ^ 2 * ⟪x, z⟫ ^ 2))
      (γ[n]) := (integrable_const _).add i5
  have i3 : Integrable (fun z ↦ (-(2 * s)) * (⟪x, z⟫ * mehlerKernel s x z) +
      (1 + ((2 * s) * ⟪x, z⟫ + s ^ 2 * ⟪x, z⟫ ^ 2)))
      (γ[n]) := (hKl.const_mul _).add i4
  have i2 : Integrable (fun z ↦ (-2) * mehlerKernel s x z + ((-(2 * s)) * (⟪x, z⟫ *
      mehlerKernel s x z) + (1 + ((2 * s) * ⟪x, z⟫ + s ^ 2 * ⟪x, z⟫ ^ 2))))
      (γ[n]) := (hK1.const_mul _).add i3
  rw [e, integral_add hK2 i2, integral_add (hK1.const_mul _) i3, integral_add (hKl.const_mul _) i4,
    integral_add (integrable_const _) i5, integral_add (hl.const_mul _) (hl2.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_mehlerKernel_sq hs, integral_mehlerKernel hs,
    integral_inner_mul_mehlerKernel hs, integral_inner_stdGaussian, integral_const]
  have : ∫ z, ⟪x, z⟫ ^ 2 ∂γ[n] = ‖x‖ ^ 2 := by
    have := integral_inner_mul_inner_stdGaussian (E := EuclideanSpace ℝ (Fin n)) x x
    simp only [← sq, real_inner_self_eq_norm_sq] at this
    exact this
  rw [this, real_inner_self_eq_norm_sq]
  simp only [probReal_univ, smul_eq_mul]
  ring

theorem integrable_mehlerKernel_sub_linear_sq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ (mehlerKernel s x z - 1 - s * ⟪x, z⟫) ^ 2)
      (γ[n]) := by
  have hK : Continuous fun z ↦ mehlerKernel s x z := by unfold mehlerKernel; fun_prop
  have hK2 := integrable_mehlerKernel_sq hs x
  have hl2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 + s * ⟪x, z⟫) ^ 2)
      (γ[n]) :=
    (linearGrowth_const 1 |>.add ((linearGrowth_inner x).const_mul s)).integrable_mul
      (linearGrowth_const 1 |>.add ((linearGrowth_inner x).const_mul s)) |>.congr
      (ae_of_all _ fun z ↦ by simp [sq])
  refine ((hK2.add hl2).const_mul 2).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (mehlerKernel s x z + 1 + s * ⟪x, z⟫)]

theorem integral_integral_mehlerKernel_sub_linear_sq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∫ x, (∫ z, (mehlerKernel s x z - 1 - s * ⟪x, z⟫) ^ 2
      ∂γ[n]) ∂γ[n] =
      ((1 - s ^ 2) ^ n)⁻¹ - 1 - n * s ^ 2 := by
  have h1 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h2 : 0 < 1 + s ^ 2 := by positivity
  have hβ : s ^ 2 / (1 + s ^ 2) < 1 / 2 := by
    rw [div_lt_iff₀ h2]
    nlinarith [hs.1, hs.2]
  have hE := integrable_exp_mul_sq_norm (n := n) hβ
  simp_rw [integral_mehlerKernel_sub_linear_sq hs]
  have i1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ((√(1 - s ^ 2) * √(1 + s ^ 2)) ^ n)⁻¹ *
      exp (s ^ 2 / (1 + s ^ 2) * ‖x‖ ^ 2) - 1) (γ[n]) :=
    (hE.const_mul _).sub (integrable_const _)
  rw [integral_sub i1 (integrable_norm_sq_stdGaussian.const_mul _),
    integral_sub (hE.const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const, integral_norm_sq_stdGaussian]
  have h3 := integral_exp_inner_add_sq (n := n) hβ 0
  simp only [inner_zero_left, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, exp_zero, mul_one] at h3
  rw [h3]
  have h4 : 1 - 2 * (s ^ 2 / (1 + s ^ 2)) = (1 - s ^ 2) / (1 + s ^ 2) := by
    field_simp
    ring
  have h5 : √(1 - s ^ 2) * √(1 + s ^ 2) * √((1 - s ^ 2) / (1 + s ^ 2)) = 1 - s ^ 2 := by
    rw [← Real.sqrt_mul h1.le, ← Real.sqrt_mul (by positivity)]
    rw [show (1 - s ^ 2) * (1 + s ^ 2) * ((1 - s ^ 2) / (1 + s ^ 2)) = (1 - s ^ 2) ^ 2 by
      field_simp]
    exact Real.sqrt_sq h1.le
  rw [h4, ← inv_pow, ← inv_pow, ← mul_pow, ← mul_inv, h5, inv_pow]
  simp only [probReal_univ, smul_eq_mul, mul_one]
  ring

theorem inv_one_sub_sq_pow_sub_le {s : ℝ} (hn : 2 * n * s ^ 2 ≤ 1) :
    ((1 - s ^ 2) ^ n)⁻¹ - 1 - n * s ^ 2 ≤ 2 * n ^ 2 * s ^ 4 := by
  set y := s ^ 2
  have hy : 0 ≤ y := sq_nonneg s
  have hny : n * y ≤ 1 / 2 := by linarith
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp
  have hy1 : y ≤ 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith
  have hb := one_add_le_pow_of_two_add_nonneg (a := -y) (by linarith) n
  have hpos : 0 < 1 - n * y := by linarith
  have h1 : ((1 - y) ^ n)⁻¹ ≤ (1 - n * y)⁻¹ := by
    apply inv_anti₀ hpos
    rw [← sub_eq_add_neg] at hb
    linarith
  have h2 : (1 - n * y)⁻¹ - 1 - n * y = (n * y) ^ 2 / (1 - n * y) := by
    field_simp
    ring
  have h3 : (n * y) ^ 2 / (1 - n * y) ≤ 2 * (n * y) ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg ((n : ℝ) * y)]
  have : s ^ 4 = y ^ 2 := by simp only [y]; ring
  rw [this]
  nlinarith

theorem integral_ornsteinUhlenbeck_sq_le {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LinearGrowth h) (h0 : ∫ x, h x ∂γ[n] = 0)
    (h1 : ∀ v, ∫ x, ⟪v, x⟫ * h x ∂γ[n] = 0) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hsn : 2 * n * s ^ 2 ≤ 1) :
    ∫ x, ornsteinUhlenbeck s h x ^ 2 ∂γ[n] ≤
      2 * n ^ 2 * s ^ 4 * ∫ x, h x ^ 2 ∂γ[n] := by
  have hh2 : Integrable (fun x ↦ h x ^ 2) (γ[n]) :=
    (hh.integrable_mul hh).congr (ae_of_all _ fun x ↦ by simp [sq])
  have hrep : ∀ x, ornsteinUhlenbeck s h x =
      ∫ z, h z * (mehlerKernel s x z - 1 - s * ⟪x, z⟫) ∂γ[n] := by
    intro x
    have hK := integrable_mehlerKernel hs x hh.1 (C := hh.2.choose) (m := 1)
      (fun z ↦ by simpa using hh.2.choose_spec z)
    have hl : Integrable (fun z ↦ s * (⟪x, z⟫ * h z)) (γ[n]) :=
      ((linearGrowth_inner x).integrable_mul hh).const_mul s
    have e : (fun z ↦ h z * (mehlerKernel s x z - 1 - s * ⟪x, z⟫)) =
        fun z ↦ h z * mehlerKernel s x z - (h z + s * (⟪x, z⟫ * h z)) := by
      ext z
      ring
    have hs2 : Integrable (fun z ↦ h z + s * (⟪x, z⟫ * h z))
        (γ[n]) := hh.integrable.add hl
    rw [e, integral_sub hK hs2, integral_add hh.integrable hl,
      integral_const_mul, h0, h1 x]
    simp only [mul_zero, add_zero, sub_zero]
    exact integral_comp_eq_integral_mul_mehlerKernel hs x h
  have hpt : ∀ x, ornsteinUhlenbeck s h x ^ 2 ≤
      (∫ z, h z ^ 2 ∂γ[n]) *
      ∫ z, (mehlerKernel s x z - 1 - s * ⟪x, z⟫) ^ 2 ∂γ[n] := by
    intro x
    rw [hrep x]
    have hR := integrable_mehlerKernel_sub_linear_sq hs x
    refine sq_integral_mul_le hh2 hR ?_
    have hm : Measurable fun z ↦ mehlerKernel s x z - 1 - s * ⟪x, z⟫ := by
      have : Continuous fun z ↦ mehlerKernel s x z := by unfold mehlerKernel; fun_prop
      exact (this.measurable.sub measurable_const).sub (by fun_prop)
    refine ((hh2.add hR).div_const 2).mono' (hh.1.mul hm).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|h z| - |mehlerKernel s x z - 1 - s * ⟪x, z⟫|), sq_abs (h z),
      sq_abs (mehlerKernel s x z - 1 - s * ⟪x, z⟫)]
  have hT := linearGrowth_ornsteinUhlenbeck hh (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
  have hT2 : Integrable (fun x ↦ ornsteinUhlenbeck s h x ^ 2)
      (γ[n]) :=
    (hT.integrable_mul hT).congr (ae_of_all _ fun x ↦ by simp [sq])
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h2s : 0 < 1 + s ^ 2 := by positivity
  have hβ : s ^ 2 / (1 + s ^ 2) < 1 / 2 := by
    rw [div_lt_iff₀ h2s]
    nlinarith [hs.1, hs.2]
  have hI : Integrable (fun x ↦ ∫ z, (mehlerKernel s x z - 1 - s * ⟪x, z⟫) ^ 2
      ∂γ[n]) (γ[n]) := by
    simp_rw [integral_mehlerKernel_sub_linear_sq hs]
    exact (((integrable_exp_mul_sq_norm (n := n) hβ).const_mul _).sub (integrable_const _)).sub
      (integrable_norm_sq_stdGaussian.const_mul _)
  calc ∫ x, ornsteinUhlenbeck s h x ^ 2 ∂γ[n]
      ≤ ∫ x, (∫ z, h z ^ 2 ∂γ[n]) *
          ∫ z, (mehlerKernel s x z - 1 - s * ⟪x, z⟫) ^ 2 ∂γ[n]
          ∂γ[n] :=
        integral_mono hT2 (hI.const_mul _) hpt
    _ = (∫ z, h z ^ 2 ∂γ[n]) *
          (((1 - s ^ 2) ^ n)⁻¹ - 1 - n * s ^ 2) := by
        rw [integral_const_mul, integral_integral_mehlerKernel_sub_linear_sq hs]
    _ ≤ (∫ z, h z ^ 2 ∂γ[n]) * (2 * n ^ 2 * s ^ 4) :=
        mul_le_mul_of_nonneg_left (inv_one_sub_sq_pow_sub_le hsn)
          (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = _ := by ring

theorem sq_integral_mul_ornsteinUhlenbeck_le {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LinearGrowth h) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[n]) ^ 2 ≤
      (∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[n]) *
        ∫ x, h x * ornsteinUhlenbeck (τ * τ) h x ∂γ[n] := by
  have hT := linearGrowth_ornsteinUhlenbeck hh (abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩)
  rw [ornsteinUhlenbeck_one, integral_mul_ornsteinUhlenbeck_eq_integral_sq hh hτ]
  simp_rw [← sq]
  exact sq_integral_mul_le ((hh.integrable_mul hh).congr (ae_of_all _ fun x ↦ by simp [sq]))
    ((hT.integrable_mul hT).congr (ae_of_all _ fun x ↦ by simp [sq])) (hh.integrable_mul hT)

theorem pow_integral_mul_ornsteinUhlenbeck_le {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LinearGrowth h) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    (∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[n]) ^ (2 ^ k) ≤
      (∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[n]) ^ (2 ^ k - 1) *
        ∫ x, h x * ornsteinUhlenbeck (τ ^ (2 ^ k)) h x ∂γ[n] := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hτk : τ ^ (2 ^ k) ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hτ.1 _, pow_le_one₀ hτ.1 hτ.2⟩
    have h1 := sq_integral_mul_ornsteinUhlenbeck_le hh hτk
    have hχ : ∀ σ ∈ Icc (0 : ℝ) 1,
        0 ≤ ∫ x, h x * ornsteinUhlenbeck σ h x ∂γ[n] :=
      fun σ hσ ↦ integral_mul_ornsteinUhlenbeck_nonneg hh hσ
    have h0 := hχ τ hτ
    have hone := hχ 1 ⟨zero_le_one, le_rfl⟩
    set c := ∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[n]
    set c1 := ∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[n]
    set ck := ∫ x, h x * ornsteinUhlenbeck (τ ^ (2 ^ k)) h x ∂γ[n]
    have hk2 : τ ^ (2 ^ (k + 1)) = τ ^ (2 ^ k) * τ ^ (2 ^ k) := by
      rw [pow_succ, pow_mul, sq]
    rw [hk2]
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e1 : c ^ (2 ^ (k + 1)) = (c ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
    have e2 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [e1, e2, show c1 ^ (2 * (2 ^ k - 1) + 1) = (c1 ^ (2 ^ k - 1)) ^ 2 * c1 by
      rw [pow_succ, pow_mul']]
    have hc0 : 0 ≤ c ^ (2 ^ k) := pow_nonneg h0 _
    calc (c ^ (2 ^ k)) ^ 2 ≤ (c1 ^ (2 ^ k - 1) * ck) ^ 2 := pow_le_pow_left₀ hc0 ih 2
      _ = (c1 ^ (2 ^ k - 1)) ^ 2 * ck ^ 2 := by ring
      _ ≤ (c1 ^ (2 ^ k - 1)) ^ 2 * (c1 * ∫ x, h x *
          ornsteinUhlenbeck (τ ^ (2 ^ k) * τ ^ (2 ^ k)) h x
          ∂γ[n]) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring


theorem integral_mul_ornsteinUhlenbeck_le_of_orthogonal {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LinearGrowth h) (h0 : ∫ x, h x ∂γ[n] = 0)
    (h1 : ∀ v, ∫ x, ⟪v, x⟫ * h x ∂γ[n] = 0) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[n] ≤
      τ ^ 2 * ∫ x, h x ^ 2 ∂γ[n] := by
  have hχ1 : ∫ x, h x * ornsteinUhlenbeck 1 h x ∂γ[n] =
      ∫ x, h x ^ 2 ∂γ[n] := by
    rw [ornsteinUhlenbeck_one]
    simp_rw [sq]
  have hc0 := integral_mul_ornsteinUhlenbeck_nonneg hh hτ
  have hc10 : 0 ≤ ∫ x, h x ^ 2 ∂γ[n] :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hτ.2 with hτ1 | hτ1
  · rw [hτ1, hχ1, one_pow, one_mul]
  set c := ∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[n]
  set c1 := ∫ x, h x ^ 2 ∂γ[n]
  have key : ∀ k : ℕ, 2 * n * τ ^ (2 ^ (k + 1)) ≤ 1 →
      c ^ (2 ^ (k + 1)) ≤ 2 * n ^ 2 * (c1 * τ ^ 2) ^ (2 ^ (k + 1)) := by
    intro k hk
    have hp := pow_integral_mul_ornsteinUhlenbeck_le hh hτ (k + 1)
    rw [hχ1] at hp
    have hs : τ ^ (2 ^ k) ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hτ.1 _, pow_le_one₀ hτ.1 hτ.2⟩
    have hss : τ ^ (2 ^ (k + 1)) = τ ^ (2 ^ k) * τ ^ (2 ^ k) := by rw [pow_succ, pow_mul, sq]
    have hs1 : τ ^ (2 ^ k) ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hs.1], pow_lt_one₀ hτ.1 hτ1 (by positivity)⟩
    have hsq := integral_ornsteinUhlenbeck_sq_le hh h0 h1 hs1 (by rw [sq, ← hss]; exact hk)
    rw [hss, integral_mul_ornsteinUhlenbeck_eq_integral_sq hh hs] at hp
    have hN : c1 ^ (2 ^ (k + 1) - 1) * c1 = c1 ^ (2 ^ (k + 1)) := by
      rw [← pow_succ]
      congr 1
      have := Nat.one_le_two_pow (n := k + 1)
      omega
    have h4 : (τ ^ (2 ^ k)) ^ 4 = (τ ^ 2) ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      rw [pow_succ]
      ring
    calc c ^ (2 ^ (k + 1)) ≤ c1 ^ (2 ^ (k + 1) - 1) * (2 * n ^ 2 * (τ ^ (2 ^ k)) ^ 4 * c1) :=
          hp.trans (mul_le_mul_of_nonneg_left hsq (pow_nonneg hc10 _))
      _ = 2 * n ^ 2 * (c1 ^ (2 ^ (k + 1) - 1) * c1) * (τ ^ (2 ^ k)) ^ 4 := by ring
      _ = 2 * n ^ 2 * (c1 * τ ^ 2) ^ (2 ^ (k + 1)) := by rw [hN, h4, mul_pow]; ring
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * n + 1) by positivity) hτ1
  have hsmall : ∀ k, m ≤ k → 2 * n * τ ^ (2 ^ (k + 1)) ≤ 1 := by
    intro k hk
    have h2 : m ≤ 2 ^ (k + 1) := hk.trans ((Nat.le_succ k).trans (k + 1).lt_two_pow_self.le)
    have h3 := pow_le_pow_of_le_one hτ.1 hτ1.le h2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h5 : 2 * n * τ ^ (2 ^ (k + 1)) ≤ 2 * n * (1 / (2 * n + 1)) :=
      mul_le_mul_of_nonneg_left (h3.trans hm.le) (by positivity)
    have h6 : 2 * (n : ℝ) * (1 / (2 * n + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  have hd0 : 0 ≤ c1 * τ ^ 2 := by positivity
  rcases eq_or_lt_of_le hd0 with hd | hd
  · have hk := key m (hsmall m le_rfl)
    rw [← hd, zero_pow (by positivity), mul_zero] at hk
    have hcpos : 0 < c := by nlinarith
    have := pow_pos hcpos (2 ^ (m + 1))
    linarith
  · set x := c / (c1 * τ ^ 2)
    have hx : 1 < x := by
      rw [lt_div_iff₀ hd]
      linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * n ^ 2 / (x - 1))
    set k := max m K
    have hk := key k (hsmall k (le_max_left _ _))
    have hcx : c = x * (c1 * τ ^ 2) := (div_mul_cancel₀ c hd.ne').symm
    rw [hcx, mul_pow] at hk
    have hdN : 0 < (c1 * τ ^ 2) ^ (2 ^ (k + 1)) := pow_pos hd _
    have hxN : x ^ (2 ^ (k + 1)) ≤ 2 * n ^ 2 := le_of_mul_le_mul_right hk hdN
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ x - 1 by linarith) (2 ^ (k + 1))
    rw [show (1 : ℝ) + (x - 1) = x by ring] at hb
    have hKk : (K : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 ((le_max_right m K).trans ((Nat.le_succ k).trans (k + 1).lt_two_pow_self.le))
    rw [div_lt_iff₀ (by linarith)] at hK
    have := mul_le_mul_of_nonneg_right hKk (show (0 : ℝ) ≤ x - 1 by linarith)
    linarith

theorem integral_ornsteinUhlenbeck_mul_ornsteinUhlenbeck {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LinearGrowth h) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ x, ornsteinUhlenbeck a h x * ornsteinUhlenbeck b h x
        ∂γ[n] =
      ∫ x, h x * ornsteinUhlenbeck (a * b) h x ∂γ[n] := by
  have hT := linearGrowth_ornsteinUhlenbeck hh (abs_le.2 ⟨by linarith [hb.1], hb.2⟩)
  rw [integral_congr_ae (ae_of_all _ fun x ↦ mul_comm (ornsteinUhlenbeck a h x) _),
    integral_mul_ornsteinUhlenbeck_comm hT hh ⟨by linarith [ha.1], ha.2⟩,
    ornsteinUhlenbeck_comp hh ha hb]

theorem integral_mul_ornsteinUhlenbeck_le_of_le {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : LinearGrowth h) (h0 : ∫ x, h x ∂γ[n] = 0)
    (h1 : ∀ v, ∫ x, ⟪v, x⟫ * h x ∂γ[n] = 0) {ρ σ : ℝ}
    (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) (hσ : σ ≤ 1) :
    ∫ x, h x * ornsteinUhlenbeck ρ h x ∂γ[n] ≤
      (ρ / σ) ^ 2 * ∫ x, h x * ornsteinUhlenbeck σ h x ∂γ[n] := by
  rcases eq_or_lt_of_le (hρ.trans hρσ) with hσ0 | hσ0
  · have hρ0 : ρ = 0 := by linarith
    subst hρ0
    simp [ornsteinUhlenbeck_zero, h0]
  set a := √σ
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 hσ⟩
  have haI : a ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have haa : a * a = σ := Real.mul_self_sqrt hσ0.le
  set τ := ρ / σ
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hρ hσ0.le, (div_le_one hσ0).2 hρσ⟩
  have hg := linearGrowth_ornsteinUhlenbeck hh (abs_le.2 ⟨haI.1, haI.2⟩)
  have g0 : ∫ x, ornsteinUhlenbeck a h x ∂γ[n] = 0 :=
    (integral_ornsteinUhlenbeck hh haI).trans h0
  have g1 : ∀ v, ∫ x, ⟪v, x⟫ * ornsteinUhlenbeck a h x
      ∂γ[n] = 0 := by
    intro v
    rw [integral_mul_ornsteinUhlenbeck_comm (linearGrowth_inner v) hh haI]
    simp_rw [ornsteinUhlenbeck_inner]
    calc ∫ x, h x * (a * ⟪v, x⟫) ∂γ[n] =
        a * ∫ x, ⟪v, x⟫ * h x ∂γ[n] := by
          rw [← integral_const_mul]
          congr 1
          funext x
          ring
      _ = 0 := by rw [h1 v, mul_zero]
  have hgap := integral_mul_ornsteinUhlenbeck_le_of_orthogonal hg g0 g1 hτ
  rw [ornsteinUhlenbeck_comp hh hτ ha, integral_ornsteinUhlenbeck_mul_ornsteinUhlenbeck hh ha
    ⟨mul_nonneg hτ.1 ha.1, by nlinarith [hτ.1, hτ.2, ha.1, ha.2]⟩,
    ← integral_mul_ornsteinUhlenbeck_eq_integral_sq hh ha, haa,
    show a * (τ * a) = ρ by rw [mul_left_comm, haa]; exact div_mul_cancel₀ ρ hσ0.ne'] at hgap
  exact hgap

theorem integral_mul_ornsteinUhlenbeck_le_add {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LinearGrowth f) (h0 : ∫ x, f x ∂γ[n] = 0)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) {M : ℝ}
    (h1 : ∀ v, ∫ x, ⟪v, x⟫ * f x ∂γ[n] = M * ⟪v, u⟫)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) (hσ : σ ≤ 1) :
    ∫ x, f x * ornsteinUhlenbeck ρ f x ∂γ[n] ≤
      ρ * M ^ 2 + (ρ / σ) ^ 2 *
        ∫ x, f x * ornsteinUhlenbeck σ f x ∂γ[n] := by
  set h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x - M * ⟪u, x⟫ with hdef
  have hl : LinearGrowth (fun x : EuclideanSpace ℝ (Fin n) ↦ M * ⟪u, x⟫) :=
    (linearGrowth_inner u).const_mul M
  have hh : LinearGrowth h := hf.sub hl
  have hii : ∀ v, ∫ x, ⟪v, x⟫ * (M * ⟪u, x⟫) ∂γ[n] =
      M * ⟪v, u⟫ := by
    intro v
    calc _ = M * ∫ x, ⟪v, x⟫ * ⟪u, x⟫ ∂γ[n] := by
          rw [← integral_const_mul]
          congr 1
          funext x
          ring
      _ = _ := by rw [integral_inner_mul_inner_stdGaussian]
  have h0' : ∫ x, h x ∂γ[n] = 0 := by
    simp only [hdef]
    rw [integral_sub hf.integrable hl.integrable, h0, integral_const_mul,
      integral_inner_stdGaussian]
    ring
  have h1' : ∀ v, ∫ x, ⟪v, x⟫ * h x ∂γ[n] = 0 := by
    intro v
    simp only [hdef, mul_sub]
    rw [integral_sub ((linearGrowth_inner v).integrable_mul hf)
      ((linearGrowth_inner v).integrable_mul hl), h1 v, hii v, sub_self]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hχ : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∫ x, f x * ornsteinUhlenbeck τ f x ∂γ[n] =
        ∫ x, h x * ornsteinUhlenbeck τ h x ∂γ[n] +
          τ * M ^ 2 := by
    intro τ hτ
    have hτI : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
    have hτa : |τ| ≤ 1 := abs_le.2 ⟨hτI.1, hτI.2⟩
    have hfe : f = fun x ↦ h x + M * ⟪u, x⟫ := by
      funext x
      simp only [hdef]
      ring
    have hT : ∀ x, ornsteinUhlenbeck τ f x = ornsteinUhlenbeck τ h x + τ * (M * ⟪u, x⟫) := by
      intro x
      have e1 := ornsteinUhlenbeck_add hh hl τ x
      have e2 := ornsteinUhlenbeck_const_mul (fun y ↦ ⟪u, y⟫) τ M x
      rw [← hfe] at e1
      rw [e1, e2, ornsteinUhlenbeck_inner]
      ring
    have hsplit : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, LinearGrowth g →
        ∫ x, g x * ornsteinUhlenbeck τ f x ∂γ[n] =
          ∫ x, g x * ornsteinUhlenbeck τ h x ∂γ[n] +
            τ * M * ∫ x, ⟪u, x⟫ * g x ∂γ[n] := by
      intro g hg
      simp_rw [hT, mul_add]
      rw [integral_add (hg.integrable_mul (linearGrowth_ornsteinUhlenbeck hh hτa))
        (hg.integrable_mul (hl.const_mul τ))]
      congr 1
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    rw [hsplit f hf, h1 u, huu, integral_mul_ornsteinUhlenbeck_comm hf hh hτI, hsplit h hh,
      h1' u]
    ring
  have hρ1 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ, hρσ.trans hσ⟩
  have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hρ.trans hρσ, hσ⟩
  rw [hχ ρ hρ1, hχ σ hσ1]
  have hgap := integral_mul_ornsteinUhlenbeck_le_of_le hh h0' h1' hρ hρσ hσ
  have : 0 ≤ (ρ / σ) ^ 2 * (σ * M ^ 2) := by
    have := hρ.trans hρσ
    positivity
  nlinarith

end B0070
