module

public import B0123.LogQuotient
public import B0123.JacksonKernel

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology MeasureTheory B0072

theorem prime_cpow_neg_sub_mul_I {p : ℕ} (hp : p.Prime) (s : ℂ) (y : ℝ) (k : ℕ) :
    ((p : ℂ) ^ (-(s - y * I))) ^ k =
      ((p : ℂ) ^ (-s)) ^ k * cexp (↑(y * (k * Real.log p)) * I) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_natCast p, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  push_cast
  ring

theorem integral_kernel_mul_exp (R ξ : ℝ) (hR : 0 < R) :
    ∫ y : ℝ, ((R * jacksonKernel (R * y) : ℝ) : ℂ) * cexp (↑(y * ξ) * I) =
      jacksonTransform (ξ / R) := by
  rw [← integral_jacksonKernel_mul_exp]
  have h := Measure.integral_comp_mul_left
    (fun y : ℝ => ((jacksonKernel y : ℝ) : ℂ) * cexp (↑(y * (ξ / R)) * I)) R
  rw [abs_inv, abs_of_pos hR] at h
  have e : ∀ y : ℝ, ((R * jacksonKernel (R * y) : ℝ) : ℂ) * cexp (↑(y * ξ) * I) =
      (R : ℂ) * (((jacksonKernel (R * y) : ℝ) : ℂ) * cexp (↑(R * y * (ξ / R)) * I)) := by
    intro y
    rw [show R * y * (ξ / R) = y * ξ by field_simp]
    push_cast
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, h, Complex.real_smul, ← mul_assoc]
  rw [← ofReal_mul, mul_inv_cancel₀ hR.ne', ofReal_one, one_mul]

variable {a b : ArithmeticFunction ℂ} (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b)

theorem logTerm_sub_mul_I (s : ℂ) (y : ℝ) (i : Nat.Primes × ℕ) :
    Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) (s - y * I) i =
      Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) s i *
        cexp (↑(y * ((i.2 + 1 : ℕ) * Real.log i.1)) * I) := by
  simp only [Selberg.logTerm]
  rw [prime_cpow_neg_sub_mul_I i.1.2, mul_assoc]

theorem integral_kernel_mul_logQuotient (hra : RamanujanBound a) (hrb : RamanujanBound b)
    (ha : a 1 = 1) (hb : b 1 = 1)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    {σ : ℝ} (hσ : 1 / 2 < σ) (R t : ℝ) (hR : 0 < R) :
    ∫ y : ℝ, ((R * jacksonKernel (R * y) : ℝ) : ℂ) * logQuotient Ea Eb (σ + (t - y) * I) =
      ∑' i, Selberg.logTerm (fun p j => Ea.coeff p j - Eb.coeff p j) (σ + t * I) i *
        jacksonTransform ((i.2 + 1 : ℕ) * Real.log i.1 / R) := by
  set c := fun p j => Ea.coeff p j - Eb.coeff p j with hc
  set s : ℂ := σ + t * I with hs
  have hsre : σ ≤ s.re := by simp [hs]
  have hmaj := summable_logQuotientMajorant Ea Eb hra hrb ha hb hH hσ
  have hsumm : Summable fun i => ‖Selberg.logTerm c s i‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_logTerm_le Ea Eb hsre) hmaj
  have hKint : Integrable fun y : ℝ => R * jacksonKernel (R * y) :=
    (integrable_jacksonKernel.comp_mul_left' hR.ne').const_mul R
  have hKone : ∫ y : ℝ, R * jacksonKernel (R * y) = 1 := by
    rw [MeasureTheory.integral_const_mul, Measure.integral_comp_mul_left (fun y => jacksonKernel y),
      integral_jacksonKernel, abs_inv, abs_of_pos hR, smul_eq_mul, mul_one, mul_inv_cancel₀ hR.ne']
  set F : Nat.Primes × ℕ → ℝ → ℂ := fun i y => ((R * jacksonKernel (R * y) : ℝ) : ℂ) *
    (Selberg.logTerm c s i * cexp (↑(y * ((i.2 + 1 : ℕ) * Real.log i.1)) * I)) with hF
  have hnormF : ∀ i y, ‖F i y‖ = ‖Selberg.logTerm c s i‖ * (R * jacksonKernel (R * y)) := by
    intro i y
    rw [hF]
    simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
    rw [abs_of_pos hR, abs_of_nonneg (jacksonKernel_nonneg _)]
    ring
  have hFint : ∀ i, Integrable (F i) := fun i => by
    refine (hKint.const_mul ‖Selberg.logTerm c s i‖).mono' ?_
      (Eventually.of_forall fun y => le_of_eq (hnormF i y))
    have := continuous_jacksonKernel
    exact Continuous.aestronglyMeasurable (by rw [hF]; fun_prop)
  have hFnorm : ∀ i, ∫ y, ‖F i y‖ = ‖Selberg.logTerm c s i‖ := fun i => by
    simp_rw [hnormF i]
    rw [MeasureTheory.integral_const_mul, hKone, mul_one]
  have hswap := integral_tsum_of_summable_integral_norm hFint
    (by simp_rw [hFnorm]; exact hsumm)
  have hpt : ∀ y : ℝ, ((R * jacksonKernel (R * y) : ℝ) : ℂ) * logQuotient Ea Eb (σ + (t - y) * I) =
      ∑' i, F i y := fun y => by
    rw [hF, logQuotient, ← tsum_mul_left]
    congr 1
    funext i
    rw [show (σ : ℂ) + (↑t - ↑y) * I = s - y * I by rw [hs]; ring, logTerm_sub_mul_I]
  simp_rw [hpt]
  rw [← hswap]
  congr 1
  funext i
  have e : ∀ y, F i y = Selberg.logTerm c s i *
      (((R * jacksonKernel (R * y) : ℝ) : ℂ) * cexp (↑(y * ((i.2 + 1 : ℕ) * Real.log i.1)) * I)) :=
    fun y => by rw [hF]; ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, integral_kernel_mul_exp R _ hR]

end B0123
