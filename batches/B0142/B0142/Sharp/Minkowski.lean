module

public import B0142.Sharp.Covariance
public import B0142.Sharp.Refined

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

theorem le_sq_add_of_forall_pos {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ θ : ℝ, 0 < θ → x ≤ (1 + θ) * a + (1 + 1 / θ) * b) : x ≤ (√a + √b) ^ 2 := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have h1 := h ((b + 1) / ε) (by positivity)
    have h2 : (1 + 1 / ((b + 1) / ε)) * b < b + ε := by
      rw [one_div_div, add_mul, one_mul, div_mul_eq_mul_div, add_lt_add_iff_left,
        div_lt_iff₀ (by positivity)]
      nlinarith
    rw [Real.sqrt_zero, zero_add, hsb]
    linarith
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have h1 := h (ε / (a + 1)) (by positivity)
    have h2 : (1 + ε / (a + 1)) * a < a + ε := by
      rw [add_mul, one_mul, add_lt_add_iff_left, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    rw [Real.sqrt_zero, add_zero, hsa]
    linarith
  have hpa := Real.sqrt_pos.2 ha0
  have hpb := Real.sqrt_pos.2 hb0
  have h1 := h (√b / √a) (div_pos hpb hpa)
  have hna : √a ≠ 0 := hpa.ne'
  have hnb : √b ≠ 0 := hpb.ne'
  have e : (1 + √b / √a) * a + (1 + 1 / (√b / √a)) * b = (√a + √b) ^ 2 := by
    calc (1 + √b / √a) * a + (1 + 1 / (√b / √a)) * b =
        (1 + √b / √a) * √a ^ 2 + (1 + 1 / (√b / √a)) * √b ^ 2 := by rw [hsa, hsb]
      _ = (√a + √b) ^ 2 := by
        field_simp
        ring
  linarith

variable {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : Ω → α} {G : Ω → EuclideanSpace ℝ (Fin d)}
  {χ : α → EuclideanSpace ℝ (Fin d)}

theorem varianceCondExp_real_eq (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {w : α → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ τ, |w τ| ≤ C) :
    varianceCondExp P (fun ω ↦ w (T ω)) (fun ω ↦ χ (T ω) + G ω) =
      ∫ y, likelihood P (fun ω ↦ χ (T ω)) (fun ω ↦ w (T ω) - ∫ ω', w (T ω') ∂P) y ^ 2 /
        marginalDensity P (fun ω ↦ χ (T ω)) y ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  unfold varianceCondExp
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [integral_sq_condExp_sub_eq hT hG hχ hGlaw hind hw hC]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [likelihood_sub_mul_eq (X := fun ω ↦ χ (T ω)) (w := fun ω ↦ w (T ω)) (hχ.comp hT)
    (hw.comp hT) (fun ω ↦ hC (T ω))]
  rfl

omit [IsProbabilityMeasure P] in
theorem varianceCondExp_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {E : Type*} [MeasurableSpace E] (V : Ω → H) (Y : Ω → E) :
    0 ≤ varianceCondExp P V Y :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem varianceCondExp_eq_sum_coord (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P) {K : ℕ}
    {f : α → EuclideanSpace ℝ (Fin K)} (hf : Measurable f) {ρ : ℝ} (hρ : ∀ τ, ‖f τ‖ ≤ ρ) :
    varianceCondExp P (fun ω ↦ f (T ω)) (fun ω ↦ χ (T ω) + G ω) =
      ∑ a, varianceCondExp P (fun ω ↦ f (T ω) a) (fun ω ↦ χ (T ω) + G ω) := by
  rw [varianceCondExp_eq_sum hT hG hχ hGlaw hind hf hρ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [varianceCondExp_real_eq hT hG hχ hGlaw hind (w := fun τ ↦ f τ a)
    ((EuclideanSpace.proj a).continuous.measurable.comp hf)
    (fun τ ↦ (PiLp.norm_apply_le (f τ) a).trans (hρ τ))]

theorem varianceCondExp_add_le (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v) {C : ℝ} (huC : ∀ τ, |u τ| ≤ C)
    (hvC : ∀ τ, |v τ| ≤ C) {θ : ℝ} (hθ : 0 < θ) :
    varianceCondExp P (fun ω ↦ u (T ω) + v (T ω)) (fun ω ↦ χ (T ω) + G ω) ≤
      (1 + θ) * varianceCondExp P (fun ω ↦ u (T ω)) (fun ω ↦ χ (T ω) + G ω) +
        (1 + 1 / θ) * varianceCondExp P (fun ω ↦ v (T ω)) (fun ω ↦ χ (T ω) + G ω) := by
  have hX : Measurable fun ω ↦ χ (T ω) := hχ.comp hT
  have hui : Integrable (fun ω ↦ u (T ω)) P := Integrable.of_bound (hu.comp hT).aestronglyMeasurable
    C (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (huC (T ω)))
  have hvi : Integrable (fun ω ↦ v (T ω)) P := Integrable.of_bound (hv.comp hT).aestronglyMeasurable
    C (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hvC (T ω)))
  have huvC : ∀ τ, |u τ + v τ| ≤ C + C := fun τ ↦
    (abs_add_le _ _).trans (add_le_add (huC τ) (hvC τ))
  rw [varianceCondExp_real_eq hT hG hχ hGlaw hind (w := fun τ ↦ u τ + v τ) (hu.add hv) huvC,
    varianceCondExp_real_eq hT hG hχ hGlaw hind hu huC,
    varianceCondExp_real_eq hT hG hχ hGlaw hind hv hvC]
  have hcu : ∀ ω, |u (T ω) - ∫ ω', u (T ω') ∂P| ≤ C + C := fun ω ↦ by
    have h1 : |∫ ω', u (T ω') ∂P| ≤ C := by
      have := norm_integral_le_of_norm_le_const (μ := P) (C := C)
        (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (huC (T ω)))
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact (abs_sub _ _).trans (add_le_add (huC (T ω)) h1)
  have hcv : ∀ ω, |v (T ω) - ∫ ω', v (T ω') ∂P| ≤ C + C := fun ω ↦ by
    have h1 : |∫ ω', v (T ω') ∂P| ≤ C := by
      have := norm_integral_le_of_norm_le_const (μ := P) (C := C)
        (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hvC (T ω)))
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact (abs_sub _ _).trans (add_le_add (hvC (T ω)) h1)
  have h := integral_sq_likelihood_add_le (P := P) hX
    ((hu.comp hT).sub measurable_const) ((hv.comp hT).sub measurable_const) hcu hcv hθ
  have e : (fun ω ↦ u (T ω) + v (T ω) - ∫ ω', (u (T ω') + v (T ω')) ∂P) =
      fun ω ↦ (u (T ω) - ∫ ω', u (T ω') ∂P) + (v (T ω) - ∫ ω', v (T ω') ∂P) := by
    funext ω
    rw [integral_add hui hvi]
    ring
  rw [e]
  exact h

theorem sqrt_varianceCondExp_add_le (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v) {C : ℝ} (huC : ∀ τ, |u τ| ≤ C)
    (hvC : ∀ τ, |v τ| ≤ C) :
    √(varianceCondExp P (fun ω ↦ u (T ω) + v (T ω)) (fun ω ↦ χ (T ω) + G ω)) ≤
      √(varianceCondExp P (fun ω ↦ u (T ω)) (fun ω ↦ χ (T ω) + G ω)) +
        √(varianceCondExp P (fun ω ↦ v (T ω)) (fun ω ↦ χ (T ω) + G ω)) := by
  have h := le_sq_add_of_forall_pos (varianceCondExp_nonneg _ _) (varianceCondExp_nonneg _ _)
    fun θ hθ ↦ varianceCondExp_add_le hT hG hχ hGlaw hind hu hv huC hvC hθ
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt h

theorem sqrt_varianceCondExp_sum_le (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {ι : Type*} (s : Finset ι) {u : ι → α → ℝ} (hu : ∀ m, Measurable (u m)) {C : ι → ℝ}
    (huC : ∀ m τ, |u m τ| ≤ C m) :
    √(varianceCondExp P (fun ω ↦ ∑ m ∈ s, u m (T ω)) (fun ω ↦ χ (T ω) + G ω)) ≤
      ∑ m ∈ s, √(varianceCondExp P (fun ω ↦ u m (T ω)) (fun ω ↦ χ (T ω) + G ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have : varianceCondExp P (fun _ : Ω ↦ (0 : ℝ)) (fun ω ↦ χ (T ω) + G ω) = 0 := by
      unfold varianceCondExp
      rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
      simp
    rw [this, Real.sqrt_zero]
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    have hsC : ∀ τ, |∑ m ∈ s, u m τ| ≤ ∑ m ∈ s, C m := fun τ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ huC m τ)
    calc √(varianceCondExp P (fun ω ↦ u a (T ω) + ∑ m ∈ s, u m (T ω))
          (fun ω ↦ χ (T ω) + G ω)) ≤
        √(varianceCondExp P (fun ω ↦ u a (T ω)) (fun ω ↦ χ (T ω) + G ω)) +
          √(varianceCondExp P (fun ω ↦ ∑ m ∈ s, u m (T ω)) (fun ω ↦ χ (T ω) + G ω)) :=
        sqrt_varianceCondExp_add_le hT hG hχ hGlaw hind (u := u a)
          (v := fun τ ↦ ∑ m ∈ s, u m τ) (hu a) (Finset.measurable_sum s fun m _ ↦ hu m)
          (C := max (C a) (∑ m ∈ s, C m)) (fun τ ↦ (huC a τ).trans (le_max_left _ _))
          (fun τ ↦ (hsC τ).trans (le_max_right _ _))
      _ ≤ _ := add_le_add le_rfl ih

theorem varianceCondExp_const_mul (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {w : α → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ τ, |w τ| ≤ C) (c : ℝ) :
    varianceCondExp P (fun ω ↦ c * w (T ω)) (fun ω ↦ χ (T ω) + G ω) =
      c ^ 2 * varianceCondExp P (fun ω ↦ w (T ω)) (fun ω ↦ χ (T ω) + G ω) := by
  have hcC : ∀ τ, |c * w τ| ≤ |c| * C := fun τ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC τ) (abs_nonneg c)
  rw [varianceCondExp_real_eq hT hG hχ hGlaw hind (w := fun τ ↦ c * w τ)
    (measurable_const.mul hw) hcC, varianceCondExp_real_eq hT hG hχ hGlaw hind hw hC,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have e : (fun ω ↦ c * w (T ω) - ∫ ω', c * w (T ω') ∂P) =
      fun ω ↦ c * (w (T ω) - ∫ ω', w (T ω') ∂P) := by
    funext ω
    rw [integral_const_mul]
    ring
  simp only
  rw [e, likelihood_const_mul]
  ring

theorem varianceCondExp_le_integral_sq (hT : Measurable T) (hG : Measurable G)
    (hχ : Measurable χ) (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G T P) {w : α → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ τ, |w τ| ≤ C) :
    varianceCondExp P (fun ω ↦ w (T ω)) (fun ω ↦ χ (T ω) + G ω) ≤ ∫ ω, w (T ω) ^ 2 ∂P := by
  have hc : ∀ ω, |w (T ω) - ∫ ω', w (T ω') ∂P| ≤ C + C := fun ω ↦ by
    have h1 : |∫ ω', w (T ω') ∂P| ≤ C := by
      have := norm_integral_le_of_norm_le_const (μ := P) (C := C)
        (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hC (T ω)))
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    exact (abs_sub _ _).trans (add_le_add (hC (T ω)) h1)
  rw [varianceCondExp_real_eq hT hG hχ hGlaw hind hw hC]
  refine (integral_sq_likelihood_div_le (hχ.comp hT) ((hw.comp hT).sub measurable_const)
    hc).trans ?_
  have h := integral_norm_sub_integral_sq_le (P := P) (hw.comp hT).aestronglyMeasurable
    (C := C) fun ω ↦ (Real.norm_eq_abs _).trans_le (hC (T ω))
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact h

theorem varianceCondExp_le_of_unit (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun y ↦ ψ (marginalDensity P (fun ω ↦ χ (T ω)) y))
      (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hJ : ∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ 1 / 64)
    {w : α → ℝ} (hw : Measurable w) (hw0 : ∀ τ, 0 ≤ w τ) (hw1 : ∀ τ, w τ ≤ 1) :
    varianceCondExp P (fun ω ↦ w (T ω)) (fun ω ↦ χ (T ω) + G ω) ≤
      2 ^ 41 * ((∫ ω, w (T ω) ∂P) *
        √(∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
        ∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hC : ∀ τ, |w τ| ≤ 1 := fun τ ↦ abs_le.2 ⟨by linarith [hw0 τ], hw1 τ⟩
  rw [varianceCondExp_real_eq hT hG hχ hGlaw hind hw hC]
  exact integral_sq_likelihood_sub_le (hχ.comp hT) (hw.comp hT) (fun ω ↦ hw0 (T ω))
    (fun ω ↦ hw1 (T ω)) hψm hψ1 hψ2 hψi hJ

end B0142
