module

public import B0088.Entropy.Bias
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace B0088

open MeasureTheory Finset

variable {m : ℕ}

noncomputable def vertexWeight (t : Fin m → ℝ) (σ : Fin m → Bool) (x : Fin m → ℝ) : ℝ :=
  ∏ i, (1 + rademacher (σ i) * (x i / t i)) / 2

theorem sum_rademacher_weight (y : ℝ) : ∑ b : Bool, (1 + rademacher b * y) / 2 = 1 := by
  simp only [Fintype.sum_bool, rademacher_true, rademacher_false]
  ring

theorem sum_rademacher_weight_mul (y : ℝ) :
    ∑ b : Bool, (1 + rademacher b * y) / 2 * rademacher b = y := by
  simp only [Fintype.sum_bool, rademacher_true, rademacher_false]
  ring

theorem sum_vertexWeight (t x : Fin m → ℝ) : ∑ σ, vertexWeight t σ x = 1 := by
  have h := prod_univ_sum (fun _ : Fin m => (univ : Finset Bool))
    (fun i b => (1 + rademacher b * (x i / t i)) / 2)
  rw [Fintype.piFinset_univ] at h
  simp only [vertexWeight, ← h, sum_rademacher_weight, prod_const_one]

theorem sum_vertexWeight_smul {t x : Fin m → ℝ} (ht : ∀ i, 0 < t i) :
    ∑ σ, vertexWeight t σ x • (fun i => t i * rademacher (σ i)) = x := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h := prod_univ_sum (fun _ : Fin m => (univ : Finset Bool))
    (fun i b => (1 + rademacher b * (x i / t i)) / 2 * (if i = k then t k * rademacher b else 1))
  rw [Fintype.piFinset_univ] at h
  have e1 : ∀ σ : Fin m → Bool, vertexWeight t σ x * (t k * rademacher (σ k)) =
      ∏ i, (1 + rademacher (σ i) * (x i / t i)) / 2 *
        (if i = k then t k * rademacher (σ i) else 1) := by
    intro σ
    rw [prod_mul_distrib, prod_ite_eq' univ k, vertexWeight]
    simp only [mem_univ, ite_true]
  simp only [e1, ← h]
  have e2 : ∀ i, ∑ b : Bool, (1 + rademacher b * (x i / t i)) / 2 *
      (if i = k then t k * rademacher b else 1) = if i = k then x k else 1 := by
    intro i
    by_cases hi : i = k
    · subst hi
      simp only [ite_true]
      rw [show ∑ b : Bool, (1 + rademacher b * (x i / t i)) / 2 * (t i * rademacher b) =
        t i * ∑ b : Bool, (1 + rademacher b * (x i / t i)) / 2 * rademacher b by
          rw [mul_sum]; exact sum_congr rfl fun b _ => by ring,
        sum_rademacher_weight_mul]
      field_simp [(ht i).ne']
    · simp only [hi, ite_false, mul_one, sum_rademacher_weight]
  simp only [e2, prod_ite_eq', mem_univ, ite_true]

theorem vertexWeight_nonneg {t x : Fin m → ℝ} (ht : ∀ i, 0 < t i) (hx : x ∈ Set.Icc (-t) t)
    (σ : Fin m → Bool) : 0 ≤ vertexWeight t σ x := by
  refine prod_nonneg fun i _ => div_nonneg ?_ zero_le_two
  have h1 : -t i ≤ x i := hx.1 i
  have h2 : x i ≤ t i := hx.2 i
  have h3 : |x i / t i| ≤ 1 := by
    rw [abs_div, abs_of_pos (ht i), div_le_one (ht i)]
    exact abs_le.mpr ⟨h1, h2⟩
  have h5 : |rademacher (σ i) * (x i / t i)| ≤ 1 := by
    rw [abs_mul, abs_rademacher, one_mul]; exact h3
  linarith [neg_abs_le (rademacher (σ i) * (x i / t i))]

theorem integral_linear_weight {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∫ x in Set.Icc (-a) a, (1 + s * (x / a)) / 2 = a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have e : (fun x : ℝ => (1 + s * (x / a)) / 2) = fun x => 1 / 2 + s / (2 * a) * x := by
    ext x
    field_simp
  rw [e, intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun x : ℝ => s / (2 * a) * x).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

theorem integral_vertexWeight {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) (σ : Fin m → Bool) :
    ∫ x in Set.Icc (-t) t, vertexWeight t σ x = ∏ i, t i := by
  have hpi : (volume : Measure (Fin m → ℝ)).restrict (Set.Icc (-t) t) =
      Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Icc (-t i) (t i)) := by
    rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  rw [hpi]
  simp only [vertexWeight]
  rw [integral_fintype_prod_eq_prod (fun i y => (1 + rademacher (σ i) * (y / t i)) / 2)]
  exact prod_congr rfl fun i _ => integral_linear_weight (ht i) _

theorem setIntegral_box_le {F : (Fin m → ℝ) → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (hFc : Continuous F) {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) :
    ∫ x in Set.Icc (-t) t, F x ≤
      (∏ i, 2 * t i) * uniformMean (fun σ => F (fun i => t i * rademacher (σ i))) := by
  have hcont : ∀ σ : Fin m → Bool, Continuous (vertexWeight t σ) := by
    intro σ
    unfold vertexWeight
    fun_prop
  have hpt : ∀ x ∈ Set.Icc (-t) t,
      F x ≤ ∑ σ, vertexWeight t σ x * F (fun i => t i * rademacher (σ i)) := by
    intro x hx
    have h := hF.map_sum_le (t := univ) (w := fun σ => vertexWeight t σ x)
      (p := fun σ i => t i * rademacher (σ i)) (fun σ _ => vertexWeight_nonneg ht hx σ)
      (sum_vertexWeight t x) (fun _ _ => Set.mem_univ _)
    rw [sum_vertexWeight_smul ht] at h
    simpa only [smul_eq_mul] using h
  have hint : ∀ σ : Fin m → Bool, IntegrableOn
      (fun x => vertexWeight t σ x * F (fun i => t i * rademacher (σ i))) (Set.Icc (-t) t) :=
    fun σ => ((hcont σ).mul continuous_const).integrableOn_Icc
  calc ∫ x in Set.Icc (-t) t, F x
      ≤ ∫ x in Set.Icc (-t) t, ∑ σ, vertexWeight t σ x * F (fun i => t i * rademacher (σ i)) :=
        setIntegral_mono_on hFc.integrableOn_Icc
          (continuous_finsetSum _ fun σ _ => (hcont σ).mul continuous_const).integrableOn_Icc
          measurableSet_Icc hpt
    _ = ∑ σ : Fin m → Bool, (∏ i, t i) * F (fun i => t i * rademacher (σ i)) := by
        rw [integral_finsetSum _ fun σ _ => hint σ]
        refine sum_congr rfl fun σ _ => ?_
        rw [integral_mul_const, integral_vertexWeight ht]
    _ = _ := by
        rw [uniformMean, smul_eq_mul, ← mul_sum, prod_mul_distrib, prod_const, card_univ,
          Fintype.card_fin]
        field_simp

end B0088
