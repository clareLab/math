module

public import B0142.Information.Formula
public import B0142.Sharp.FiniteValues

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal

theorem klFun_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    klFun x ≤ (x - 1) ^ 2 / 2 + 8 * |x - 1| ^ 3 := by
  rcases le_or_gt |x - 1| (1 / 2) with h | h
  · have h1 := abs_klFun_sub_le h
    have h2 := (abs_le.1 h1).2
    nlinarith [pow_nonneg (abs_nonneg (x - 1)) 3]
  · have hk : klFun x ≤ (x - 1) ^ 2 := by
      rw [klFun_apply]
      rcases hx.eq_or_lt with h0 | h0
      · subst h0
        simp
      · have hl := Real.log_le_sub_one_of_pos h0
        nlinarith [mul_le_mul_of_nonneg_left hl hx]
    have h3 : (x - 1) ^ 2 / 2 ≤ |x - 1| ^ 3 := by
      rw [← sq_abs (x - 1), pow_succ]
      nlinarith [sq_nonneg |x - 1|]
    nlinarith [pow_nonneg (abs_nonneg (x - 1)) 3]

theorem mul_klFun_div_le {p s M m₀ μ : ℝ} (hp : 0 < p) (hs : 0 < s) (hM : 0 ≤ M) (hm₀ : 0 < m₀)
    (hm₀p : m₀ ≤ p) (hμ : |M / s - p| ≤ μ) :
    p * s * klFun (M / (p * s)) ≤
      (M - p * s) * (M - p * s) / s / (2 * p) + 8 / m₀ ^ 2 * ((M - p * s) ^ 2 / s * μ) := by
  set q := M / s - p with hq
  have hx : 0 ≤ M / (p * s) := div_nonneg hM (mul_pos hp hs).le
  have hx1 : M / (p * s) - 1 = q / p := by
    rw [hq]
    field_simp
  have hk := klFun_le_cubic hx
  rw [hx1, abs_div, abs_of_pos hp] at hk
  have hMq : M - p * s = s * q := by
    rw [hq]
    field_simp
  rw [hMq]
  have e1 : p * s * ((q / p) ^ 2 / 2 + 8 * (|q| / p) ^ 3) =
      s * q * (s * q) / s / (2 * p) + 8 * s * |q| ^ 3 / p ^ 2 := by
    field_simp
  have e2 : 8 / m₀ ^ 2 * ((s * q) ^ 2 / s * μ) = 8 * s * q ^ 2 * μ / m₀ ^ 2 := by
    field_simp
  have h1 : p * s * klFun (M / (p * s)) ≤ p * s * ((q / p) ^ 2 / 2 + 8 * (|q| / p) ^ 3) :=
    mul_le_mul_of_nonneg_left hk (mul_pos hp hs).le
  have h2 : 8 * s * |q| ^ 3 / p ^ 2 ≤ 8 * s * q ^ 2 * μ / m₀ ^ 2 := by
    have hq3 : |q| ^ 3 ≤ q ^ 2 * μ := by
      rw [pow_succ, ← sq_abs q]
      exact mul_le_mul_of_nonneg_left hμ (sq_nonneg _)
    have hμ0 : 0 ≤ μ := (abs_nonneg _).trans hμ
    calc 8 * s * |q| ^ 3 / p ^ 2 ≤ 8 * s * (q ^ 2 * μ) / p ^ 2 := by
          gcongr
      _ ≤ 8 * s * (q ^ 2 * μ) / m₀ ^ 2 := by
          gcongr
      _ = 8 * s * q ^ 2 * μ / m₀ ^ 2 := by ring
  rw [e1] at h1
  rw [e2]
  linarith

theorem trace_le_sqrt_mul {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 ≤ m i) (hm1 : ∑ i, m i = 1)
    {C : Fin n → Fin n → ℝ} (hC : ∀ i, ∑ j, C i j * √(m j) = 0) :
    ∑ i, C i i ≤ √((n : ℝ) - 1) * √(∑ i, ∑ j, C i j ^ 2) := by
  classical
  set E : Fin n → Fin n → ℝ := fun i j ↦ (if i = j then 1 else 0) - √(m i) * √(m j) with hE
  have htr : ∑ i, C i i = ∑ i, ∑ j, C i j * E i j := by
    have h1 : ∀ i, ∑ j, C i j * E i j = C i i - √(m i) * ∑ j, C i j * √(m j) := fun i ↦ by
      simp only [hE, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [h1, hC, mul_zero, sub_zero]
  have hE2 : ∑ i, ∑ j, E i j ^ 2 = (n : ℝ) - 1 := by
    have h1 : ∀ i j, E i j ^ 2 = (if i = j then 1 else 0) - 2 * (if i = j then m i else 0) +
        m i * m j := fun i j ↦ by
      simp only [hE]
      split_ifs with h
      · subst h
        rw [← Real.sqrt_mul (hm i), Real.sqrt_mul_self (hm i)]
        nlinarith [Real.sq_sqrt (hm i), Real.sqrt_nonneg (m i)]
      · rw [zero_sub, neg_sq, mul_pow, Real.sq_sqrt (hm i), Real.sq_sqrt (hm j)]
        ring
    have s1 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) = n := by simp
    have s2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then m i else 0) = 1 := by simp [hm1]
    have s3 : ∑ i, ∑ j, m i * m j = 1 := by
      simp_rw [← Finset.mul_sum, hm1, mul_one, hm1]
    calc ∑ i, ∑ j, E i j ^ 2 = ∑ i, ∑ j, ((if i = j then (1 : ℝ) else 0) -
          2 * (if i = j then m i else 0) + m i * m j) := by simp_rw [h1]
      _ = (∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0)) -
          2 * (∑ i : Fin n, ∑ j : Fin n, (if i = j then m i else 0)) + ∑ i, ∑ j, m i * m j := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = (n : ℝ) - 1 := by rw [s1, s2, s3]; ring
  rw [htr]
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ ×ˢ Finset.univ)
    (fun p : Fin n × Fin n ↦ C p.1 p.2) (fun p ↦ E p.1 p.2)
  simp only [Finset.sum_product] at h
  rw [hE2] at h
  linarith

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Ω → Fin n} {X G : Ω → EuclideanSpace ℝ (Fin d)}

theorem mutualInformation_label_le (hB : Measurable B) (hX : Measurable X) (hG : Measurable G)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)))
    (hind : IndepFun G (fun ω ↦ (B ω, X ω)) P) {M : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {p : Fin n → ℝ} (hM : ∀ x i, M x i = likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) x)
    (hp : ∀ i, p i = P.real (B ⁻¹' {i})) (hpos : ∀ i, 0 < p i) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hm₀p : ∀ i, m₀ ≤ p i) :
    mutualInformation P B (X + G) ≤ ENNReal.ofReal (∑ i, (∫ x, (M x i - p i * ∑ l, M x l) *
      (M x i - p i * ∑ l, M x l) / (∑ l, M x l) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) /
        (2 * p i) + 8 / m₀ ^ 2 * ∫ x, ∑ i, (M x i - p i * ∑ j, M x j) ^ 2 / (∑ j, M x j) *
          min (∑ j, |M x j / (∑ l, M x l) - p j|) 1 ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  have hpos' : ∀ i, 0 < P.real (B ⁻¹' {i}) := fun i ↦ hp i ▸ hpos i
  have hprop := label_likelihood_pos_logConvex hX hB hpos'
  have hM0 : ∀ x i, 0 ≤ M x i := fun x i ↦ by rw [hM]; exact (hprop.1 x i).le
  have hMc : ∀ i, Continuous fun x ↦ M x i := fun i ↦ by simp_rw [hM]; exact hprop.2.1 i
  have hMi : ∀ i, Integrable (fun x ↦ M x i) γ := fun i ↦ by simp_rw [hM]; exact hprop.2.2.2.1 i
  have hS : ∀ x, ∑ l, M x l = marginalDensity P X x := fun x ↦ by
    simp_rw [hM]
    exact sum_likelihood_label_univ hX hB x
  have hSpos : ∀ x, 0 < ∑ l, M x l := fun x ↦ by rw [hS]; exact marginalDensity_pos hX x
  have hp1 : ∀ i, p i ≤ 1 := fun i ↦ by rw [hp]; exact measureReal_le_one
  have hD : ∀ x i, |M x i - p i * ∑ l, M x l| ≤ ∑ l, M x l := fun x i ↦
    abs_sub_mul_sum_le hM0 (fun i ↦ (hpos i).le) hp1 x i
  have hSc : Continuous fun x ↦ ∑ l, M x l := continuous_finsetSum _ fun l _ ↦ hMc l
  have hDc : ∀ i, Continuous fun x ↦ M x i - p i * ∑ l, M x l := fun i ↦
    (hMc i).sub (continuous_const.mul hSc)
  have hAi : ∀ i, Integrable (fun x ↦ (M x i - p i * ∑ l, M x l) * (M x i - p i * ∑ l, M x l) /
      (∑ l, M x l)) γ := fun i ↦
    integrable_mul_div_sum hMc hMi hSpos _ _ (hDc i) (hDc i) (fun x ↦ hD x i) (fun x ↦ hD x i)
  set μ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ min (∑ j, |M x j / (∑ l, M x l) - p j|) 1
    with hμ
  have hμc : Continuous μ := (continuous_finsetSum _ fun j _ ↦ (((hMc j).div hSc fun x ↦
    (hSpos x).ne').sub continuous_const).abs).min continuous_const
  have hμ0 : ∀ x, 0 ≤ μ x := fun x ↦ le_min (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) zero_le_one
  have hμ1 : ∀ x, μ x ≤ 1 := fun x ↦ min_le_right _ _
  have hci : ∀ i, Integrable (fun x ↦ (M x i - p i * ∑ j, M x j) ^ 2 / (∑ j, M x j) * μ x) γ :=
    fun i ↦ (hAi i).mono' ((((hDc i).pow 2).div hSc fun x ↦ (hSpos x).ne').mul
      hμc).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ0 x), abs_of_nonneg
          (div_nonneg (sq_nonneg _) (hSpos x).le), sq]
        exact mul_le_of_le_one_right (div_nonneg (mul_self_nonneg _) (hSpos x).le) (hμ1 x))
  have hqμ : ∀ x i, |M x i / (∑ l, M x l) - p i| ≤ μ x := fun x i ↦ by
    refine le_min (Finset.single_le_sum (f := fun j ↦ |M x j / (∑ l, M x l) - p j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)) ?_
    have h1 : M x i / (∑ l, M x l) ≤ 1 := by
      rw [div_le_one (hSpos x)]
      exact Finset.single_le_sum (fun l _ ↦ hM0 x l) (Finset.mem_univ i)
    have h2 : 0 ≤ M x i / (∑ l, M x l) := div_nonneg (hM0 x i) (hSpos x).le
    rw [abs_le]
    constructor <;> linarith [hp1 i, hpos i]
  set F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    (M x i - p i * ∑ l, M x l) * (M x i - p i * ∑ l, M x l) / (∑ l, M x l) / (2 * p i) +
      8 / m₀ ^ 2 * ((M x i - p i * ∑ j, M x j) ^ 2 / (∑ j, M x j) * μ x) with hF
  have hFi : ∀ i, Integrable (F i) γ := fun i ↦ ((hAi i).div_const _).add ((hci i).const_mul _)
  have hF0 : ∀ i x, 0 ≤ F i x := fun i x ↦ add_nonneg
    (div_nonneg (div_nonneg (mul_self_nonneg _) (hSpos x).le) (by linarith [hpos i]))
    (mul_nonneg (by positivity) (mul_nonneg (div_nonneg (sq_nonneg _) (hSpos x).le) (hμ0 x)))
  rw [mutualInformation_label_eq hB hX hG hGlaw hind hpos']
  have hle : ∀ i, ∫⁻ y, ENNReal.ofReal (P.real (B ⁻¹' {i}) * marginalDensity P X y *
      klFun (likelihood P X ((B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ)) y /
        (P.real (B ⁻¹' {i}) * marginalDensity P X y))) ∂γ ≤ ENNReal.ofReal (∫ x, F i x ∂γ) := by
    intro i
    rw [ofReal_integral_eq_lintegral_ofReal (hFi i) (ae_of_all _ (hF0 i))]
    refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
    rw [← hp i, ← hS y, ← hM y i]
    exact mul_klFun_div_le (hpos i) (hSpos y) (hM0 y i) hm₀ (hm₀p i) (hqμ y i)
  refine (Finset.sum_le_sum fun i _ ↦ hle i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg (hF0 i)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [hF]
  rw [integral_finsetSum _ fun i _ ↦ hci i]
  simp_rw [integral_add ((hAi _).div_const _) ((hci _).const_mul _), integral_div,
    integral_const_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

end B0142
