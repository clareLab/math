module

public import B0124.Interpolation.Gaussian
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology Finset WithLp
open scoped RealInnerProductSpace

theorem inner_toLp_sum_elim {d n : ℕ} (x x' : Fin d → ℝ) (y y' : Fin n → ℝ) :
    ⟪(toLp 2 (Sum.elim x y) : EuclideanSpace ℝ (Fin d ⊕ Fin n)), toLp 2 (Sum.elim x' y')⟫ =
      ⟪(toLp 2 x : EuclideanSpace ℝ (Fin d)), toLp 2 x'⟫ +
        ⟪(toLp 2 y : EuclideanSpace ℝ (Fin n)), toLp 2 y'⟫ := by
  simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, star_trivial]

theorem inner_toLp_zero_left {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ⟪(toLp 2 (0 : ι → ℝ) : EuclideanSpace ℝ ι), v⟫ = 0 := by
  rw [WithLp.toLp_zero, inner_zero_left]

theorem inner_toLp_zero_right {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ⟪v, (toLp 2 (0 : ι → ℝ) : EuclideanSpace ℝ ι)⟫ = 0 := by
  rw [WithLp.toLp_zero, inner_zero_right]

theorem inner_toLp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (y : ι → ℝ) :
    ⟪(toLp 2 (Pi.single i 1) : EuclideanSpace ℝ ι), toLp 2 y⟫ = y i := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_single, mul_one]

theorem integral_stdGaussian_sum_elim {d n : ℕ} {h : EuclideanSpace ℝ (Fin d ⊕ Fin n) → ℝ}
    (hm : Measurable h) {C : ℝ} (hb : ∀ g, |h g| ≤ C) :
    ∫ g, h g ∂stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n)) =
      ∫ x, ∫ y, h (toLp 2 (Sum.elim x y)) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian,
    integral_map (measurable_toLp 2 _).aemeasurable hm.aestronglyMeasurable]
  have hmp := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin d ⊕ Fin n ↦ gaussianReal 0 1)
  rw [← hmp.integral_comp' (fun ω ↦ h (toLp 2 ω))]
  have hint : Integrable (fun p : (Fin d → ℝ) × (Fin n → ℝ) ↦
      h (toLp 2 ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin d ⊕ Fin n ↦ ℝ).symm p)))
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
    (integrable_const C).mono' ((hm.comp (measurable_toLp 2 _)).comp
      (MeasurableEquiv.measurable _)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hb _)
  rw [integral_prod _ hint]
  rfl

theorem integral_pi_toLp {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    ∫ x, f (toLp 2 x) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [← map_pi_eq_stdGaussian,
    integral_map (measurable_toLp 2 _).aemeasurable hf.aestronglyMeasurable]

theorem integral_pi_eval {n : ℕ} (i : Fin n) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f (y i) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = ∫ t, f t ∂gaussianReal 0 1 := by
  have h := integral_map (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    (measurable_pi_apply i).aemeasurable (f := f) hf.aestronglyMeasurable
  rw [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq] at h
  exact h.symm

theorem prod_one_sub_ge {n : ℕ} (q : Fin n → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) :
    exp (-∑ i, q i) - ∑ i, q i ^ 2 ≤ ∏ i, (1 - q i) := by
  classical
  have key : ∀ s : Finset (Fin n),
      ∏ i ∈ s, exp (-q i) - ∏ i ∈ s, (1 - q i) ≤ ∑ i ∈ s, q i ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, sum_insert ha]
      have hA : 0 ≤ ∏ i ∈ s, (1 - q i) := prod_nonneg fun i _ ↦ by linarith [h1 i]
      have hA1 : ∏ i ∈ s, (1 - q i) ≤ 1 :=
        prod_le_one₀ (fun i _ ↦ by linarith [h1 i]) fun i _ ↦ by linarith [h0 i]
      have hBA : ∏ i ∈ s, (1 - q i) ≤ ∏ i ∈ s, exp (-q i) :=
        prod_le_prod₀ (fun i _ ↦ by linarith [h1 i]) fun i _ ↦ by
          linarith [add_one_le_exp (-q i)]
      have he1 : exp (-q a) ≤ 1 := exp_le_one_iff.2 (by linarith [h0 a])
      have he2 : 1 - q a ≤ exp (-q a) := by linarith [add_one_le_exp (-q a)]
      have he3 : exp (-q a) - (1 - q a) ≤ q a ^ 2 := by
        have h := abs_exp_sub_one_sub_id_le (x := -q a)
          (by rw [abs_neg, abs_of_nonneg (h0 a)]; exact h1 a)
        have h' := le_abs_self (exp (-q a) - 1 - -q a)
        rw [neg_sq] at h
        linarith
      have k1 : exp (-q a) * (∏ i ∈ s, exp (-q i) - ∏ i ∈ s, (1 - q i)) ≤
          ∏ i ∈ s, exp (-q i) - ∏ i ∈ s, (1 - q i) := by
        have := sub_nonneg.2 hBA
        nlinarith
      have k2 : (exp (-q a) - (1 - q a)) * ∏ i ∈ s, (1 - q i) ≤ exp (-q a) - (1 - q a) := by
        have := sub_nonneg.2 he2
        nlinarith
      nlinarith
  have := key univ
  rw [← sum_neg_distrib, exp_sum]
  linarith

theorem exp_neg_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Y : α → ℝ} (hY : Integrable Y μ)
    (hE : Integrable (fun x ↦ exp (-Y x)) μ) : exp (-∫ x, Y x ∂μ) ≤ ∫ x, exp (-Y x) ∂μ := by
  set m := ∫ x, Y x ∂μ with hm
  have hpt : ∀ x, exp (-m) * (1 + m - Y x) ≤ exp (-Y x) := fun x ↦ by
    have h := add_one_le_exp (m - Y x)
    have e : exp (-Y x) = exp (-m) * exp (m - Y x) := by rw [← exp_add]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have hi : Integrable (fun x ↦ exp (-m) * (1 + m - Y x)) μ :=
    ((integrable_const _).sub hY).const_mul _
  calc exp (-m) = ∫ x, exp (-m) * (1 + m - Y x) ∂μ := by
        rw [integral_const_mul, integral_sub (integrable_const _) hY, ← hm]
        simp
    _ ≤ ∫ x, exp (-Y x) ∂μ := integral_mono hi hE hpt

theorem integral_indicator_affine_Iic {σ : ℝ} (hσ : 0 < σ) (A z : ℝ) :
    ∫ t, (Iic z).indicator (1 : ℝ → ℝ) (A + σ * t) ∂gaussianReal 0 1 =
      1 - gaussianTail ((z - A) / σ) := by
  have h : (fun t ↦ (Iic z).indicator (1 : ℝ → ℝ) (A + σ * t)) =
      (Iic ((z - A) / σ)).indicator 1 := by
    ext t
    have hiff : A + σ * t ≤ z ↔ t ≤ (z - A) / σ := by
      rw [le_div_iff₀ hσ]
      constructor <;> intro h <;> linarith
    simp only [Set.indicator_apply, Set.mem_Iic, hiff]
    split_ifs <;> rfl
  rw [h, integral_indicator_one measurableSet_Iic, gaussianReal_real_Iic]

theorem integral_indicator_affine_Ioi {σ : ℝ} (hσ : 0 < σ) (A z : ℝ) :
    ∫ t, (Ioi z).indicator (1 : ℝ → ℝ) (A + σ * t) ∂gaussianReal 0 1 =
      gaussianTail ((z - A) / σ) := by
  have h : (fun t ↦ (Ioi z).indicator (1 : ℝ → ℝ) (A + σ * t)) =
      (Ioi ((z - A) / σ)).indicator 1 := by
    ext t
    have hiff : z < A + σ * t ↔ (z - A) / σ < t := by
      rw [div_lt_iff₀ hσ]
      constructor <;> intro h <;> linarith
    simp only [Set.indicator_apply, Set.mem_Ioi, hiff]
    split_ifs <;> rfl
  rw [h, integral_indicator_one measurableSet_Ioi]
  rfl

theorem abs_indicator_one_le {α : Type*} (S : Set α) (g : α) :
    |S.indicator (1 : α → ℝ) g| ≤ 1 := by
  by_cases hg : g ∈ S <;> simp [hg]

theorem exp_neg_sum_gaussianTail_sub_le_measureReal_forall_inner_le {d n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin n → EuclideanSpace ℝ (Fin d ⊕ Fin n)) (hw : ∀ i, ‖w i‖ = 1)
    {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hwx : ∀ i x y, ⟪w i, toLp 2 (Sum.elim x y)⟫ = c * ⟪u i, toLp 2 x⟫ + σ * y i)
    (z' : Fin n → ℝ) :
    exp (-∑ i, gaussianTail (z' i)) - ∑ i, (gaussianTail (1 / σ) * gaussianTail (z' i) +
        gaussianTail ((z' i - 1) / c)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))).real {g | ∀ i, ⟪w i, g⟫ ≤ z' i} := by
  classical
  set q : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i v ↦
    gaussianTail ((z' i - c * ⟪u i, v⟫) / σ) with hqdef
  have hqc : ∀ i, Continuous (q i) := fun i ↦ continuous_gaussianTail.comp
    ((continuous_const.sub (continuous_const.mul (continuous_const.inner continuous_id))).div_const
      σ)
  have hq0 : ∀ i v, 0 ≤ q i v := fun i v ↦ gaussianTail_nonneg _
  have hq1 : ∀ i v, q i v ≤ 1 := fun i v ↦ gaussianTail_le_one _
  have hqa : ∀ i v, |q i v| ≤ 1 := fun i v ↦ by rw [abs_of_nonneg (hq0 i v)]; exact hq1 i v
  have hqi : ∀ i, Integrable (q i) (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun i ↦
    integrable_of_continuous_of_abs_le (hqc i) (hqa i)
  set S : Set (EuclideanSpace ℝ (Fin d ⊕ Fin n)) := {g | ∀ i, ⟪w i, g⟫ ≤ z' i} with hSdef
  have hS : MeasurableSet S := by
    have : S = ⋂ i, {g | ⟪w i, g⟫ ≤ z' i} := by
      ext g
      simp [hSdef]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  have hmain : (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))).real S =
      ∫ v, ∏ i, (1 - q i v) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [← integral_indicator_one hS,
      integral_stdGaussian_sum_elim (h := S.indicator 1) (measurable_one.indicator hS)
        (abs_indicator_one_le S)]
    have hin : ∀ x : Fin d → ℝ, ∫ y, S.indicator 1 (toLp 2 (Sum.elim x y))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = ∏ i, (1 - q i (toLp 2 x)) := by
      intro x
      have hpt : ∀ y : Fin n → ℝ, S.indicator 1 (toLp 2 (Sum.elim x y)) =
          ∏ i, (Iic (z' i)).indicator (1 : ℝ → ℝ) (c * ⟪u i, toLp 2 x⟫ + σ * y i) := by
        intro y
        have hmem : toLp 2 (Sum.elim x y) ∈ S ↔
            ∀ i, c * ⟪u i, toLp 2 x⟫ + σ * y i ∈ Iic (z' i) := by
          simp only [hSdef, Set.mem_ofPred_eq, hwx, Set.mem_Iic]
        by_cases h : ∀ i, c * ⟪u i, toLp 2 x⟫ + σ * y i ∈ Iic (z' i)
        · rw [Set.indicator_of_mem (hmem.2 h),
            prod_eq_one fun i _ ↦ Set.indicator_of_mem (h i) (1 : ℝ → ℝ)]
          rfl
        · obtain ⟨i, hi⟩ := not_forall.1 h
          rw [Set.indicator_of_notMem (fun hh ↦ h (hmem.1 hh)),
            prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi (1 : ℝ → ℝ))]
      simp only [hpt]
      rw [integral_fintype_prod_eq_prod (f := fun i t ↦ (Iic (z' i)).indicator (1 : ℝ → ℝ)
        (c * ⟪u i, toLp 2 x⟫ + σ * t))]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [integral_indicator_affine_Iic hσ]
    simp only [hin]
    exact integral_pi_toLp (f := fun v ↦ ∏ i, (1 - q i v))
      (continuous_finsetProd _ fun i _ ↦ continuous_const.sub (hqc i)).measurable
  have hEq : ∀ i, ∫ v, q i v ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = gaussianTail (z' i) := by
    intro i
    set Si : Set (EuclideanSpace ℝ (Fin d ⊕ Fin n)) := {g | z' i < ⟪w i, g⟫} with hSidef
    have hSi : MeasurableSet Si := measurableSet_lt measurable_const (by fun_prop)
    rw [← stdGaussian_real_inner_gt (hw i), ← integral_indicator_one hSi,
      integral_stdGaussian_sum_elim (h := Si.indicator 1) (measurable_one.indicator hSi)
        (abs_indicator_one_le Si)]
    have hin : ∀ x : Fin d → ℝ, ∫ y, Si.indicator 1 (toLp 2 (Sum.elim x y))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = q i (toLp 2 x) := by
      intro x
      have hpt : ∀ y : Fin n → ℝ, Si.indicator 1 (toLp 2 (Sum.elim x y)) =
          (Ioi (z' i)).indicator (1 : ℝ → ℝ) (c * ⟪u i, toLp 2 x⟫ + σ * y i) := by
        intro y
        simp only [Set.indicator_apply, hSidef, Set.mem_ofPred_eq, hwx, Set.mem_Ioi]
        split_ifs <;> rfl
      simp only [hpt]
      have hmeas : Measurable fun t : ℝ ↦ (Ioi (z' i)).indicator (1 : ℝ → ℝ)
          (c * ⟪u i, toLp 2 x⟫ + σ * t) :=
        (measurable_const.indicator measurableSet_Ioi).comp
          (measurable_const.add (measurable_const.mul measurable_id))
      rw [integral_pi_eval i hmeas, integral_indicator_affine_Ioi hσ]
    simp only [hin]
    exact (integral_pi_toLp (hqc i).measurable).symm
  have hEq2 : ∀ i, ∫ v, q i v ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      gaussianTail (1 / σ) * gaussianTail (z' i) + gaussianTail ((z' i - 1) / c) := by
    intro i
    have hT := stdGaussian_real_inner_gt (hu i) ((z' i - 1) / c)
    have hSi : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | (z' i - 1) / c < ⟪u i, v⟫} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hIi : Integrable ({v : EuclideanSpace ℝ (Fin d) | (z' i - 1) / c < ⟪u i, v⟫}.indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ)) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      (integrable_const 1).indicator hSi
    have hpt : ∀ v, q i v ^ 2 ≤ gaussianTail (1 / σ) * q i v +
        {v | (z' i - 1) / c < ⟪u i, v⟫}.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) v := by
      intro v
      by_cases hv : (z' i - 1) / c < ⟪u i, v⟫
      · have hmem : v ∈ {v : EuclideanSpace ℝ (Fin d) | (z' i - 1) / c < ⟪u i, v⟫} := hv
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
        have := mul_nonneg (gaussianTail_nonneg (1 / σ)) (hq0 i v)
        nlinarith [hq0 i v, hq1 i v]
      · have hmem : v ∉ {v : EuclideanSpace ℝ (Fin d) | (z' i - 1) / c < ⟪u i, v⟫} := hv
        rw [Set.indicator_of_notMem hmem, add_zero]
        have hle : 1 / σ ≤ (z' i - c * ⟪u i, v⟫) / σ := by
          refine div_le_div_of_nonneg_right ?_ hσ.le
          have : ⟪u i, v⟫ ≤ (z' i - 1) / c := not_lt.1 hv
          rw [le_div_iff₀ hc] at this
          linarith
        have hq : q i v ≤ gaussianTail (1 / σ) := antitone_gaussianTail hle
        nlinarith [hq0 i v]
    have hi1 : Integrable (fun v ↦ q i v ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      integrable_of_continuous_of_abs_le ((hqc i).pow 2) fun v ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hq0 i v) (hq1 i v)
    have hi2 : Integrable (fun v ↦ gaussianTail (1 / σ) * q i v +
        {v | (z' i - 1) / c < ⟪u i, v⟫}.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) v)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      ((hqi i).const_mul _).add hIi
    calc _ ≤ ∫ v, (gaussianTail (1 / σ) * q i v +
          {v | (z' i - 1) / c < ⟪u i, v⟫}.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) v)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := integral_mono hi1 hi2 hpt
      _ = _ := by
          rw [integral_add ((hqi i).const_mul _) hIi,
            integral_const_mul, integral_indicator_one hSi, hEq i, hT]
  have hpt : ∀ v, exp (-∑ i, q i v) - ∑ i, q i v ^ 2 ≤ ∏ i, (1 - q i v) := fun v ↦
    prod_one_sub_ge _ (fun i ↦ hq0 i v) fun i ↦ hq1 i v
  have hsumc : Continuous fun v ↦ ∑ i, q i v := continuous_finsetSum _ fun i _ ↦ hqc i
  have hsumi : Integrable (fun v ↦ ∑ i, q i v) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_finsetSum _ fun i _ ↦ hqi i
  have hexpi : Integrable (fun v ↦ exp (-∑ i, q i v)) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_of_continuous_of_abs_le (continuous_exp.comp hsumc.neg) fun v ↦ by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (by linarith [sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hq0 i v])
  have hsqi : ∀ i, Integrable (fun v ↦ q i v ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    fun i ↦ integrable_of_continuous_of_abs_le ((hqc i).pow 2) fun v ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hq0 i v) (hq1 i v)
  have hJ := exp_neg_integral_le hsumi hexpi
  rw [integral_finsetSum _ fun i _ ↦ hqi i] at hJ
  simp only [hEq] at hJ
  have hprodi : Integrable (fun v ↦ ∏ i, (1 - q i v)) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_of_continuous_of_abs_le
      (continuous_finsetProd _ fun i _ ↦ continuous_const.sub (hqc i)) fun v ↦ by
        rw [abs_of_nonneg (prod_nonneg fun i _ ↦ by linarith [hq1 i v])]
        exact prod_le_one₀ (fun i _ ↦ by linarith [hq1 i v]) fun i _ ↦ by linarith [hq0 i v]
  have hfin : ∫ v, (exp (-∑ i, q i v) - ∑ i, q i v ^ 2) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      ∫ v, ∏ i, (1 - q i v) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_mono (hexpi.sub (integrable_finsetSum _ fun i _ ↦ hsqi i)) hprodi hpt
  rw [integral_sub hexpi (integrable_finsetSum _ fun i _ ↦ hsqi i),
    integral_finsetSum _ fun i _ ↦ hsqi i] at hfin
  have hsum2 := sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hEq2 i
  rw [hmain]
  linarith

theorem inner_toLp_sum_elim_ofLp_zero {d n : ℕ} (v : EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ)
    (y : Fin n → ℝ) :
    ⟪(toLp 2 (Sum.elim (ofLp v) 0) : EuclideanSpace ℝ (Fin d ⊕ Fin n)), toLp 2 (Sum.elim x y)⟫ =
      ⟪v, toLp 2 x⟫ := by
  rw [inner_toLp_sum_elim, toLp_ofLp, inner_toLp_zero_left, add_zero]

theorem inner_toLp_sum_elim_zero_single {d n : ℕ} (i : Fin n) (x : Fin d → ℝ) (y : Fin n → ℝ) :
    ⟪(toLp 2 (Sum.elim 0 (Pi.single i 1)) : EuclideanSpace ℝ (Fin d ⊕ Fin n)),
      toLp 2 (Sum.elim x y)⟫ = y i := by
  rw [inner_toLp_sum_elim, inner_toLp_zero_left, inner_toLp_single, zero_add]

theorem measureReal_forall_inner_lt_sum_elim {d n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin d))
    (z : Fin n → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))).real
        {g | ∀ i, ⟪(toLp 2 (Sum.elim (ofLp (u i)) 0) : EuclideanSpace ℝ (Fin d ⊕ Fin n)), g⟫ <
          z i} =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, ⟪u i, x⟫ < z i} := by
  set S : Set (EuclideanSpace ℝ (Fin d ⊕ Fin n)) :=
    {g | ∀ i, ⟪(toLp 2 (Sum.elim (ofLp (u i)) 0) : EuclideanSpace ℝ (Fin d ⊕ Fin n)), g⟫ < z i}
    with hSdef
  set S' : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, ⟪u i, x⟫ < z i} with hS'def
  have hS : MeasurableSet S := by
    have : S = ⋂ i, {g | ⟪(toLp 2 (Sum.elim (ofLp (u i)) 0) :
        EuclideanSpace ℝ (Fin d ⊕ Fin n)), g⟫ < z i} := by
      ext g
      simp [hSdef]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (by fun_prop) measurable_const
  have hS' : MeasurableSet S' := by
    have : S' = ⋂ i, {x | ⟪u i, x⟫ < z i} := by
      ext x
      simp [hS'def]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (by fun_prop) measurable_const
  rw [← integral_indicator_one hS, ← integral_indicator_one hS',
    integral_stdGaussian_sum_elim (h := S.indicator 1) (measurable_one.indicator hS)
      (abs_indicator_one_le S),
    ← integral_pi_toLp (f := S'.indicator 1) (measurable_one.indicator hS')]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hpt : ∀ y : Fin n → ℝ, S.indicator 1 (toLp 2 (Sum.elim x y)) =
      S'.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (toLp 2 x) := by
    intro y
    have hmem : toLp 2 (Sum.elim x y) ∈ S ↔ toLp 2 x ∈ S' := by
      simp only [hSdef, hS'def, Set.mem_ofPred_eq, inner_toLp_sum_elim_ofLp_zero]
    by_cases h : toLp 2 x ∈ S'
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.2 h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun hh ↦ h (hmem.1 hh)]
  simp only [hpt]
  rw [integral_const]
  simp

theorem le_measureReal_forall_inner_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : ℝ, ∀ (d n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin d)) (z : Fin n → ℝ),
      (∀ i, ‖u i‖ = 1) → (∀ i, T ≤ z i) → ∑ i, gaussianTail (z i) ≤ 1 / ε →
      exp (-∑ i, gaussianTail (z i)) - ε ≤
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, ⟪u i, x⟫ < z i} := by
  classical
  set η : ℝ := ε ^ 2 / (16 * exp 1) with hη
  set s₁ : ℝ := ε ^ 2 / 32 with hs₁
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = 2 + 4 / ε ^ 2 + 13 / s₁ ^ 2 := ⟨_, rfl⟩
  refine ⟨T₀, fun d n u z hu hz hΛ ↦ ?_⟩
  have he : 0 < exp 1 := exp_pos 1
  have he3 : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε2le : ε ^ 2 ≤ ε := by nlinarith
  have hη0 : 0 < η := by positivity
  have h4eη : 4 * exp 1 * η = ε ^ 2 / 4 := by
    rw [hη]
    field_simp
    ring
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith [add_one_le_exp (1 : ℝ)]
  have hs0 : 0 < s₁ := by positivity
  have hs1 : s₁ ≤ 1 := by
    rw [hs₁]
    nlinarith
  have hA4 : 0 ≤ 4 / ε ^ 2 := by positivity
  have hA13 : 0 ≤ 13 / s₁ ^ 2 := by positivity
  have hz2 : ∀ i, 2 ≤ z i := fun i ↦ by linarith [hz i]
  have hzs : ∀ i, 13 ≤ s₁ ^ 2 * z i := fun i ↦ by
    have h : 13 / s₁ ^ 2 ≤ z i := by linarith [hz i]
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  set Λ : ℝ := ∑ i, gaussianTail (z i) with hΛdef
  have hΛ0 : 0 ≤ Λ := sum_nonneg fun i _ ↦ gaussianTail_nonneg _
  set a : Fin n → EuclideanSpace ℝ (Fin d ⊕ Fin n) := fun i ↦
    toLp 2 (Sum.elim (ofLp (u i)) 0) with ha_def
  set b : Fin n → EuclideanSpace ℝ (Fin d ⊕ Fin n) := fun i ↦
    toLp 2 (Sum.elim 0 (Pi.single i 1)) with hb_def
  have hax : ∀ i x y, ⟪a i, toLp 2 (Sum.elim x y)⟫ = ⟪u i, toLp 2 x⟫ := fun i x y ↦
    inner_toLp_sum_elim_ofLp_zero (u i) x y
  have hbx : ∀ i x y, ⟪b i, toLp 2 (Sum.elim x y)⟫ = y i := fun i x y ↦
    inner_toLp_sum_elim_zero_single i x y
  have hab : ∀ i j, ⟪a i, b j⟫ = 0 := fun i j ↦
    (hax i 0 (Pi.single j 1)).trans (inner_toLp_zero_right _)
  have hbb : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0 := fun i j ↦
    (hbx i 0 (Pi.single j 1)).trans (by rw [Pi.single_apply])
  have haa : ∀ i j, ⟪a i, a j⟫ = ⟪u i, u j⟫ := fun i j ↦
    (hax i (ofLp (u j)) 0).trans (by rw [toLp_ofLp])
  have ha1 : ∀ i, ‖a i‖ = 1 := fun i ↦ norm_eq_one_of_inner_self (by
    rw [haa, real_inner_self_eq_norm_sq, hu i, one_pow])
  have hσ : 0 < sin s₁ := sin_pos_of_pos_of_lt_pi hs0 (by linarith [pi_gt_three])
  have hc : 0 < cos s₁ := by
    have := one_sub_sq_div_two_le_cos (x := s₁)
    nlinarith
  have hwx : ∀ i x y, ⟪cos s₁ • a i + sin s₁ • b i, toLp 2 (Sum.elim x y)⟫ =
      cos s₁ * ⟪u i, toLp 2 x⟫ + sin s₁ * y i := fun i x y ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hax, hbx]
  have hw1 : ∀ i, ‖cos s₁ • a i + sin s₁ • b i‖ = 1 := fun i ↦ norm_eq_one_of_inner_self (by
    rw [inner_orthonormal_pair hab hbb, ite_eq_left rfl, haa, real_inner_self_eq_norm_sq, hu i,
      one_pow, mul_one, mul_one]
    linear_combination sin_sq_add_cos_sq s₁)
  have hδ : ∀ i, 0 ≤ η / z i ∧ η / z i ≤ 1 / 2 := fun i ↦ by
    have hz0 : 0 < z i := by linarith [hz2 i]
    refine ⟨div_nonneg hη0.le hz0.le, ?_⟩
    rw [div_le_iff₀ hz0]
    linarith [hz2 i]
  have hA : ∀ i, gaussianTail (z i - η / z i) ≤
      gaussianTail (z i) + 4 * exp 1 * η * gaussianTail (z i) := fun i ↦ by
    have hz0 : 0 < z i := by linarith [hz2 i]
    have h1 := gaussianTail_sub_le (hδ i).1 (by linarith [(hδ i).2, hz2 i])
    have hmem : z i - η / z i ∈ Icc (z i - η / z i) (z i) := ⟨le_rfl, by linarith [(hδ i).1]⟩
    have h2 := phi_div_le_of_mem (hz2 i) hη0.le hη1 hmem
    have ht0 : 0 < z i - η / z i := by linarith [(hδ i).2, hz2 i]
    have h3 : η / z i * phi (z i - η / z i) ≤ η * (phi (z i - η / z i) / (z i - η / z i)) := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_left (mul_nonneg hη0.le (phi_nonneg _)) ht0
        (by linarith [(hδ i).1])
    have h4 : η * (phi (z i - η / z i) / (z i - η / z i)) ≤ η * (4 * exp 1 * gaussianTail (z i)) :=
      mul_le_mul_of_nonneg_left h2 hη0.le
    linarith
  set Λ' : ℝ := ∑ i, gaussianTail (z i - η / z i) with hΛ'def
  have hΛ'0 : 0 ≤ Λ' := sum_nonneg fun i _ ↦ gaussianTail_nonneg _
  have hΛ' : Λ' ≤ Λ + 4 * exp 1 * η * Λ := by
    have h := sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hA i
    rw [sum_add_distrib, ← mul_sum] at h
    exact h
  have hηΛ : 4 * exp 1 * η * Λ ≤ ε / 4 := by
    calc 4 * exp 1 * η * Λ ≤ 4 * exp 1 * η * (1 / ε) :=
          mul_le_mul_of_nonneg_left hΛ (by positivity)
      _ = ε / 4 := by
          rw [h4eη]
          field_simp
  have hB : exp (-Λ) - 4 * exp 1 * η * Λ ≤ exp (-Λ') := by
    set D := 4 * exp 1 * η * Λ with hD
    have hD0 : 0 ≤ D := by positivity
    have h1 : exp (-(Λ + D)) ≤ exp (-Λ') := exp_le_exp.2 (by linarith)
    have h2 : exp (-(Λ + D)) = exp (-Λ) * exp (-D) := by rw [← exp_add]; ring_nf
    have h3 : 1 - D ≤ exp (-D) := by linarith [add_one_le_exp (-D)]
    have h4 : exp (-Λ) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h5 : exp (-Λ) * (1 - D) ≤ exp (-Λ) * exp (-D) :=
      mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    have h6 : exp (-Λ) * D ≤ D := mul_le_of_le_one_left hD0 h4
    nlinarith
  have hcos : cos s₁ ≤ 1 - s₁ ^ 2 / 5 := by
    have h1 := cos_le_one_sub_mul_cos_sq (x := s₁)
      (by rw [abs_of_pos hs0]; linarith [pi_gt_three])
    have hπ : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_gt_three]
    have h2 : 1 / 5 ≤ 2 / π ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg s₁)]
  have hD : ∀ i, gaussianTail ((z i - η / z i - 1) / cos s₁) ≤ exp (-T₀) * gaussianTail (z i) :=
    fun i ↦ by
      have hz0 : 0 < z i := by linarith [hz2 i]
      have hge : z i + 1 ≤ (z i - η / z i - 1) / cos s₁ := by
        rw [le_div_iff₀ hc]
        have h1 : cos s₁ * (z i + 1) ≤ (1 - s₁ ^ 2 / 5) * (z i + 1) :=
          mul_le_mul_of_nonneg_right hcos (by linarith)
        have h2 : (1 - s₁ ^ 2 / 5) * (z i + 1) = z i + 1 - s₁ ^ 2 * z i / 5 - s₁ ^ 2 / 5 := by
          ring
        linarith [(hδ i).2, hzs i, sq_nonneg s₁]
      calc gaussianTail ((z i - η / z i - 1) / cos s₁) ≤ gaussianTail (z i + 1) :=
            antitone_gaussianTail hge
        _ ≤ exp (-(z i * 1)) * gaussianTail (z i) := gaussianTail_add_le zero_le_one
        _ ≤ exp (-T₀) * gaussianTail (z i) :=
            mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith [hz i]))
              (gaussianTail_nonneg _)
  have hT4 : 4 / ε ^ 2 ≤ T₀ := by rw [hT₀]; linarith
  have hexpT : exp (-T₀) ≤ ε ^ 2 / 4 := by
    have hT0 : 0 < T₀ := by rw [hT₀]; linarith
    have h1 : exp (-T₀) * T₀ ≤ 1 := by
      have := add_one_le_exp T₀
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      linarith
    have h4 : 0 < 4 / ε ^ 2 := by positivity
    have h2 : exp (-T₀) * (4 / ε ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hT4 (exp_pos _).le).trans h1
    rw [← le_div_iff₀ h4, one_div_div] at h2
    exact h2
  have hsum : ∑ i, (gaussianTail (1 / sin s₁) * gaussianTail (z i - η / z i) +
      gaussianTail ((z i - η / z i - 1) / cos s₁)) ≤ s₁ * Λ + exp (-T₀) * Λ := by
    rw [sum_add_distrib, ← mul_sum]
    have hG : gaussianTail (1 / sin s₁) ≤ s₁ / 2 := by
      have h := gaussianTail_le_half_div (one_div_pos.2 hσ)
      have e : 1 / (2 * (1 / sin s₁)) = sin s₁ / 2 := by field_simp
      rw [e] at h
      linarith [sin_le hs0.le]
    have hΛ'2 : Λ' ≤ 2 * Λ := by
      have h1 : 4 * exp 1 * η ≤ 1 := by rw [h4eη]; nlinarith
      have h2 : 4 * exp 1 * η * Λ ≤ Λ := mul_le_of_le_one_left hΛ0 h1
      linarith
    have h1 : gaussianTail (1 / sin s₁) * Λ' ≤ s₁ / 2 * (2 * Λ) :=
      mul_le_mul hG hΛ'2 hΛ'0 (by positivity)
    have h2 : ∑ i, gaussianTail ((z i - η / z i - 1) / cos s₁) ≤ exp (-T₀) * Λ := by
      rw [hΛdef, mul_sum]
      exact sum_le_sum fun i _ ↦ hD i
    linarith
  have hk2 : s₁ * Λ ≤ ε / 4 := by
    calc s₁ * Λ ≤ s₁ * (1 / ε) := mul_le_mul_of_nonneg_left hΛ hs0.le
      _ = ε / 32 := by
          rw [hs₁]
          field_simp
      _ ≤ ε / 4 := by linarith
  have hk3 : exp (-T₀) * Λ ≤ ε / 4 := by
    calc exp (-T₀) * Λ ≤ ε ^ 2 / 4 * (1 / ε) := mul_le_mul hexpT hΛ hΛ0 (by positivity)
      _ = ε / 4 := by
          field_simp
  have hk4 : 32 * exp 1 * s₁ ^ 2 * Λ ^ 2 ≤ ε / 4 := by
    calc 32 * exp 1 * s₁ ^ 2 * Λ ^ 2 ≤ 32 * exp 1 * s₁ ^ 2 * (1 / ε) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ0 hΛ 2) (by positivity)
      _ = exp 1 * ε ^ 2 / 32 := by
          rw [hs₁]
          field_simp
      _ ≤ ε / 4 := by
          have h1 : exp 1 * ε ^ 2 ≤ 3 * ε ^ 2 := mul_le_mul_of_nonneg_right he3.le hε2.le
          linarith only [h1, hε2le, hε0]
  have hI := measureReal_forall_inner_le_sub_le_measureReal_forall_inner_lt a b ha1 hab hbb z hz2
    hη0 hη1 hs0 hs1
  have hM : (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin n))).real {x | ∀ i, ⟪a i, x⟫ < z i} =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, ⟪u i, x⟫ < z i} :=
    measureReal_forall_inner_lt_sum_elim u z
  have hN := exp_neg_sum_gaussianTail_sub_le_measureReal_forall_inner_le u hu
    (fun i ↦ cos s₁ • a i + sin s₁ • b i) hw1 hc hσ hwx (fun i ↦ z i - η / z i)
  beta_reduce at hN
  rw [← hΛ'def] at hN
  rw [← hM]
  linarith only [hI, hN, hB, hsum, hηΛ, hk2, hk3, hk4]

theorem measureReal_exists_lt_inner_le :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ (d n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin d))
      (z : Fin n → ℝ), (∀ i, ‖u i‖ = 1) → (∀ i, T ≤ z i) →
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∃ i, z i < ⟪u i, x⟫} ≤
        1 - Real.exp (-∑ i, gaussianTail (z i)) + ε := by
  intro ε hε
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨T, hT⟩ := le_measureReal_forall_inner_lt hε' (min_le_right ε 1)
  refine ⟨T, fun d n u z hu hz ↦ ?_⟩
  set Λ : ℝ := ∑ i, gaussianTail (z i) with hΛdef
  have hΛ0 : 0 ≤ Λ := sum_nonneg fun i _ ↦ gaussianTail_nonneg _
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, ⟪u i, x⟫ ≤ z i} with hSdef
  have hS : MeasurableSet S := by
    have : S = ⋂ i, {x | ⟪u i, x⟫ ≤ z i} := by
      ext x
      simp [hSdef]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  have hcompl : {x : EuclideanSpace ℝ (Fin d) | ∃ i, z i < ⟪u i, x⟫} = Sᶜ := by
    ext x
    simp [hSdef]
  have huniv : (stdGaussian (EuclideanSpace ℝ (Fin d))).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [hcompl, measureReal_compl hS, huniv]
  have hmin : min ε 1 ≤ ε := min_le_left ε 1
  by_cases hΛ : Λ ≤ 1 / min ε 1
  · have h1 := hT d n u z hu hz hΛ
    have h2 : (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | ∀ i, ⟪u i, x⟫ < z i} ≤
        (stdGaussian (EuclideanSpace ℝ (Fin d))).real S :=
      measureReal_mono fun x hx i ↦ (hx i).le
    linarith
  · replace hΛ := not_le.1 hΛ
    have h4 : exp (-Λ) ≤ exp (-(1 / min ε 1)) := exp_le_exp.2 (by linarith)
    have h5 : exp (-(1 / min ε 1)) ≤ min ε 1 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) hε']
      have := add_one_le_exp (1 / min ε 1)
      rw [← one_div]
      linarith
    have h6 : 0 ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real S := measureReal_nonneg
    linarith

end B0124
