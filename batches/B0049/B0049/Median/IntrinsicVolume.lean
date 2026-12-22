module

public import B0049.Cone.SupportFunction
public import B0049.Statements.Main
public import B0049.OneDim.Ratio
public import B0049.OneDim.Constants

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
theorem firstIntrinsicVolume_def {k : ℕ} (x : Fin k → E) :
    firstIntrinsicVolume x = √(2 * π) * ∫ g, supportFun x g ∂stdGaussian E :=
  rfl

section Sup

variable {k : ℕ} [NeZero k]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem supportFun_zero (g : E) : supportFun (fun _ : Fin k ↦ (0 : E)) g = 0 :=
  le_antisymm ((supportFun_le_iff _ _ _).2 fun i ↦ by simp)
    (by simpa using inner_le_supportFun (fun _ : Fin k ↦ (0 : E)) g 0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_supportFun_sub_le (x y : Fin k → E) (g : E) :
    |supportFun x g - supportFun y g| ≤ (∑ i, ‖x i - y i‖) * ‖g‖ := by
  have key : ∀ x y : Fin k → E, supportFun x g ≤ supportFun y g + (∑ i, ‖x i - y i‖) * ‖g‖ := by
    intro x y
    rw [supportFun_le_iff]
    intro i
    have h1 := inner_le_supportFun y g i
    have h2 : ⟪x i, g⟫ - ⟪y i, g⟫ ≤ ‖x i - y i‖ * ‖g‖ := by
      rw [← inner_sub_left]
      exact real_inner_le_norm _ _
    have h3 : ‖x i - y i‖ ≤ ∑ j, ‖x j - y j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j - y j)) (Finset.mem_univ i)
    nlinarith [norm_nonneg g]
  rw [abs_sub_le_iff]
  constructor
  · linarith [key x y]
  · have h := key y x
    have e : ∑ i, ‖y i - x i‖ = ∑ i, ‖x i - y i‖ :=
      Finset.sum_congr rfl fun i _ ↦ norm_sub_rev _ _
    rw [e] at h
    linarith

theorem integrable_supportFun (x : Fin k → E) : Integrable (supportFun x) (stdGaussian E) := by
  have hn : Integrable (fun g : E ↦ ‖g‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  refine (hn.const_mul (∑ i, ‖x i‖)).mono' (continuous_supportFun x).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  have h := abs_supportFun_sub_le x (fun _ ↦ 0) g
  simp only [sub_zero, supportFun_zero] at h
  exact h

theorem abs_firstIntrinsicVolume_sub_le (x y : Fin k → E) :
    |firstIntrinsicVolume x - firstIntrinsicVolume y| ≤
      √(2 * π) * (∫ g, ‖g‖ ∂stdGaussian E) * ∑ i, ‖x i - y i‖ := by
  have hn : Integrable (fun g : E ↦ ‖g‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  simp only [firstIntrinsicVolume_def]
  rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.2 (by positivity)),
    ← integral_sub (integrable_supportFun x) (integrable_supportFun y), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc |∫ g, (supportFun x g - supportFun y g) ∂stdGaussian E|
      ≤ ∫ g, |supportFun x g - supportFun y g| ∂stdGaussian E := abs_integral_le_integral_abs
    _ ≤ ∫ g, (∑ i, ‖x i - y i‖) * ‖g‖ ∂stdGaussian E :=
        integral_mono_of_nonneg (ae_of_all _ fun g ↦ abs_nonneg _) (hn.const_mul _)
          (ae_of_all _ fun g ↦ abs_supportFun_sub_le x y g)
    _ = (∫ g, ‖g‖ ∂stdGaussian E) * ∑ i, ‖x i - y i‖ := by
        rw [integral_const_mul]
        ring

theorem continuous_firstIntrinsicVolume :
    Continuous (fun x : Fin k → E ↦ firstIntrinsicVolume x) := by
  have hC : 0 ≤ √(2 * π) * ∫ g, ‖g‖ ∂stdGaussian E :=
    mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun g ↦ norm_nonneg g)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨(√(2 * π) * ∫ g, ‖g‖ ∂stdGaussian E) * k,
    mul_nonneg hC (Nat.cast_nonneg k)⟩) fun x y ↦ ?_).continuous
  rw [Real.dist_eq]
  refine (abs_firstIntrinsicVolume_sub_le x y).trans ?_
  show _ ≤ (√(2 * π) * (∫ g, ‖g‖ ∂stdGaussian E) * k) * dist x y
  rw [mul_assoc _ (k : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hC
  calc ∑ i, ‖x i - y i‖ ≤ ∑ _i : Fin k, dist x y :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← dist_eq_norm]
          exact dist_le_pi_dist x y i
    _ = k * dist x y := by simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem supportFun_add_const (x : Fin k → E) (c g : E) :
    supportFun (fun i ↦ x i + c) g = supportFun x g + ⟪c, g⟫ := by
  apply le_antisymm
  · rw [supportFun_le_iff]
    intro i
    rw [inner_add_left]
    linarith [inner_le_supportFun x g i]
  · have h : supportFun x g ≤ supportFun (fun i ↦ x i + c) g - ⟪c, g⟫ := by
      rw [supportFun_le_iff]
      intro i
      have := inner_le_supportFun (fun i ↦ x i + c) g i
      simp only [inner_add_left] at this
      linarith
    linarith

theorem firstIntrinsicVolume_add_const (x : Fin k → E) (c : E) :
    firstIntrinsicVolume (fun i ↦ x i + c) = firstIntrinsicVolume x := by
  have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  simp only [firstIntrinsicVolume_def]
  congr 1
  simp_rw [supportFun_add_const]
  rw [integral_add (integrable_supportFun x) (hid.const_inner c), integral_inner hid c,
    integral_id_stdGaussian, inner_zero_right, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem supportFun_smul (x : Fin k → E) {t : ℝ} (ht : 0 ≤ t) (g : E) :
    supportFun (fun i ↦ t • x i) g = t * supportFun x g := by
  rcases ht.eq_or_lt with rfl | ht
  · simp only [zero_smul, zero_mul]
    exact supportFun_zero g
  apply le_antisymm
  · rw [supportFun_le_iff]
    intro i
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFun x g i) ht.le
  · have h : supportFun x g ≤ t⁻¹ * supportFun (fun i ↦ t • x i) g := by
      rw [supportFun_le_iff]
      intro i
      have := inner_le_supportFun (fun i ↦ t • x i) g i
      simp only [real_inner_smul_left] at this
      rw [le_inv_mul_iff₀ ht]
      exact this
    calc t * supportFun x g ≤ t * (t⁻¹ * supportFun (fun i ↦ t • x i) g) :=
          mul_le_mul_of_nonneg_left h ht.le
      _ = supportFun (fun i ↦ t • x i) g := by rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

omit [BorelSpace E] in
theorem firstIntrinsicVolume_smul (x : Fin k → E) {t : ℝ} (ht : 0 ≤ t) :
    firstIntrinsicVolume (fun i ↦ t • x i) = t * firstIntrinsicVolume x := by
  simp only [firstIntrinsicVolume_def]
  simp_rw [supportFun_smul x ht]
  rw [integral_const_mul]
  ring

theorem integral_abs_inner (v : E) : ∫ g, |⟪v, g⟫| ∂stdGaussian E = ‖v‖ / √(π / 2) := by
  rw [integral_comp_inner v (ψ := fun t ↦ |t|) continuous_abs.stronglyMeasurable]
  simp only [abs_mul, abs_norm]
  rw [integral_const_mul, integral_abs_gaussianReal]
  ring

theorem dist_le_firstIntrinsicVolume (x : Fin k → E) (i l : Fin k) :
    ‖x i - x l‖ ≤ firstIntrinsicVolume x := by
  have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  have hm : ∀ g, (⟪x i, g⟫ + ⟪x l, g⟫) / 2 + |⟪x i - x l, g⟫| / 2 ≤ supportFun x g := by
    intro g
    rw [inner_sub_left]
    have h1 := inner_le_supportFun x g i
    have h2 := inner_le_supportFun x g l
    rcases le_total ⟪x l, g⟫ ⟪x i, g⟫ with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.2 h)]
      linarith
  have hI1 : Integrable (fun g ↦ (⟪x i, g⟫ + ⟪x l, g⟫) / 2) (stdGaussian E) :=
    ((hid.const_inner _).add (hid.const_inner _)).div_const 2
  have hI2 : Integrable (fun g ↦ |⟪x i - x l, g⟫| / 2) (stdGaussian E) :=
    (hid.const_inner _).abs.div_const 2
  have hI : Integrable (fun g ↦ (⟪x i, g⟫ + ⟪x l, g⟫) / 2 + |⟪x i - x l, g⟫| / 2)
      (stdGaussian E) := hI1.add hI2
  have hle := integral_mono hI (integrable_supportFun x) hm
  have hA : Integrable (fun g ↦ ⟪x i, g⟫ + ⟪x l, g⟫) (stdGaussian E) :=
    (hid.const_inner _).add (hid.const_inner _)
  rw [integral_add hI1 hI2, integral_div, integral_div, integral_add (hid.const_inner _)
    (hid.const_inner _), integral_inner hid, integral_inner hid, integral_id_stdGaussian,
    inner_zero_right, inner_zero_right, integral_abs_inner] at hle
  simp only [firstIntrinsicVolume_def]
  rw [sqrt_two_pi_eq]
  have hκ0 := sqrt_pi_div_two_pos
  have h2 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * √(π / 2))
  calc ‖x i - x l‖ = 2 * √(π / 2) * ((0 + 0) / 2 + ‖x i - x l‖ / √(π / 2) / 2) := by
        field_simp
        ring
    _ ≤ _ := h2

theorem firstIntrinsicVolume_nonneg (x : Fin k → E) : 0 ≤ firstIntrinsicVolume x :=
  (norm_nonneg _).trans (dist_le_firstIntrinsicVolume x 0 0)

end Sup

theorem max_sub_min_le (a b c : ℝ) :
    max a (max b c) - min a (min b c) ≤ (|a - b| + |b - c| + |c - a|) / 2 := by
  have hM : max a (max b c) = a ∨ max a (max b c) = b ∨ max a (max b c) = c := by
    rcases max_choice a (max b c) with h | h
    · exact Or.inl h
    · rcases max_choice b c with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  have hm : min a (min b c) = a ∨ min a (min b c) = b ∨ min a (min b c) = c := by
    rcases min_choice a (min b c) with h | h
    · exact Or.inl h
    · rcases min_choice b c with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  rcases hM with h | h | h <;> rcases hm with h' | h' | h' <;> rw [h, h'] <;>
    linarith [le_abs_self (a - b), neg_abs_le (a - b), le_abs_self (b - c), neg_abs_le (b - c),
      le_abs_self (c - a), neg_abs_le (c - a)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem supportFun_three (y : Fin 3 → E) (g : E) :
    supportFun y g = max ⟪y 0, g⟫ (max ⟪y 1, g⟫ ⟪y 2, g⟫) := by
  apply le_antisymm
  · rw [supportFun_le_iff]
    intro t
    fin_cases t <;> simp
  · exact max_le (inner_le_supportFun y g 0)
      (max_le (inner_le_supportFun y g 1) (inner_le_supportFun y g 2))

theorem integral_comp_neg_stdGaussian {f : E → ℝ} (hf : Continuous f) :
    ∫ g, f (-g) ∂stdGaussian E = ∫ g, f g ∂stdGaussian E := by
  have h := integral_map (μ := stdGaussian E) (φ := fun x : E ↦ -x)
    measurable_neg.aemeasurable (f := f) hf.aestronglyMeasurable
  rw [stdGaussian_map_neg] at h
  exact h.symm

theorem firstIntrinsicVolume_le_three {k : ℕ} [NeZero k] (y : Fin 3 → E) (β : Fin k → Fin 3) :
    firstIntrinsicVolume (fun i ↦ y (β i)) ≤ (‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) / 2 := by
  have hid : Integrable (fun g : E ↦ g) (stdGaussian E) := IsGaussian.integrable_id
  have hκ0 := sqrt_pi_div_two_pos
  have hle : ∀ g, supportFun (fun i ↦ y (β i)) g ≤ supportFun y g := fun g ↦
    (supportFun_le_iff _ _ _).2 fun i ↦ inner_le_supportFun y g (β i)
  have h1 := integral_mono (integrable_supportFun _) (integrable_supportFun y) hle
  have hneg : ∫ g, supportFun (fun j ↦ -y j) g ∂stdGaussian E =
      ∫ g, supportFun y g ∂stdGaussian E := by
    have e : ∀ g, supportFun (fun j ↦ -y j) g = supportFun y (-g) := by
      intro g
      rw [supportFun_three, supportFun_three]
      simp only [inner_neg_left, inner_neg_right]
    simp_rw [e]
    exact integral_comp_neg_stdGaussian (continuous_supportFun y)
  have hdiff : ∀ g, supportFun y g + supportFun (fun j ↦ -y j) g ≤
      (|⟪y 0 - y 1, g⟫| + |⟪y 1 - y 2, g⟫| + |⟪y 2 - y 0, g⟫|) / 2 := by
    intro g
    have h := max_sub_min_le ⟪y 0, g⟫ ⟪y 1, g⟫ ⟪y 2, g⟫
    rw [supportFun_three, supportFun_three]
    simp only [inner_neg_left, inner_sub_left]
    have e : max (-⟪y 0, g⟫) (max (-⟪y 1, g⟫) (-⟪y 2, g⟫)) =
        -min ⟪y 0, g⟫ (min ⟪y 1, g⟫ ⟪y 2, g⟫) := by
      rw [max_neg_neg, max_neg_neg]
    rw [e]
    linarith
  have ha : Integrable (fun g ↦ |⟪y 0 - y 1, g⟫|) (stdGaussian E) := (hid.const_inner _).abs
  have hb : Integrable (fun g ↦ |⟪y 1 - y 2, g⟫|) (stdGaussian E) := (hid.const_inner _).abs
  have hc : Integrable (fun g ↦ |⟪y 2 - y 0, g⟫|) (stdGaussian E) := (hid.const_inner _).abs
  have hab : Integrable (fun g ↦ |⟪y 0 - y 1, g⟫| + |⟪y 1 - y 2, g⟫|) (stdGaussian E) :=
    ha.add hb
  have habc : Integrable (fun g ↦ |⟪y 0 - y 1, g⟫| + |⟪y 1 - y 2, g⟫| + |⟪y 2 - y 0, g⟫|)
      (stdGaussian E) := hab.add hc
  have hI3 : Integrable (fun g ↦ (|⟪y 0 - y 1, g⟫| + |⟪y 1 - y 2, g⟫| + |⟪y 2 - y 0, g⟫|) / 2)
      (stdGaussian E) := habc.div_const 2
  have hS : Integrable (fun g ↦ supportFun y g + supportFun (fun j ↦ -y j) g) (stdGaussian E) :=
    (integrable_supportFun y).add (integrable_supportFun _)
  have h2 := integral_mono hS hI3 hdiff
  rw [integral_add (integrable_supportFun y) (integrable_supportFun _), hneg, integral_div,
    integral_add hab hc, integral_add ha hb, integral_abs_inner, integral_abs_inner,
    integral_abs_inner] at h2
  simp only [firstIntrinsicVolume_def]
  rw [sqrt_two_pi_eq]
  have h3 : 2 * √(π / 2) * ∫ g, supportFun (fun i ↦ y (β i)) g ∂stdGaussian E ≤
      2 * √(π / 2) * ∫ g, supportFun y g ∂stdGaussian E :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : 2 * √(π / 2) * ∫ g, supportFun y g ∂stdGaussian E ≤
      (‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) / 2 := by
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ √(π / 2))
    have e : √(π / 2) * ((‖y 0 - y 1‖ / √(π / 2) + ‖y 1 - y 2‖ / √(π / 2) +
        ‖y 2 - y 0‖ / √(π / 2)) / 2) = (‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) / 2 := by
      field_simp
    rw [e] at h5
    linarith
  linarith

end B0049
