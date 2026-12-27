module

public import B0142.Recovery.Projection
public import B0142.Sharp.Euclidean

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def orthonormalCoordinates {k : ℕ} (e : Fin k → H) :
    H →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ innerSL ℝ (e j))

theorem orthonormalCoordinates_apply {k : ℕ} (e : Fin k → H) (v : H) (j : Fin k) :
    orthonormalCoordinates e v j = ⟪e j, v⟫ := by
  simp [orthonormalCoordinates]

theorem inner_orthonormalCoordinates {k : ℕ} (e : Fin k → H) (u w : H) :
    ⟪orthonormalCoordinates e u, orthonormalCoordinates e w⟫ = ∑ j, ⟪e j, u⟫ * ⟪e j, w⟫ := by
  rw [inner_euclidean_eq]
  simp only [orthonormalCoordinates_apply]

theorem norm_orthonormalCoordinates_le {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) (v : H) :
    ‖orthonormalCoordinates e v‖ ≤ ‖v‖ := by
  have h : ‖orthonormalCoordinates e v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [orthonormalCoordinates_apply]
    exact sum_inner_sq_le_norm_sq he v
  nlinarith [norm_nonneg (orthonormalCoordinates e v), norm_nonneg v]

theorem inner_eq_sum_add_inner_sub {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) (u w : H) :
    ⟪u, w⟫ = ∑ j, ⟪e j, u⟫ * ⟪e j, w⟫ +
      ⟪u - ∑ j, ⟪e j, u⟫ • e j, w - ∑ j, ⟪e j, w⟫ • e j⟫ := by
  have h1 : ∀ x y : H, ⟪∑ j, ⟪e j, x⟫ • e j, y⟫ = ∑ j, ⟪e j, x⟫ * ⟪e j, y⟫ := fun x y ↦ by
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
  have h2 : ∀ x y : H, ⟪∑ j, ⟪e j, x⟫ • e j, ∑ j, ⟪e j, y⟫ • e j⟫ =
      ∑ j, ⟪e j, x⟫ * ⟪e j, y⟫ := fun x y ↦ by
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [he.inner_right_fintype]
  have h3 : ∀ x y : H, ⟪x, ∑ j, ⟪e j, y⟫ • e j⟫ = ∑ j, ⟪e j, x⟫ * ⟪e j, y⟫ := fun x y ↦ by
    rw [real_inner_comm, h1]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h2, h1, h3]
  ring

variable [CompleteSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem integral_prod_inner_eq {F : Ω → H} (hF : StronglyMeasurable F) {C : ℝ}
    (hFC : ∀ ω, ‖F ω‖ ≤ C) :
    ∫ z, ⟪F z.1, F z.2⟫ ∂(P.prod P) = ‖∫ ω, F ω ∂P‖ ^ 2 := by
  have hFi : Integrable F P := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFC)
  have hint : Integrable (fun z : Ω × Ω ↦ ⟪F z.1, F z.2⟫) (P.prod P) :=
    Integrable.of_bound ((hF.comp_measurable measurable_fst).inner
      (hF.comp_measurable measurable_snd)).aestronglyMeasurable (C * C)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hFC _) (hFC _) (norm_nonneg _)
          ((norm_nonneg _).trans (hFC z.1))))
  rw [integral_prod _ hint]
  simp_rw [integral_inner hFi]
  have e : ∀ ω, ⟪F ω, ∫ ω', F ω' ∂P⟫ = ⟪∫ ω', F ω' ∂P, F ω⟫ := fun ω ↦ real_inner_comm _ _
  simp_rw [e, integral_inner hFi, real_inner_self_eq_norm_sq]

theorem covarianceHSNorm_orthonormalCoordinates_le {k : ℕ} {e : Fin k → H}
    (he : Orthonormal ℝ e) {V : Ω → H} (hV : StronglyMeasurable V) {C : ℝ}
    (hVC : ∀ ω, ‖V ω‖ ≤ C) :
    covarianceHSNorm P (fun ω ↦ orthonormalCoordinates e (V ω)) ≤ covarianceHSNorm P V := by
  have hVi : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable C (ae_of_all _ hVC)
  have hAV : StronglyMeasurable fun ω ↦ orthonormalCoordinates e (V ω) :=
    (orthonormalCoordinates e).continuous.comp_stronglyMeasurable hV
  have hAC : ∀ ω, ‖orthonormalCoordinates e (V ω)‖ ≤ C := fun ω ↦
    (norm_orthonormalCoordinates_le he _).trans (hVC ω)
  have hAc : ∫ x, orthonormalCoordinates e (V x) ∂P = orthonormalCoordinates e (∫ x, V x ∂P) :=
    (orthonormalCoordinates e).integral_comp_comm hVi
  have h1 : covarianceHSNorm P (fun ω ↦ orthonormalCoordinates e (V ω)) ^ 2 =
      ∫ z, ⟪orthonormalCoordinates e (V z.1) - ∫ x, orthonormalCoordinates e (V x) ∂P,
        orthonormalCoordinates e (V z.2) - ∫ x, orthonormalCoordinates e (V x) ∂P⟫ ^ 2
          ∂(P.prod P) := covarianceHSNorm_sq_eq hAV hAC
  have h2 := covarianceHSNorm_sq_eq (P := P) hV hVC
  rw [hAc] at h1
  set c := ∫ x, V x ∂P with hc
  have hsub : ∀ x : H, orthonormalCoordinates e x - orthonormalCoordinates e c =
      orthonormalCoordinates e (x - c) := fun x ↦ (map_sub _ _ _).symm
  simp_rw [hsub, inner_orthonormalCoordinates] at h1
  have hcC : ‖c‖ ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hVC)
    rwa [probReal_univ, mul_one] at this
  have hW : ∀ ω, ‖V ω - c‖ ≤ C + C := fun ω ↦ (norm_sub_le _ _).trans (add_le_add (hVC ω) hcC)
  have hC0 : ∀ ω, 0 ≤ C + C := fun ω ↦ (norm_nonneg _).trans (hW ω)
  have hWm : StronglyMeasurable fun ω ↦ V ω - c := hV.sub stronglyMeasurable_const
  set q : H → H := fun x ↦ x - ∑ j, ⟪e j, x⟫ • e j with hq
  have hqc : Continuous q := continuous_id.sub (continuous_finsetSum _ fun j _ ↦
    (continuous_const.inner continuous_id).smul continuous_const)
  have hqn : ∀ x, ‖q x‖ ≤ (1 + k) * ‖x‖ := fun x ↦ by
    calc ‖q x‖ ≤ ‖x‖ + ‖∑ j, ⟪e j, x⟫ • e j‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ∑ j, ‖⟪e j, x⟫ • e j‖ := by
          have := norm_sum_le Finset.univ (fun j ↦ ⟪e j, x⟫ • e j)
          linarith
      _ ≤ ‖x‖ + ∑ _j : Fin k, ‖x‖ := by
          have : ∑ j, ‖⟪e j, x⟫ • e j‖ ≤ ∑ _j : Fin k, ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, he.1 j, mul_one, Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans (by rw [he.1 j, one_mul])
          linarith
      _ = (1 + k) * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have han : ∀ j ω, |⟪e j, V ω - c⟫| ≤ C + C := fun j ω ↦
    (abs_real_inner_le_norm _ _).trans (by rw [he.1 j, one_mul]; exact hW ω)
  have ham : ∀ j, StronglyMeasurable fun ω ↦ ⟪e j, V ω - c⟫ := fun j ↦
    stronglyMeasurable_const.inner hWm
  have hFm : ∀ j, StronglyMeasurable fun ω ↦ ⟪e j, V ω - c⟫ • q (V ω - c) := fun j ↦
    (ham j).smul (hqc.comp_stronglyMeasurable hWm)
  have hFC : ∀ j ω, ‖⟪e j, V ω - c⟫ • q (V ω - c)‖ ≤ (C + C) * ((1 + k) * (C + C)) :=
    fun j ω ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (han j ω) ((hqn _).trans (mul_le_mul_of_nonneg_left (hW ω)
        (by positivity))) (norm_nonneg _) (hC0 ω)
  have hdecomp : ∀ z : Ω × Ω, ⟪V z.1 - c, V z.2 - c⟫ =
      (∑ j, ⟪e j, V z.1 - c⟫ * ⟪e j, V z.2 - c⟫) + ⟪q (V z.1 - c), q (V z.2 - c)⟫ :=
    fun z ↦ inner_eq_sum_add_inner_sub he _ _
  have hprod : ∀ z : Ω × Ω, (∑ j, ⟪e j, V z.1 - c⟫ * ⟪e j, V z.2 - c⟫) *
      ⟪q (V z.1 - c), q (V z.2 - c)⟫ = ∑ j, ⟪⟪e j, V z.1 - c⟫ • q (V z.1 - c),
        ⟪e j, V z.2 - c⟫ • q (V z.2 - c)⟫ := fun z ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  set kA : Ω × Ω → ℝ := fun z ↦ ∑ j, ⟪e j, V z.1 - c⟫ * ⟪e j, V z.2 - c⟫ with hkA
  set kB : Ω × Ω → ℝ := fun z ↦ ⟪q (V z.1 - c), q (V z.2 - c)⟫ with hkB
  have hkAm : StronglyMeasurable kA := (Finset.measurable_sum _ fun j _ ↦
    ((ham j).measurable.comp measurable_fst).mul
      ((ham j).measurable.comp measurable_snd)).stronglyMeasurable
  have hkBm : StronglyMeasurable kB :=
    ((hqc.comp_stronglyMeasurable hWm).comp_measurable measurable_fst).inner
      ((hqc.comp_stronglyMeasurable hWm).comp_measurable measurable_snd)
  have hkAb : ∀ z, |kA z| ≤ k * ((C + C) * (C + C)) := fun z ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |⟪e j, V z.1 - c⟫ * ⟪e j, V z.2 - c⟫| ≤ ∑ _j : Fin k, (C + C) * (C + C) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (han j _) (han j _) (abs_nonneg _) (hC0 z.1)
      _ = k * ((C + C) * (C + C)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkBb : ∀ z, |kB z| ≤ ((1 + k) * (C + C)) * ((1 + k) * (C + C)) := fun z ↦ by
    have hb : ∀ ω, ‖q (V ω - c)‖ ≤ (1 + k) * (C + C) := fun ω ↦
      (hqn _).trans (mul_le_mul_of_nonneg_left (hW ω) (by positivity))
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb _) (hb _) (norm_nonneg _)
      ((norm_nonneg _).trans (hb z.1)))
  have hint : ∀ (g : Ω × Ω → ℝ) (B : ℝ), StronglyMeasurable g → (∀ z, |g z| ≤ B) →
      Integrable g (P.prod P) := fun g B hg hgB ↦
    Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]
      exact hgB z)
  have hsqb : ∀ (g : Ω × Ω → ℝ) (B : ℝ), (∀ z, |g z| ≤ B) → ∀ z, |g z ^ 2| ≤ B * B :=
    fun g B hgB z ↦ by
      rw [abs_pow, sq]
      exact mul_le_mul (hgB z) (hgB z) (abs_nonneg _) ((abs_nonneg _).trans (hgB z))
  have hiA2 := hint (fun z ↦ kA z ^ 2) _ (hkAm.pow 2) (hsqb kA _ hkAb)
  have hiB2 := hint (fun z ↦ kB z ^ 2) _ (hkBm.pow 2) (hsqb kB _ hkBb)
  have hiAB := hint (fun z ↦ kA z * kB z) _ (hkAm.mul hkBm) fun z ↦ by
    rw [abs_mul]
    exact mul_le_mul (hkAb z) (hkBb z) (abs_nonneg _) ((abs_nonneg _).trans (hkAb z))
  have hk : ∫ z, ⟪V z.1 - c, V z.2 - c⟫ ^ 2 ∂(P.prod P) =
      ∫ z, kA z ^ 2 ∂(P.prod P) + (2 * ∫ z, kA z * kB z ∂(P.prod P) +
        ∫ z, kB z ^ 2 ∂(P.prod P)) := by
    have hiC : Integrable (fun z ↦ 2 * (kA z * kB z) + kB z ^ 2) (P.prod P) :=
      (hiAB.const_mul 2).add hiB2
    rw [← integral_const_mul, ← integral_add (hiAB.const_mul 2) hiB2, ← integral_add hiA2 hiC]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [hkA, hkB]
    rw [hdecomp z]
    ring
  have hAB : 0 ≤ ∫ z, kA z * kB z ∂(P.prod P) := by
    have e : (fun z ↦ kA z * kB z) = fun z : Ω × Ω ↦ ∑ j, ⟪⟪e j, V z.1 - c⟫ • q (V z.1 - c),
        ⟪e j, V z.2 - c⟫ • q (V z.2 - c)⟫ := funext hprod
    rw [e, integral_finsetSum _ fun j _ ↦ ?_]
    · exact Finset.sum_nonneg fun j _ ↦ by
        rw [integral_prod_inner_eq (hFm j) (hFC j)]
        positivity
    · exact Integrable.of_bound (((hFm j).comp_measurable measurable_fst).inner
        ((hFm j).comp_measurable measurable_snd)).aestronglyMeasurable
        (((C + C) * ((1 + k) * (C + C))) * ((C + C) * ((1 + k) * (C + C))))
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hFC j _) (hFC j _)
            (norm_nonneg _) ((norm_nonneg _).trans (hFC j z.1))))
  have hB2 : 0 ≤ ∫ z, kB z ^ 2 ∂(P.prod P) := integral_nonneg fun z ↦ sq_nonneg _
  have h1' : covarianceHSNorm P (fun ω ↦ orthonormalCoordinates e (V ω)) ^ 2 =
      ∫ z, kA z ^ 2 ∂(P.prod P) := h1
  have hsq : covarianceHSNorm P (fun ω ↦ orthonormalCoordinates e (V ω)) ^ 2 ≤
      covarianceHSNorm P V ^ 2 := by
    rw [h1', h2, hk]
    linarith
  have h0 : 0 ≤ covarianceHSNorm P V := Real.sqrt_nonneg _
  have h0' : 0 ≤ covarianceHSNorm P (fun ω ↦ orthonormalCoordinates e (V ω)) :=
    Real.sqrt_nonneg _
  nlinarith

theorem varianceCondExp_orthonormalCoordinates_eq {E : Type*} [MeasurableSpace E] {k : ℕ}
    {e : Fin k → H} (he : Orthonormal ℝ e) {V : Ω → H} (hV : StronglyMeasurable V) {C : ℝ}
    (hVC : ∀ ω, ‖V ω‖ ≤ C) {Y : Ω → E} (hY : Measurable Y) :
    varianceCondExp P (fun ω ↦ orthonormalCoordinates e (V ω)) Y =
      ∑ j, ∫ ω, ⟪e j, P[V | MeasurableSpace.comap Y inferInstance] ω - ∫ x, V x ∂P⟫ ^ 2 ∂P := by
  have hm : MeasurableSpace.comap Y inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hY.comap_le
  have hVi : Integrable V P := Integrable.of_bound hV.aestronglyMeasurable C (ae_of_all _ hVC)
  have hcomm := (orthonormalCoordinates e).comp_condExp_comm
    (m := MeasurableSpace.comap Y inferInstance) hVi
  have hint : ∫ x, orthonormalCoordinates e (V x) ∂P =
      orthonormalCoordinates e (∫ x, V x ∂P) := (orthonormalCoordinates e).integral_comp_comm hVi
  unfold varianceCondExp
  rw [hint]
  have hpt : (fun ω ↦ ‖P[fun ω ↦ orthonormalCoordinates e (V ω) |
      MeasurableSpace.comap Y inferInstance] ω - orthonormalCoordinates e (∫ x, V x ∂P)‖ ^ 2) =ᵐ[P]
      fun ω ↦ ∑ j, ⟪e j, P[V | MeasurableSpace.comap Y inferInstance] ω - ∫ x, V x ∂P⟫ ^ 2 := by
    filter_upwards [hcomm] with ω hω
    have e1 : P[fun ω ↦ orthonormalCoordinates e (V ω) | MeasurableSpace.comap Y inferInstance] ω
        = orthonormalCoordinates e (P[V | MeasurableSpace.comap Y inferInstance] ω) := by
      rw [show (fun ω ↦ orthonormalCoordinates e (V ω)) = ⇑(orthonormalCoordinates e) ∘ V
        from rfl, ← hω, Function.comp_apply]
    rw [e1, ← map_sub, EuclideanSpace.real_norm_sq_eq]
    simp only [orthonormalCoordinates_apply]
  rw [integral_congr_ae hpt, integral_finsetSum _ fun j _ ↦ ?_]
  have hcj := (innerSL ℝ (e j)).comp_condExp_comm (m := MeasurableSpace.comap Y inferInstance) hVi
  have hc1 : (⇑(innerSL ℝ (e j)) ∘ V) = fun ω ↦ ⟪e j, V ω⟫ := by
    funext ω
    simp
  rw [hc1] at hcj
  have hgb : ∀ᵐ ω ∂P, |(fun ω ↦ ⟪e j, V ω⟫) ω| ≤ C := ae_of_all _ fun ω ↦
    (abs_real_inner_le_norm _ _).trans (by rw [he.1 j, one_mul]; exact hVC ω)
  have hbd := ae_bdd_abs_condExp_of_ae_bdd_abs (m := MeasurableSpace.comap Y inferInstance) hgb
  have hcC : |⟪e j, ∫ x, V x ∂P⟫| ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hVC)
    rw [probReal_univ, mul_one] at this
    exact (abs_real_inner_le_norm _ _).trans (by rw [he.1 j, one_mul]; exact this)
  refine Integrable.of_bound (((stronglyMeasurable_const (b := e j)).inner
    ((stronglyMeasurable_condExp.mono hm).sub stronglyMeasurable_const)).pow 2).aestronglyMeasurable
    ((C + C) ^ 2) ?_
  filter_upwards [hcj, hbd] with ω h1 h2
  simp only [Function.comp_apply, innerSL_apply_apply] at h1
  rw [Real.norm_eq_abs, abs_pow, inner_sub_right, h1]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h2 hcC)) 2

end B0142
