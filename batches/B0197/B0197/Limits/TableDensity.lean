module

public import B0197.Limits.TablePolynomial
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set ZeroAtInfty ProbabilityTheory
open scoped NNReal

noncomputable section

section Tensor

variable {X K E : Type*} [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def tensorField (s : C₀(X, ℝ)) (Φ : C(K, E)) : C₀(X × K, E) where
  toFun z := s z.1 • Φ z.2
  continuous_toFun := (s.continuous.comp continuous_fst).smul (Φ.continuous.comp continuous_snd)
  zero_at_infty' := by
    have hle : cocompact (X × K) ≤ comap Prod.fst (cocompact X) := by
      rw [← Filter.coprod_cocompact, Filter.cocompact_eq_bot (X := K), Filter.coprod_bot]
    exact Tendsto.zero_smul_isBoundedUnder_le (s.zero_at_infty'.comp (tendsto_comap.mono_left hle))
      (isBoundedUnder_of ⟨‖Φ‖, fun z => Φ.norm_coe_le_norm z.2⟩)

theorem tensorField_apply (s : C₀(X, ℝ)) (Φ : C(K, E)) (z : X × K) :
    tensorField s Φ z = s z.1 • Φ z.2 := rfl

end Tensor

variable {k l : ℕ}

instance nonempty_tableSpace : Nonempty (TableSpace k) := ⟨tableZero k⟩

def jointValue (ξ : Fin l ⊕ Fin l → ℝ) (Ψ : C(TableSpace k, HorizontalSpace k)) :
    C(TableSpace k, JointValues k l) :=
  ⟨fun y => WithLp.toLp 2 fun i => ξ i • Ψ y,
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin l ⊕ Fin l => HorizontalSpace k)).comp
      (continuous_pi fun i => Ψ.continuous.const_smul (ξ i))⟩

theorem jointValue_apply (ξ : Fin l ⊕ Fin l → ℝ) (Ψ : C(TableSpace k, HorizontalSpace k))
    (y : TableSpace k) (i : Fin l ⊕ Fin l) : jointValue ξ Ψ y i = ξ i • Ψ y := by
  simp [jointValue]

theorem jointField_tensorField {π : Heis k → TableSpace k} (hπ : Continuous π)
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 (tableZero k))) (s : C₀(Heis l, ℝ))
    (ξ : Fin l ⊕ Fin l → ℝ) (Ψ : C(TableSpace k, HorizontalSpace k)) (i : Fin l ⊕ Fin l)
    (g : Heis l) :
    jointField hπ hπ0 (tensorField s (jointValue ξ Ψ)) i g =
      (s g * ξ i) • transferField hπ hπ0 Ψ.continuous := by
  ext x : 1
  change PiLp.proj (𝕜 := ℝ) 2 (fun _ => HorizontalSpace k) i (s g • jointValue ξ Ψ (π x)) -
      PiLp.proj (𝕜 := ℝ) 2 (fun _ => HorizontalSpace k) i (s g • jointValue ξ Ψ (tableZero k)) =
    (s g * ξ i) • (Ψ (π x) - Ψ (tableZero k))
  simp only [map_smul, PiLp.proj_apply, jointValue_apply, smul_sub, smul_smul]

theorem jointIntegrand_tensorField {π : Heis k → TableSpace k} (hπ : Continuous π)
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 (tableZero k)))
    (y : Fin l ⊕ Fin l → Heis l → LiftSpace k) (s : C₀(Heis l, ℝ)) (ξ : Fin l ⊕ Fin l → ℝ)
    (Ψ : C(TableSpace k, HorizontalSpace k)) (g : Heis l) :
    jointIntegrand hπ hπ0 y (tensorField s (jointValue ξ Ψ)) g =
      s g * ∑ i, ξ i * (y i g).functional (transferField hπ hπ0 Ψ.continuous) := by
  simp only [jointIntegrand, jointField_tensorField, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [Fact (0 < l)]

def tableDirection (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l)) :
    Heis l × TableSpace k → JointValues k l :=
  Classical.choose (exists_representation Ξ)

theorem stronglyMeasurable_tableDirection
    (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l)) :
    StronglyMeasurable (tableDirection Ξ) :=
  (Classical.choose_spec (exists_representation Ξ)).1

theorem norm_tableDirection_le (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (z : Heis l × TableSpace k) : ‖tableDirection Ξ z‖ ≤ 1 :=
  (Classical.choose_spec (exists_representation Ξ)).2.1 z

theorem apply_eq_integral_tableDirection
    (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (G : C₀(Heis l × TableSpace k, JointValues k l)) :
    Ξ G = ∫ z, inner ℝ (tableDirection Ξ z) (G z) ∂(variationMeasure Ξ) :=
  (Classical.choose_spec (exists_representation Ξ)).2.2 G

def tableMatrix (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l)) (g : Heis l)
    (y : TableSpace k) : Fin l ⊕ Fin l → HorizontalSpace k :=
  fun i => tableDirection Ξ (g, y) i

theorem norm_tableMatrix_le (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (g : Heis l) (y : TableSpace k) (i : Fin l ⊕ Fin l) : ‖tableMatrix Ξ g y i‖ ≤ 1 :=
  (PiLp.norm_apply_le _ i).trans (norm_tableDirection_le Ξ (g, y))

theorem stronglyMeasurable_tableMatrix
    (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l)) (ξ : Fin l ⊕ Fin l → ℝ) :
    StronglyMeasurable fun z : Heis l × TableSpace k => matrixApply (tableMatrix Ξ z.1) ξ z.2 := by
  unfold matrixApply tableMatrix
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin l ⊕ Fin l => HorizontalSpace k) i).continuous
      |>.comp_stronglyMeasurable (stronglyMeasurable_tableDirection Ξ)).const_smul (ξ i)

def tableDensity (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (ξ : Fin l ⊕ Fin l → ℝ) (χ : C(TableSpace k, ℝ)) (g : Heis l) : ℝ :=
  ((variationMeasure Ξ).fst.rnDeriv volume g).toReal *
    ∫ y, |χ y| * ‖matrixApply (tableMatrix Ξ g) ξ y‖ ∂((variationMeasure Ξ).condKernel g)

def pointMeasure (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l)) (g : Heis l) :
    Measure (TableSpace k) :=
  ((variationMeasure Ξ).fst.rnDeriv volume g).toNNReal • (variationMeasure Ξ).condKernel g

instance (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l)) (g : Heis l) :
    IsFiniteMeasure (pointMeasure Ξ g) := by
  unfold pointMeasure
  infer_instance

theorem tableDensity_eq_integral (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (ξ : Fin l ⊕ Fin l → ℝ) (χ : C(TableSpace k, ℝ)) (g : Heis l) :
    tableDensity Ξ ξ χ g =
      ∫ y, |χ y| * ‖matrixApply (tableMatrix Ξ g) ξ y‖ ∂(pointMeasure Ξ g) := by
  rw [pointMeasure, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    ENNReal.coe_toNNReal_eq_toReal]
  rfl

theorem tableDensity_smul (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (c : ℝ) (ξ : Fin l ⊕ Fin l → ℝ) (χ : C(TableSpace k, ℝ)) (g : Heis l) :
    tableDensity Ξ (c • ξ) χ g = |c| * tableDensity Ξ ξ χ g := by
  have h : ∀ y, matrixApply (tableMatrix Ξ g) (c • ξ) y = c • matrixApply (tableMatrix Ξ g) ξ y :=
    fun y => by simp only [matrixApply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
  simp only [tableDensity, h, norm_smul, Real.norm_eq_abs]
  rw [show (fun y => |χ y| * (|c| * ‖matrixApply (tableMatrix Ξ g) ξ y‖)) =
    fun y => |c| * (|χ y| * ‖matrixApply (tableMatrix Ξ g) ξ y‖) from
      funext fun y => by ring, integral_const_mul]
  ring

theorem abs_inner_integral_le (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (ξ : Fin l ⊕ Fin l → ℝ) (χ : C(TableSpace k, ℝ)) (g : Heis l) :
    |∫ y, |χ y| * ‖matrixApply (tableMatrix Ξ g) ξ y‖ ∂((variationMeasure Ξ).condKernel g)| ≤
      ‖χ‖ * (Fintype.card (Fin l ⊕ Fin l) * ‖ξ‖) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_norm]
  exact mul_le_mul (χ.norm_coe_le_norm y) (norm_matrixApply_le (norm_tableMatrix_le Ξ g) ξ y)
    (norm_nonneg _) (norm_nonneg _)

theorem stronglyMeasurable_tableDensity
    (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l)) (ξ : Fin l ⊕ Fin l → ℝ)
    (χ : C(TableSpace k, ℝ)) : StronglyMeasurable (tableDensity Ξ ξ χ) := by
  refine (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable.mul ?_
  exact StronglyMeasurable.integral_kernel_prod_right'
    (f := fun z : Heis l × TableSpace k => |χ z.2| * ‖matrixApply (tableMatrix Ξ z.1) ξ z.2‖)
    ((continuous_abs.comp (χ.continuous.comp continuous_snd)).stronglyMeasurable.mul
      (stronglyMeasurable_tableMatrix Ξ ξ).norm)

theorem integrable_tableDensity (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (ξ : Fin l ⊕ Fin l → ℝ) (χ : C(TableSpace k, ℝ)) : Integrable (tableDensity Ξ ξ χ) := by
  refine ((Measure.integrable_toReal_rnDeriv (μ := (variationMeasure Ξ).fst)
    (ν := volume)).mul_const (‖χ‖ * (Fintype.card (Fin l ⊕ Fin l) * ‖ξ‖))).mono'
    (stronglyMeasurable_tableDensity Ξ ξ χ).aestronglyMeasurable
    (Eventually.of_forall fun g => ?_)
  rw [tableDensity, Real.norm_eq_abs, abs_mul, ENNReal.abs_toReal]
  exact mul_le_mul_of_nonneg_left (abs_inner_integral_le Ξ ξ χ g) ENNReal.toReal_nonneg

theorem abs_apply_tensorField_le (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (hac : (variationMeasure Ξ).fst ≪ volume) (s : C₀(Heis l, ℝ)) (ξ : Fin l ⊕ Fin l → ℝ)
    (Ψ : C(TableSpace k, HorizontalSpace k)) (χ : C(TableSpace k, ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hΨ : ∀ y, ‖Ψ y‖ ≤ C * |χ y|) :
    |Ξ (tensorField s (jointValue ξ Ψ))| ≤ C * ∫ g, |s g| * tableDensity Ξ ξ χ g := by
  set M : Heis l × TableSpace k → HorizontalSpace k :=
    fun z => matrixApply (tableMatrix Ξ z.1) ξ z.2 with hM
  have hMs : StronglyMeasurable M := stronglyMeasurable_tableMatrix Ξ ξ
  set cξ : ℝ := Fintype.card (Fin l ⊕ Fin l) * ‖ξ‖
  have hMb : ∀ z, ‖M z‖ ≤ cξ := fun z => norm_matrixApply_le (norm_tableMatrix_le Ξ z.1) ξ z.2
  have hpt : ∀ z : Heis l × TableSpace k,
      inner ℝ (tableDirection Ξ z) (tensorField s (jointValue ξ Ψ) z) =
        s z.1 * inner ℝ (M z) (Ψ z.2) := by
    intro z
    rw [tensorField_apply, real_inner_smul_right, PiLp.inner_apply]
    congr 1
    simp only [hM, matrixApply, tableMatrix, sum_inner, real_inner_smul_left, jointValue_apply,
      real_inner_smul_right, Prod.mk.eta]
  set f : Heis l × TableSpace k → ℝ := fun z => s z.1 * inner ℝ (M z) (Ψ z.2) with hf
  set F : Heis l × TableSpace k → ℝ := fun z => C * |s z.1| * (|χ z.2| * ‖M z‖) with hF
  have hfF : ∀ z, |f z| ≤ F z := fun z => by
    have h1 : |inner ℝ (M z) (Ψ z.2)| ≤ ‖M z‖ * (C * |χ z.2|) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hΨ z.2) (norm_nonneg _))
    calc |f z| = |s z.1| * |inner ℝ (M z) (Ψ z.2)| := abs_mul _ _
      _ ≤ |s z.1| * (‖M z‖ * (C * |χ z.2|)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = F z := by simp only [hF]; ring
  have hsb : ∀ g : Heis l, |s g| ≤ ‖s‖ := fun g =>
    (Real.norm_eq_abs _).symm.trans_le (norm_apply_le_zeroAtInfty s g)
  have hFb : ∀ z, F z ≤ C * ‖s‖ * (‖χ‖ * cξ) := fun z =>
    mul_le_mul (mul_le_mul_of_nonneg_left (hsb z.1) hC)
      (mul_le_mul (χ.norm_coe_le_norm z.2) (hMb z) (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (mul_nonneg hC (norm_nonneg _))
  have hF0 : ∀ z, 0 ≤ F z := fun z =>
    mul_nonneg (mul_nonneg hC (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hfs : StronglyMeasurable f :=
    (s.continuous.comp continuous_fst).stronglyMeasurable.mul
      (hMs.inner (Ψ.continuous.comp continuous_snd).stronglyMeasurable)
  have hFs : StronglyMeasurable F :=
    (stronglyMeasurable_const.mul
      (continuous_abs.comp (s.continuous.comp continuous_fst)).stronglyMeasurable).mul
      ((continuous_abs.comp (χ.continuous.comp continuous_snd)).stronglyMeasurable.mul hMs.norm)
  have hint_f : Integrable f (variationMeasure Ξ) :=
    Integrable.of_bound hfs.aestronglyMeasurable (C * ‖s‖ * (‖χ‖ * cξ))
      (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le ((hfF z).trans (hFb z)))
  have hint_F : Integrable F (variationMeasure Ξ) :=
    Integrable.of_bound hFs.aestronglyMeasurable (C * ‖s‖ * (‖χ‖ * cξ))
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hF0 z)]; exact hFb z)
  rw [apply_eq_integral_tableDirection, show (fun z => inner ℝ (tableDirection Ξ z)
    (tensorField s (jointValue ξ Ψ) z)) = f from funext hpt]
  refine (abs_integral_le_integral_rnDeriv (variationMeasure Ξ) hac hint_f hint_F hfF).trans
    (le_of_eq ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [hF, hM, tableDensity]
  rw [integral_const_mul]
  ring

end

end B0197
