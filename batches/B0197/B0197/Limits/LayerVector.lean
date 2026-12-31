module

public import B0197.Limits.DyadicWeights
public import B0197.Limits.LebesguePoint
public import B0197.Approximation.Norming

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set Metric
open scoped ZeroAtInfty

noncomputable section

section Generic

variable {ι α E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem stronglyMeasurable_toLp {F : ι → α → E} (hF : ∀ i, StronglyMeasurable (F i)) :
    StronglyMeasurable fun x => (WithLp.toLp 2 (fun i => F i x) : PiLp 2 fun _ : ι => E) := by
  have h : (fun x => (WithLp.toLp 2 (fun i => F i x) : PiLp 2 fun _ : ι => E)) =
      fun x => ∑ i, (WithLp.toLp 2 (Pi.single i (F i x)) : PiLp 2 fun _ : ι => E) := by
    funext x
    refine PiLp.ext fun j => ?_
    simp [WithLp.ofLp_sum, Pi.single_apply]
  rw [h]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    ((PiLp.continuous_toLp (p := 2) (β := fun _ : ι => E)).comp
      (continuous_single (A := fun _ : ι => E) i)).comp_stronglyMeasurable (hF i)

omit [DecidableEq ι] [MeasurableSpace α] [NormedSpace ℝ E] in
theorem norm_toLp_le {v : ι → E} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖(WithLp.toLp 2 v : PiLp 2 fun _ : ι => E)‖ ≤ Fintype.card ι * M := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : ι => E) (WithLp.toLp 2 v)
  have h2 : ‖(WithLp.toLp 2 v : PiLp 2 fun _ : ι => E)‖ ^ 2 ≤ (Fintype.card ι * M) ^ 2 := by
    rw [h]
    calc ∑ i, ‖(WithLp.toLp 2 v : PiLp 2 fun _ : ι => E) i‖ ^ 2 ≤ ∑ _i : ι, M ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
      _ = Fintype.card ι * M ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card ι * M) ^ 2 := by
          have hc : (1 : ℝ) ≤ Fintype.card ι ∨ Fintype.card ι = (0 : ℝ) := by
            rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
            · right
              exact_mod_cast h0
            · left
              exact_mod_cast h0
          rcases hc with hc | hc
          · nlinarith [sq_nonneg M]
          · rw [hc]
            simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

omit [DecidableEq ι] in
theorem proj_setIntegral [CompleteSpace E] {H : α → PiLp 2 fun _ : ι => E} {μ : Measure α}
    {B : Set α}
    {φ : α → ℝ} (hint : Integrable (fun x => φ x • H x) (μ.restrict B)) (i : ι) :
    (∫ x in B, φ x • H x ∂μ) i = ∫ x in B, φ x • H x i ∂μ := by
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => E) i).integral_comp_comm hint
  simp only [PiLp.proj_apply] at h
  rw [← h]
  rfl

end Generic

variable {k l : ℕ} [Fact (0 < l)]

def liftLayerVector (y : Fin l ⊕ Fin l → Heis l → LiftSpace k) (g : Heis l) :
    PiLp 2 fun _ : Fin l ⊕ Fin l => LayerSpace k :=
  WithLp.toLp 2 fun i => (y i g).layer

omit [Fact (0 < l)] in
theorem stronglyMeasurable_liftLayerVector {y : Fin l ⊕ Fin l → Heis l → LiftSpace k}
    (hy : ∀ i, StronglyMeasurable (y i)) : StronglyMeasurable (liftLayerVector y) :=
  stronglyMeasurable_toLp fun i => liftLayer.continuous.comp_stronglyMeasurable (hy i)

omit [Fact (0 < l)] in
theorem norm_liftLayerVector_le {y : Fin l ⊕ Fin l → Heis l → LiftSpace k} {M : ℝ} (hM : 0 ≤ M)
    (hyM : ∀ i g, ‖y i g‖ ≤ M) (g : Heis l) :
    ‖liftLayerVector y g‖ ≤ Fintype.card (Fin l ⊕ Fin l) * M :=
  norm_toLp_le hM fun i => (y i g).norm_layer_le.trans (hyM i g)

theorem norm_sum_integral_layer_le {y : Fin l ⊕ Fin l → Heis l → LiftSpace k}
    (hy : ∀ i, StronglyMeasurable (y i)) {M : ℝ} (hM : 0 ≤ M) (hyM : ∀ i g, ‖y i g‖ ≤ M)
    {R : ℝ} (φ : Fin l ⊕ Fin l → C₀(Heis l, ℝ)) (hφ : ∀ i g, g ∉ closedBall 1 R → φ i g = 0) :
    ‖∑ i, ∫ g, φ i g • (y i g).layer‖ ≤
      ∑ i, ‖weightedIntegral (closedBall 1 R) (liftLayerVector y) (φ i)‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hB := volume_closedBall_ne_top (1 : Heis l) R
  have := isFiniteMeasure_restrict.2 hB
  have hint : Integrable (fun g => φ i g • liftLayerVector y g)
      (volume.restrict (closedBall 1 R)) :=
    Integrable.of_bound ((φ i).continuous.stronglyMeasurable.smul
      (stronglyMeasurable_liftLayerVector hy)).aestronglyMeasurable
      (‖φ i‖ * (Fintype.card (Fin l ⊕ Fin l) * M)) (Eventually.of_forall fun g => by
        rw [norm_smul]
        exact mul_le_mul (norm_apply_le_zeroAtInfty (φ i) g) (norm_liftLayerVector_le hM hyM g)
          (norm_nonneg _) (norm_nonneg _))
  have e : ∫ g, φ i g • (y i g).layer =
      (weightedIntegral (closedBall 1 R) (liftLayerVector y) (φ i)) i := by
    rw [weightedIntegral, proj_setIntegral hint i,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by rw [hφ i g hg, zero_smul]]
    rfl
  rw [e]
  exact PiLp.norm_apply_le _ i

def systemValue (y : Fin l ⊕ Fin l → Heis l → LiftSpace k) (T : ℕ → Heis k ≃ₜ Heis k)
    (ϑ : ℕ → HorizontalFields k) (i : Fin l ⊕ Fin l) (π : ℕ) (g : Heis l) : ℝ :=
  (y i g).functional (pullback (T π) (ϑ π))

omit [Fact (0 < l)] in
theorem abs_systemValue_le {y : Fin l ⊕ Fin l → Heis l → LiftSpace k} {M : ℝ}
    (hyM : ∀ i g, ‖y i g‖ ≤ M) (T : ℕ → Heis k ≃ₜ Heis k) {ϑ : ℕ → HorizontalFields k}
    (hϑ : ∀ π, ‖ϑ π‖ ≤ 1) (i : Fin l ⊕ Fin l) (π : ℕ) (g : Heis l) :
    |systemValue y T ϑ i π g| ≤ M := by
  rw [← Real.norm_eq_abs, systemValue]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hyM i g)
  refine ((y i g).functional.le_opNorm _).trans ?_
  have hp : ‖pullback (T π) (ϑ π)‖ ≤ 1 :=
    norm_zeroAtInfty_le zero_le_one fun x =>
      (norm_zeroAtInfty_apply_le (ϑ π) (T π x)).trans (hϑ π)
  calc ‖(y i g).functional‖ * ‖pullback (T π) (ϑ π)‖ ≤ M * 1 :=
        mul_le_mul ((y i g).norm_functional_le.trans (hyM i g)) hp (norm_nonneg _) hM
    _ = M := mul_one M

def systemVector (y : Fin l ⊕ Fin l → Heis l → LiftSpace k) (T : ℕ → Heis k ≃ₜ Heis k)
    {ϑ : ℕ → HorizontalFields k} (hϑ : ∀ π, ‖ϑ π‖ ≤ 1) {M : ℝ} (hyM : ∀ i g, ‖y i g‖ ≤ M)
    (g : Heis l) : PiLp 2 fun _ : Fin l ⊕ Fin l => lp (fun _ : ℕ => ℝ) 2 :=
  WithLp.toLp 2 fun i => weightedSeq (systemValue y T ϑ i) (abs_systemValue_le hyM T hϑ i) g

omit [Fact (0 < l)] in
theorem stronglyMeasurable_systemValue {y : Fin l ⊕ Fin l → Heis l → LiftSpace k}
    (hy : ∀ i, StronglyMeasurable (y i)) (T : ℕ → Heis k ≃ₜ Heis k) (ϑ : ℕ → HorizontalFields k)
    (i : Fin l ⊕ Fin l) (π : ℕ) : StronglyMeasurable (systemValue y T ϑ i π) :=
  (liftEval (pullback (T π) (ϑ π))).continuous.comp_stronglyMeasurable (hy i)

omit [Fact (0 < l)] in
theorem stronglyMeasurable_systemVector {y : Fin l ⊕ Fin l → Heis l → LiftSpace k}
    (hy : ∀ i, StronglyMeasurable (y i)) (T : ℕ → Heis k ≃ₜ Heis k)
    {ϑ : ℕ → HorizontalFields k} (hϑ : ∀ π, ‖ϑ π‖ ≤ 1) {M : ℝ} (hyM : ∀ i g, ‖y i g‖ ≤ M) :
    StronglyMeasurable (systemVector y T hϑ hyM) :=
  stronglyMeasurable_toLp fun i =>
    stronglyMeasurable_weightedSeq (stronglyMeasurable_systemValue hy T ϑ i) _

omit [Fact (0 < l)] in
theorem norm_systemVector_le {y : Fin l ⊕ Fin l → Heis l → LiftSpace k}
    (T : ℕ → Heis k ≃ₜ Heis k) {ϑ : ℕ → HorizontalFields k} (hϑ : ∀ π, ‖ϑ π‖ ≤ 1) {M : ℝ}
    (hM : 0 ≤ M) (hyM : ∀ i g, ‖y i g‖ ≤ M) (g : Heis l) :
    ‖systemVector y T hϑ hyM g‖ ≤ Fintype.card (Fin l ⊕ Fin l) * (2 * M) :=
  norm_toLp_le (by positivity) fun i => norm_weightedSeq_le _ hM g

theorem abs_integral_systemValue_le {y : Fin l ⊕ Fin l → Heis l → LiftSpace k}
    (hy : ∀ i, StronglyMeasurable (y i)) (T : ℕ → Heis k ≃ₜ Heis k)
    {ϑ : ℕ → HorizontalFields k} (hϑ : ∀ π, ‖ϑ π‖ ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hyM : ∀ i g, ‖y i g‖ ≤ M) {R : ℝ} (φ : Fin l ⊕ Fin l → C₀(Heis l, ℝ))
    (hφ : ∀ i g, g ∉ closedBall 1 R → φ i g = 0) (π : ℕ) :
    |∑ i, ∫ g, φ i g * systemValue y T ϑ i π g| ≤
      ∑ i, 2 ^ π * ‖weightedIntegral (closedBall 1 R) (systemVector y T hϑ hyM) (φ i)‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hB := volume_closedBall_ne_top (1 : Heis l) R
  have := isFiniteMeasure_restrict.2 hB
  have hint : Integrable (fun g => φ i g • systemVector y T hϑ hyM g)
      (volume.restrict (closedBall 1 R)) :=
    Integrable.of_bound ((φ i).continuous.stronglyMeasurable.smul
      (stronglyMeasurable_systemVector hy T hϑ hyM)).aestronglyMeasurable
      (‖φ i‖ * (Fintype.card (Fin l ⊕ Fin l) * (2 * M))) (Eventually.of_forall fun g => by
        rw [norm_smul]
        exact mul_le_mul (norm_apply_le_zeroAtInfty (φ i) g) (norm_systemVector_le T hϑ hM hyM g)
          (norm_nonneg _) (norm_nonneg _))
  have e1 : ∫ g, φ i g * systemValue y T ϑ i π g =
      ∫ g in closedBall 1 R, φ i g * systemValue y T ϑ i π g :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by rw [hφ i g hg, zero_mul]).symm
  have e2 : (weightedIntegral (closedBall 1 R) (systemVector y T hϑ hyM) (φ i)) i =
      ∫ g in closedBall 1 R, φ i g • weightedSeq (systemValue y T ϑ i)
        (abs_systemValue_le hyM T hϑ i) g := by
    rw [weightedIntegral, proj_setIntegral hint i]
    rfl
  have h1 := abs_setIntegral_mul_le (stronglyMeasurable_systemValue hy T ϑ i)
    (abs_systemValue_le hyM T hϑ i) hM volume hB (φ := fun g => φ i g)
    (φ i).continuous.stronglyMeasurable
    (fun g => (Real.norm_eq_abs _).symm.trans_le (norm_apply_le_zeroAtInfty (φ i) g)) π
  rw [e1]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← e2]
  exact PiLp.norm_apply_le _ i

end

end B0197
