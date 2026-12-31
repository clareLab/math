module

public import B0197.Measure.Representation
public import B0197.Embedding.Space

@[expose] public section

namespace B0197

open Statements MeasureTheory Set

noncomputable section

variable {k : ℕ}

theorem synthesis_add_test (a b : Test k) (x : Heis k) :
    synthesis (a + b) x = synthesis a x + synthesis b x := by
  unfold synthesis
  refine Finsupp.sum_add_index' (fun j => ?_) fun j f g => ?_
  · rw [inner_zero_right, mul_zero]
  · rw [inner_add_right, mul_add]

theorem synthesis_smul_test (c : ℝ) (a : Test k) (x : Heis k) :
    synthesis (c • a) x = c * synthesis a x := by
  unfold synthesis
  rw [Finsupp.sum_smul_index' (fun j => by rw [inner_zero_right, mul_zero]), Finsupp.sum,
    Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right]
  ring

theorem continuous_lp_apply (a : testBall k) :
    Continuous fun x : lp (fun _ : testBall k => ℝ) ⊤ => x a := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, ← Pi.sub_apply, ← lp.coeFn_sub,
    ← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) a

def linearOnBall (k : ℕ) : Submodule ℝ (lp (fun _ : testBall k => ℝ) ⊤) where
  carrier := {x | ∀ (a b c : testBall k) (s t : ℝ),
    (c : Test k) = s • (a : Test k) + t • (b : Test k) → x c = s * x a + t * x b}
  add_mem' {x y} hx hy a b c s t h := by
    simp only [lp.coeFn_add, Pi.add_apply]
    rw [hx a b c s t h, hy a b c s t h]
    ring
  zero_mem' a b c s t _ := by
    simp only [lp.coeFn_zero, Pi.zero_apply]
    ring
  smul_mem' r x hx a b c s t h := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [hx a b c s t h]
    ring

theorem isClosed_linearOnBall :
    IsClosed (linearOnBall k : Set (lp (fun _ : testBall k => ℝ) ⊤)) := by
  have e : (linearOnBall k : Set (lp (fun _ : testBall k => ℝ) ⊤)) =
      ⋂ (a : testBall k) (b : testBall k) (c : testBall k) (s : ℝ) (t : ℝ)
        (_ : (c : Test k) = s • (a : Test k) + t • (b : Test k)),
        {x | x c = s * x a + t * x b} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [e]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
    isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_lp_apply c) ((continuous_const.mul (continuous_lp_apply a)).add
    (continuous_const.mul (continuous_lp_apply b)))

theorem evaluation_mem_linearOnBall (hk : 0 < k) (x : Heis k) :
    evaluation hk x ∈ linearOnBall k := by
  intro a b c s t h
  rw [evaluation_apply, evaluation_apply, evaluation_apply, h, synthesis_add_test,
    synthesis_add_test, synthesis_smul_test, synthesis_smul_test, synthesis_smul_test,
    synthesis_smul_test]
  ring

theorem evaluationSpan_le_linearOnBall (hk : 0 < k) : evaluationSpan k hk ≤ linearOnBall k :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by
    rintro _ ⟨x, rfl⟩
    exact evaluation_mem_linearOnBall hk x)) isClosed_linearOnBall

theorem smul_mem_testBall (hk : 0 < k) (a : Test k) :
    (‖testEmbedding hk a‖ + 1)⁻¹ • a ∈ testBall k := by
  have hr : 0 < ‖testEmbedding hk a‖ + 1 := by positivity
  rw [testBall_iff_norm hk, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
    inv_mul_le_iff₀ hr, mul_one]
  linarith

def ballPoint (hk : 0 < k) (a : Test k) : testBall k :=
  ⟨(‖testEmbedding hk a‖ + 1)⁻¹ • a, smul_mem_testBall hk a⟩

theorem exists_linear_of_mem (hk : 0 < k) {x : lp (fun _ : testBall k => ℝ) ⊤}
    (hx : x ∈ linearOnBall k) : ∃ u : Test k →ₗ[ℝ] ℝ, ∀ a : testBall k, u a = x a := by
  set r : Test k → ℝ := fun a => ‖testEmbedding hk a‖ + 1
  have hr : ∀ a, 0 < r a := fun a => by positivity
  have hball : ∀ a, (ballPoint hk a : Test k) = (r a)⁻¹ • a := fun a => rfl
  have hback : ∀ a, (r a) • (ballPoint hk a : Test k) = a := fun a => by
    rw [hball, smul_smul, mul_inv_cancel₀ (hr a).ne', one_smul]
  refine ⟨{ toFun := fun a => r a * x (ballPoint hk a)
            map_add' := fun a b => ?_
            map_smul' := fun c a => ?_ }, fun a => ?_⟩
  · have h := hx (ballPoint hk a) (ballPoint hk b) (ballPoint hk (a + b))
      ((r (a + b))⁻¹ * r a) ((r (a + b))⁻¹ * r b) (by
        rw [hball (a + b), mul_smul, mul_smul, hback, hback, smul_add])
    rw [h]
    field_simp [(hr (a + b)).ne']
  · have h := hx (ballPoint hk a) (ballPoint hk a) (ballPoint hk (c • a))
      ((r (c • a))⁻¹ * c * r a) 0 (by
        rw [hball (c • a), zero_smul, add_zero, mul_smul, mul_smul, hback, smul_smul])
    rw [RingHom.id_apply, smul_eq_mul, h]
    field_simp [(hr (c • a)).ne']
    ring
  · have h := hx a a (ballPoint hk a) ((r a)⁻¹) 0 (by
      rw [hball, zero_smul, add_zero])
    show r a * x (ballPoint hk a) = x a
    rw [h, zero_mul, add_zero, ← mul_assoc, mul_inv_cancel₀ (hr a).ne', one_mul]

theorem exists_functional_lift (hk : 0 < k) (x : evaluationSpan k hk) :
    ∃ (h : LayerSpace k) (Λ : StrongDual ℝ (HorizontalFields k)), ‖h‖ ≤ ‖x‖ ∧ ‖Λ‖ ≤ ‖x‖ ∧
      ∀ a : testBall k,
        (x : lp (fun _ : testBall k => ℝ) ⊤) a =
          inner ℝ h (layerSequence k a) + Λ (gradientField hk a) := by
  obtain ⟨u, hu⟩ := exists_linear_of_mem hk (evaluationSpan_le_linearOnBall hk x.2)
  obtain ⟨h, Λ, hh, hΛ, hrep⟩ := exists_dual_representation hk u (norm_nonneg x) (fun a ha => by
    have := hu ⟨a, ha⟩
    rw [this, ← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
  exact ⟨h, Λ, hh, hΛ, fun a => by rw [← hu a, hrep]⟩

theorem exists_measure_lift (hk : 0 < k) (x : evaluationSpan k hk) :
    ∃ (h : LayerSpace k) (m : Measure (Heis k)) (σ : Heis k → HorizontalSpace k),
      IsFiniteMeasure m ∧ ‖h‖ ≤ ‖x‖ ∧ m.real univ ≤ ‖x‖ ∧ StronglyMeasurable σ ∧
        (∀ g, ‖σ g‖ ≤ 1) ∧ ∀ a : testBall k,
          (x : lp (fun _ : testBall k => ℝ) ⊤) a =
            inner ℝ h (layerSequence k a) + ∫ g, inner ℝ (σ g) (horizontalGradient a.1 g) ∂m := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨h, Λ, hh, hΛ, hrep⟩ := exists_functional_lift hk x
  obtain ⟨σ, hσs, hσ1, hσ⟩ := exists_representation Λ
  refine ⟨h, variationMeasure Λ, σ, inferInstance, hh,
    (variationMeasure_real_univ_le Λ).trans hΛ, hσs, hσ1, fun a => ?_⟩
  rw [hrep a, hσ (gradientField hk a)]
  rfl

end

end B0197
