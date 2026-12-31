module

public import B0197.Approximation.Steps
public import B0197.Embedding.BorelLift

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set

noncomputable section

variable {k l : ℕ}

def evalCLM (a : testBall k) : lp (fun _ : testBall k => ℝ) ⊤ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun x => by
    rw [one_mul]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x a

theorem evalCLM_apply (a : testBall k) (x : lp (fun _ : testBall k => ℝ) ⊤) :
    evalCLM a x = x a := rfl

def liftLayer : LiftSpace k →L[ℝ] LayerSpace k :=
  LinearMap.mkContinuous
    { toFun := LiftSpace.layer
      map_add' := LiftSpace.layer_add
      map_smul' := LiftSpace.layer_smul } 1 fun y => by
    rw [one_mul]
    exact y.norm_layer_le

def liftEval (G : HorizontalFields k) : LiftSpace k →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun y => y.functional G
      map_add' := fun y z => by rw [LiftSpace.functional_add]; rfl
      map_smul' := fun c y => by rw [LiftSpace.functional_smul]; rfl } ‖G‖ fun y => by
    refine (y.functional.le_opNorm G).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left y.norm_functional_le (norm_nonneg G)

theorem liftLayer_apply (y : LiftSpace k) : liftLayer y = y.layer := rfl

theorem liftEval_apply (G : HorizontalFields k) (y : LiftSpace k) :
    liftEval G y = y.functional G := rfl

theorem exists_derivative_lifts (hk : 0 < k) (S : Finset (Heis l)) (ψ : Heis l → Heis l → ℝ)
    (v : Heis l → lp (fun _ : testBall k => ℝ) ⊤) (hv : ∀ γ, v γ ∈ evaluationSpan k hk)
    {B : Set (Heis l)} (hB : MeasurableSet B) {L : ℝ}
    (hL : ∀ g ∈ B, ∀ p, ‖approxDeriv S ψ v g p‖ ≤ L * horizNorm p) :
    ∃ y : Fin l ⊕ Fin l → Heis l → LiftSpace k, (∀ i, StronglyMeasurable (y i)) ∧
      (∀ i g, ‖y i g‖ ≤ 3 * max L 0) ∧
      ∀ i, ∀ g ∈ B, pairing hk (y i g) = approxDeriv S ψ v g (horizBasisVec i) := by
  let E : Submodule ℝ (lp (fun _ : testBall k => ℝ) ⊤) := Submodule.span ℝ (v '' S)
  have hEf : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image v)
  have hE : E ≤ evaluationSpan k hk := Submodule.span_le.2 (image_subset_iff.2 fun γ _ => hv γ)
  have hmem : ∀ g p, approxDeriv S ψ v g p ∈ E := fun g p =>
    Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hγ, rfl⟩)
  have h : ∀ i, ∃ y : Heis l → LiftSpace k, StronglyMeasurable y ∧
      (∀ g, ‖y g‖ ≤ 3 * max L 0) ∧
      ∀ g ∈ B, pairing hk (y g) = approxDeriv S ψ v g (horizBasisVec i) := by
    intro i
    obtain ⟨y, hy, hyφ, hyn⟩ := exists_stronglyMeasurable_pairing_lift hk E hE
      ((stronglyMeasurable_approxDeriv S ψ v (horizBasisVec i)).indicator hB)
      (φ := B.indicator fun g => approxDeriv S ψ v g (horizBasisVec i)) fun g => by
        by_cases hg : g ∈ B
        · rw [indicator_of_mem hg]
          exact hmem g _
        · rw [indicator_of_notMem hg]
          exact E.zero_mem
    refine ⟨y, hy, fun g => (hyn g).trans ?_, fun g hg => by rw [hyφ, indicator_of_mem hg]⟩
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    by_cases hg : g ∈ B
    · rw [indicator_of_mem hg]
      refine (hL g hg _).trans ?_
      rw [horizNorm_horizBasisVec, mul_one]
      exact le_max_left L 0
    · rw [indicator_of_notMem hg, norm_zero]
      exact le_max_right L 0
  choose y hy using h
  exact ⟨y, fun i => (hy i).1, fun i => (hy i).2.1, fun i => (hy i).2.2⟩

theorem exists_integral_functional {φ : Heis l → ℝ} (hφ : Integrable φ)
    {Y : Heis l → LiftSpace k} (hY : StronglyMeasurable Y) {M : ℝ} (hM : ∀ g, ‖Y g‖ ≤ M) :
    ∃ Λ : StrongDual ℝ (HorizontalFields k), ∀ G, Λ G = ∫ g, φ g * (Y g).functional G := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have hi : ∀ G : HorizontalFields k, Integrable fun g => φ g * (Y g).functional G := fun G =>
    hφ.smul_bdd (M * ‖G‖) ((liftEval G).continuous.comp_stronglyMeasurable hY).aestronglyMeasurable
      (Eventually.of_forall fun g => by
        exact ((Y g).functional.le_opNorm G).trans (mul_le_mul_of_nonneg_right
          ((Y g).norm_functional_le.trans (hM g)) (norm_nonneg G)))
  refine ⟨LinearMap.mkContinuous
    { toFun := fun G => ∫ g, φ g * (Y g).functional G
      map_add' := fun G G' => by
        simp only [map_add, mul_add]
        exact integral_add (hi G) (hi G')
      map_smul' := fun c G => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun g => by ring) }
    ((∫ g, |φ g|) * M) fun G => ?_, fun G => rfl⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ g, ‖φ g * (Y g).functional G‖ ≤ ∫ g, |φ g| * (M * ‖G‖) := by
        refine integral_mono (hi G).norm (hφ.abs.mul_const _) fun g => ?_
        rw [norm_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left (((Y g).functional.le_opNorm G).trans ?_) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right ((Y g).norm_functional_le.trans (hM g)) (norm_nonneg G)
    _ = (∫ g, |φ g|) * M * ‖G‖ := by rw [integral_mul_const]; ring

theorem pairing_integral (hk : 0 < k) {φ : Heis l → ℝ} (hφ : Integrable φ)
    {Y : Heis l → LiftSpace k} (hY : StronglyMeasurable Y) {M : ℝ} (hM : ∀ g, ‖Y g‖ ≤ M)
    {Λ : StrongDual ℝ (HorizontalFields k)} (hΛ : ∀ G, Λ G = ∫ g, φ g * (Y g).functional G)
    (a : testBall k) :
    pairing hk (LiftSpace.mk (∫ g, φ g • (Y g).layer) Λ) a = ∫ g, φ g * pairing hk (Y g) a := by
  have h1 : Integrable fun g => φ g • (Y g).layer :=
    hφ.smul_bdd M (liftLayer.continuous.comp_stronglyMeasurable hY).aestronglyMeasurable
      (Eventually.of_forall fun g => (Y g).norm_layer_le.trans (hM g))
  have h2 : Integrable fun g => φ g * (Y g).functional (gradientField hk a) := by
    have h := hφ.smul_bdd (M * ‖gradientField hk a‖)
      ((liftEval (gradientField hk a)).continuous.comp_stronglyMeasurable hY).aestronglyMeasurable
      (Eventually.of_forall fun g => by
        rw [liftEval_apply]
        exact ((Y g).functional.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((Y g).norm_functional_le.trans (hM g)) (norm_nonneg _)))
    exact h
  rw [pairing_apply]
  change inner ℝ (∫ g, φ g • (Y g).layer) (layerSequence k a) + Λ (gradientField hk a) = _
  rw [real_inner_comm, ← innerSL_apply_apply ℝ,
    ← (innerSL ℝ (layerSequence k a)).integral_comp_comm h1, hΛ,
    ← integral_add ((innerSL ℝ (layerSequence k a)).integrable_comp h1) h2]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [innerSL_apply_apply, inner_smul_right, pairing_apply,
    real_inner_comm (layerSequence k a)]
  ring

theorem approxDeriv_eq_sum (S : Finset (Heis l)) (ψ : Heis l → Heis l → ℝ)
    (v : Heis l → lp (fun _ : testBall k => ℝ) ⊤) (g : Heis l) (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    approxDeriv S ψ v g p = ∑ i, horizCoord p i • approxDeriv S ψ v g (horizBasisVec i) := by
  conv_lhs => rw [← sum_horizCoord_smul p]
  simp only [approxDeriv, map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, smul_smul,
    smul_eq_mul]
  rw [Finset.sum_comm]

end

end B0197
