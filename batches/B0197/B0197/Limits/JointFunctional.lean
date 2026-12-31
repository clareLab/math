module

public import B0197.Limits.Table

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set ZeroAtInfty

noncomputable section

variable {k l : ℕ} {K : Type*} [TopologicalSpace K]

def liftPairing : LiftSpace k →L[ℝ] HorizontalFields k →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun z F => z.functional F)
    (fun z z' F => by rw [LiftSpace.functional_add]; rfl)
    (fun c z F => by rw [LiftSpace.functional_smul]; rfl)
    (fun z F F' => map_add _ _ _) (fun z c F => map_smul _ _ _)) 1 fun z F => by
    rw [one_mul]
    exact (z.functional.le_opNorm F).trans
      (mul_le_mul_of_nonneg_right z.norm_functional_le (norm_nonneg F))

theorem liftPairing_apply (z : LiftSpace k) (F : HorizontalFields k) :
    liftPairing z F = z.functional F := rfl

theorem jointField_add {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) (G G' : C₀(Heis l × K, JointValues k l))
    (i : Fin l ⊕ Fin l) (g : Heis l) :
    jointField hπ hπ0 (G + G') i g = jointField hπ hπ0 G i g + jointField hπ hπ0 G' i g := by
  ext x : 1
  simp only [jointField, transferField_apply, add_apply, map_add]
  abel

theorem jointField_smul {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) (c : ℝ) (G : C₀(Heis l × K, JointValues k l))
    (i : Fin l ⊕ Fin l) (g : Heis l) :
    jointField hπ hπ0 (c • G) i g = c • jointField hπ hπ0 G i g := by
  ext x : 1
  simp only [jointField, transferField_apply, smul_apply, map_smul,
    smul_sub]

def jointIntegrand {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) (y : Fin l ⊕ Fin l → Heis l → LiftSpace k)
    (G : C₀(Heis l × K, JointValues k l)) (g : Heis l) : ℝ :=
  ∑ i, (y i g).functional (jointField hπ hπ0 G i g)

theorem stronglyMeasurable_jointIntegrand [Fact (0 < l)] [CompactSpace K] {π : Heis k → K}
    (hπ : Continuous π)
    {y₀ : K} (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀))
    {y : Fin l ⊕ Fin l → Heis l → LiftSpace k} (hy : ∀ i, StronglyMeasurable (y i))
    (G : C₀(Heis l × K, JointValues k l)) :
    StronglyMeasurable (jointIntegrand hπ hπ0 y G) :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    liftPairing.continuous₂.comp_stronglyMeasurable
      ((hy i).prodMk (continuous_jointField hπ hπ0 G i).stronglyMeasurable)

theorem abs_jointIntegrand_le {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) {y : Fin l ⊕ Fin l → Heis l → LiftSpace k}
    {M : ℝ} (hM : ∀ i g, ‖y i g‖ ≤ M) (G : C₀(Heis l × K, JointValues k l)) (g : Heis l)
    {C : ℝ} (hC : ∀ y, ‖G (g, y)‖ ≤ C) :
    |jointIntegrand hπ hπ0 y G g| ≤ Fintype.card (Fin l ⊕ Fin l) * (M * (2 * C)) := by
  have hterm : ∀ i, |(y i g).functional (jointField hπ hπ0 G i g)| ≤ M * (2 * C) := by
    intro i
    rw [← Real.norm_eq_abs]
    refine ((y i g).functional.le_opNorm _).trans ?_
    exact mul_le_mul ((y i g).norm_functional_le.trans (hM i g))
      (norm_jointField_le hπ hπ0 G i g hC) (norm_nonneg _) ((norm_nonneg _).trans (hM i g))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(y i g).functional (jointField hπ hπ0 G i g)|
        ≤ ∑ _i : Fin l ⊕ Fin l, M * (2 * C) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = Fintype.card (Fin l ⊕ Fin l) * (M * (2 * C)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem jointIntegrand_add {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) (y : Fin l ⊕ Fin l → Heis l → LiftSpace k)
    (G G' : C₀(Heis l × K, JointValues k l)) (g : Heis l) :
    jointIntegrand hπ hπ0 y (G + G') g =
      jointIntegrand hπ hπ0 y G g + jointIntegrand hπ hπ0 y G' g := by
  simp only [jointIntegrand, jointField_add, map_add, Finset.sum_add_distrib]

theorem jointIntegrand_smul {π : Heis k → K} (hπ : Continuous π) {y₀ : K}
    (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀)) (y : Fin l ⊕ Fin l → Heis l → LiftSpace k)
    (c : ℝ) (G : C₀(Heis l × K, JointValues k l)) (g : Heis l) :
    jointIntegrand hπ hπ0 y (c • G) g = c * jointIntegrand hπ hπ0 y G g := by
  simp only [jointIntegrand, jointField_smul, map_smul, smul_eq_mul, Finset.mul_sum]

theorem exists_jointFunctional [Fact (0 < l)] [CompactSpace K] {B : Set (Heis l)}
    (hB : volume B ≠ ⊤)
    {π : Heis k → K} (hπ : Continuous π) {y₀ : K} (hπ0 : Tendsto π (cocompact (Heis k)) (𝓝 y₀))
    {y : Fin l ⊕ Fin l → Heis l → LiftSpace k} (hy : ∀ i, StronglyMeasurable (y i))
    {M : ℝ} (hM : ∀ i g, ‖y i g‖ ≤ M) :
    ∃ Ξ : StrongDual ℝ C₀(Heis l × K, JointValues k l),
      ∀ G, Ξ G = ∫ g in B, jointIntegrand hπ hπ0 y G g := by
  set c : ℝ := ((Fintype.card (Fin l ⊕ Fin l) : ℕ) : ℝ) with hc
  have hbd : ∀ G g, ‖jointIntegrand hπ hπ0 y G g‖ ≤ c * (M * (2 * ‖G‖)) := fun G g =>
    (Real.norm_eq_abs _).trans_le
      (abs_jointIntegrand_le hπ hπ0 hM G g fun y => norm_apply_le_zeroAtInfty G (g, y))
  have hint : ∀ G, IntegrableOn (jointIntegrand hπ hπ0 y G) B := fun G =>
    IntegrableOn.of_bound hB.lt_top
      (stronglyMeasurable_jointIntegrand hπ hπ0 hy G).aestronglyMeasurable _
      (Eventually.of_forall (hbd G))
  refine ⟨LinearMap.mkContinuous
    { toFun := fun G => ∫ g in B, jointIntegrand hπ hπ0 y G g
      map_add' := fun G G' => by
        simp only [jointIntegrand_add]
        exact integral_add (hint G) (hint G')
      map_smul' := fun r G => by
        simp only [jointIntegrand_smul, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul r _ }
    (c * (M * 2) * volume.real B) fun G => ?_, fun G => rfl⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine (norm_setIntegral_le_of_norm_le_const hB.lt_top fun g _ => hbd G g).trans_eq ?_
  ring

end

end B0197
