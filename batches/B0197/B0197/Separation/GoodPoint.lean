module

public import B0197.Limits.LayerVector
public import B0197.Limits.TableDensity
public import B0197.Measure.Separable

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set Metric
open scoped ZeroAtInfty

noncomputable section

variable {k l : ℕ} [Fact (0 < l)]

theorem volume_ball_one_ne_zero : volume (ball (1 : Heis l) 1) ≠ 0 := by
  refine (lt_of_lt_of_le ?_
    (measure_mono (closedBall_subset_ball (by norm_num : (1 : ℝ) / 2 < 1)))).ne'
  rw [volume_closedBall_eq (by norm_num)]
  refine ENNReal.mul_pos (by simp) ?_
  exact (ENNReal.toReal_pos_iff.1 (volume_closedBall_one_pos (k := l))).1.ne'

theorem exists_mem_ball_of_ae {P : Heis l → Prop} (h : ∀ᵐ g ∂volume, P g) :
    ∃ g ∈ ball (1 : Heis l) 1, P g := by
  by_contra hcon
  push Not at hcon
  exact volume_ball_one_ne_zero (measure_mono_null (fun g hg => hcon g hg) (ae_iff.1 h))

theorem norm_jointFunctional_le (hk : 0 < k) {y : Fin l ⊕ Fin l → Heis l → LiftSpace k}
    {M : ℝ} (hM : 0 ≤ M) (hyM : ∀ i g, ‖y i g‖ ≤ M) (a : ℕ → Test k)
    (ha : ∀ q, a q ∈ testBall k) (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (hΞ : ∀ G, Ξ G = ∫ g in closedBall 1 4, jointIntegrand (continuous_tableMap hk a ha)
      (tendsto_tableMap hk a ha) y G g) :
    ‖Ξ‖ ≤ Fintype.card (Fin l ⊕ Fin l) * (M * 2) * volume.real (closedBall (1 : Heis l) 4) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun G => ?_
  rw [hΞ]
  refine (norm_setIntegral_le_of_norm_le_const (volume_closedBall_ne_top 1 4).lt_top
    fun g _ => (Real.norm_eq_abs _).trans_le (abs_jointIntegrand_le _ _ hyM G g
      fun y => norm_apply_le_zeroAtInfty G (g, y))).trans (le_of_eq ?_)
  ring

theorem jointFunctional_le (hk : 0 < k) {y : Fin l ⊕ Fin l → Heis l → LiftSpace k}
    (hy : ∀ i, StronglyMeasurable (y i))
    {M : ℝ} (hM : 0 ≤ M) (hyM : ∀ i g, ‖y i g‖ ≤ M) (a : ℕ → Test k)
    (ha : ∀ q, a q ∈ testBall k) (G : C₀(Heis l × TableSpace k, JointValues k l))
    (φ : Heis l → ℝ) (hφ : Integrable φ) (hGφ : ∀ g y, ‖G (g, y)‖ ≤ φ g) :
    ∫ g in closedBall 1 4, jointIntegrand (continuous_tableMap hk a ha)
      (tendsto_tableMap hk a ha) y G g ≤
        Fintype.card (Fin l ⊕ Fin l) * (M * 2) * ∫ g, φ g := by
  have hφ0 : ∀ g, 0 ≤ φ g := fun g => (norm_nonneg _).trans (hGφ g (tableZero k))
  have hbd : ∀ g, jointIntegrand (continuous_tableMap hk a ha) (tendsto_tableMap hk a ha) y G g ≤
      Fintype.card (Fin l ⊕ Fin l) * (M * 2) * φ g := fun g =>
    (le_abs_self _).trans ((abs_jointIntegrand_le _ _ hyM G g (hGφ g)).trans (le_of_eq (by ring)))
  have hint : Integrable fun g => Fintype.card (Fin l ⊕ Fin l) * (M * 2) * φ g := hφ.const_mul _
  calc ∫ g in closedBall 1 4, jointIntegrand (continuous_tableMap hk a ha)
        (tendsto_tableMap hk a ha) y G g
      ≤ ∫ g in closedBall 1 4, Fintype.card (Fin l ⊕ Fin l) * (M * 2) * φ g := by
        refine setIntegral_mono_on ?_ hint.integrableOn measurableSet_closedBall
          fun g _ => hbd g
        exact IntegrableOn.of_bound (volume_closedBall_ne_top 1 4).lt_top
          (stronglyMeasurable_jointIntegrand _ _ hy G).aestronglyMeasurable
          (Fintype.card (Fin l ⊕ Fin l) * (M * (2 * ‖G‖)))
          (Eventually.of_forall fun g => (Real.norm_eq_abs _).trans_le
            (abs_jointIntegrand_le _ _ hyM G g fun y => norm_apply_le_zeroAtInfty G (g, y)))
    _ ≤ ∫ g, Fintype.card (Fin l ⊕ Fin l) * (M * 2) * φ g :=
        setIntegral_le_integral hint (Eventually.of_forall fun g =>
          mul_nonneg (by positivity) (hφ0 g))
    _ = Fintype.card (Fin l ⊕ Fin l) * (M * 2) * ∫ g, φ g := integral_const_mul _ _

theorem exists_good_point (hk : 0 < k) {y : ℕ → Fin l ⊕ Fin l → Heis l → LiftSpace k}
    (hy : ∀ n i, StronglyMeasurable (y n i)) {M : ℝ} (hM : 0 ≤ M)
    (hyM : ∀ n i g, ‖y n i g‖ ≤ M) (a : ℕ → ℕ → Test k) (ha : ∀ n q, a n q ∈ testBall k)
    (T : ℕ → ℕ → Heis k ≃ₜ Heis k) {ϑ : ℕ → HorizontalFields k} (hϑ : ∀ π, ‖ϑ π‖ ≤ 1)
    {Qξ : Set (Fin l ⊕ Fin l → ℝ)} (hQ : Qξ.Countable) :
    ∃ (ν : ℕ → ℕ) (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l)) (g₀ : Heis l),
      StrictMono ν ∧ g₀ ∈ ball (1 : Heis l) 1 ∧
      (∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ φ : C₀(Heis l, ℝ),
        ∫ g, φ g = 0 → (∀ g, |φ g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
          ∀ᶠ n in atTop, ‖weightedIntegral (closedBall 1 4) (liftLayerVector (y (ν n))) φ‖ < ε ∧
            ‖weightedIntegral (closedBall 1 4)
              (systemVector (y (ν n)) (fun π => T π (ν n)) hϑ (hyM (ν n))) φ‖ < ε) ∧
      (∀ G, Tendsto (fun n => ∫ g in closedBall 1 4, jointIntegrand
        (continuous_tableMap hk (a (ν n)) (ha (ν n))) (tendsto_tableMap hk (a (ν n)) (ha (ν n)))
          (y (ν n)) G g) atTop (𝓝 (Ξ G))) ∧
      (variationMeasure Ξ).fst ≪ volume ∧
      (∀ ξ ∈ Qξ, ∀ χ ∈ polynomialSubgroup k, ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r →
        r < δ → ∀ s : Heis l → ℝ, Continuous s →
          (∀ g, |s g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
            |(∫ g, s g * tableDensity Ξ ξ χ g) - tableDensity Ξ ξ χ g₀ * ∫ g, s g| ≤ ε) := by
  obtain ⟨ν₁, hν₁, h₁⟩ := exists_subseq_weightedIntegral_small (fun n => liftLayerVector (y n))
    (fun n => stronglyMeasurable_liftLayerVector (hy n))
    (fun n g => norm_liftLayerVector_le hM (hyM n) g) 4
  obtain ⟨ν₂, hν₂, h₂⟩ := exists_subseq_weightedIntegral_small
    (fun n => systemVector (y (ν₁ n)) (fun π => T π (ν₁ n)) hϑ (hyM (ν₁ n)))
    (fun n => stronglyMeasurable_systemVector (hy _) _ hϑ (hyM _))
    (fun n g => norm_systemVector_le _ hϑ hM (hyM _) g) 4
  have hΞex : ∀ n, ∃ Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l), ∀ G,
      Ξ G = ∫ g in closedBall 1 4, jointIntegrand (continuous_tableMap hk (a n) (ha n))
        (tendsto_tableMap hk (a n) (ha n)) (y n) G g :=
    fun n => exists_jointFunctional (volume_closedBall_ne_top 1 4) _ _ (hy n) (hyM n)
  choose Ξs hΞs using hΞex
  have := secondCountableTopology_zeroAtInfty (X := Heis l × TableSpace k) (E := JointValues k l)
  obtain ⟨ν₃, Ξ, hν₃, -, hlim⟩ := exists_weakStar_subseq (Λ := fun n => Ξs (ν₁ (ν₂ n)))
    (fun n => norm_jointFunctional_le hk hM (hyM _) _ (ha _) _ (hΞs _))
  have hdom : ∀ (G : C₀(Heis l × TableSpace k, JointValues k l)) (φ : Heis l → ℝ),
      Integrable φ → (∀ g y, ‖G (g, y)‖ ≤ φ g) →
        Ξ G ≤ Fintype.card (Fin l ⊕ Fin l) * (M * 2) * ∫ g, φ g := by
    intro G φ hφ hGφ
    refine le_of_tendsto (hlim G) (Eventually.of_forall fun n => ?_)
    change Ξs (ν₁ (ν₂ (ν₃ n))) G ≤ _
    rw [hΞs]
    exact jointFunctional_le hk (hy _) hM (hyM _) _ (ha _) G φ hφ hGφ
  have hac : (variationMeasure Ξ).fst ≪ volume :=
    map_fst_variationMeasure_absolutelyContinuous Ξ (by positivity) hdom
  have hcount : Countable ↥(Qξ ×ˢ (polynomialSubgroup k : Set C(TableSpace k, ℝ))) :=
    (hQ.prod countable_polynomialSubgroup).to_subtype
  have h₃ : ∀ᵐ g₀ ∂volume, ∀ z : ↥(Qξ ×ˢ (polynomialSubgroup k : Set C(TableSpace k, ℝ))),
      ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ s : Heis l → ℝ, Continuous s →
        (∀ g, |s g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
          |(∫ g, s g * tableDensity Ξ z.1.1 z.1.2 g) -
            tableDensity Ξ z.1.1 z.1.2 g₀ * ∫ g, s g| ≤ ε :=
    ae_all_iff.2 fun z => eventually_abs_integral_mul_sub_le (integrable_tableDensity Ξ _ _)
  obtain ⟨g₀, hg₀, H1, H2, H3⟩ := exists_mem_ball_of_ae (h₁.and (h₂.and h₃))
  have hgB : g₀ ∈ ball (1 : Heis l) 4 := ball_subset_ball (by norm_num) hg₀
  refine ⟨fun n => ν₁ (ν₂ (ν₃ n)), Ξ, g₀, hν₁.comp (hν₂.comp hν₃), hg₀, ?_,
    fun G => (hlim G).congr fun n => hΞs _ G, hac, fun ξ hξ χ hχ => H3 ⟨(ξ, χ), hξ, hχ⟩⟩
  intro K ε hε
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := H1 hgB K ε hε
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := H2 hgB K ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hrδ φ hφ0 hφ => ?_⟩
  have e1 := hδ₁' r hr (lt_of_lt_of_le hrδ (min_le_left _ _)) φ hφ0 hφ
  have e2 := hδ₂' r hr (lt_of_lt_of_le hrδ (min_le_right _ _)) φ hφ0 hφ
  exact ((hν₂.comp hν₃).tendsto_atTop.eventually e1).and (hν₃.tendsto_atTop.eventually e2)

end

end B0197
