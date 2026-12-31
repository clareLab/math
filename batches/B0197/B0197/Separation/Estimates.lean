module

public import B0197.Separation.Contradiction

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set Metric
open scoped ZeroAtInfty

noncomputable section

variable {k l : ℕ} [Fact (0 < l)]

theorem exists_rectangle_family (hk : 0 < k) (S : ℕ → Finset (Heis l))
    (ψ : ℕ → Heis l → Heis l → ℝ) (V : ℕ → Heis l → lp (fun _ : testBall k => ℝ) ⊤) {L : ℝ}
    (hdiff : ∀ n, ∀ g ∈ closedBall (1 : Heis l) 4, ∀ γ ∈ S n,
      DifferentiableAt ℝ (coordRep (ψ n γ)) (coordEquiv l g))
    (hder : ∀ n, ∀ g ∈ closedBall (1 : Heis l) 4, ∀ q,
      ‖approxDeriv (S n) (ψ n) (V n) g q‖ ≤ L * horizNorm q)
    {y : ℕ → Fin l ⊕ Fin l → Heis l → LiftSpace k} (hy : ∀ n i, StronglyMeasurable (y n i))
    {M : ℝ} (hyM : ∀ n i g, ‖y n i g‖ ≤ M)
    (hyB : ∀ n i, ∀ g ∈ closedBall (1 : Heis l) 4,
      pairing hk (y n i g) = approxDeriv (S n) (ψ n) (V n) g (horizBasisVec i))
    {ζ : Heis l → ℝ} (hζc : Continuous ζ) (hζs : HasCompactSupport ζ) {ρ : ℝ}
    (hζt : ∀ u ∈ tsupport ζ, heisDist 1 u ≤ ρ) (hζne : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ)
    {g₀ : Heis l} (hg₀ : heisDist 1 g₀ ≤ 1) (sp : ℕ → ℕ → (Fin l → ℝ) × (Fin l → ℝ)) {P : ℕ}
    (hstep : ∀ p < P, stepPoint (sp p) 4 = ⟨0, 0, 1⟩) {Smax : ℝ}
    (hSp : ∀ p < P, stepLength (sp p) 4 ≤ Smax) (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (good : ℕ → Prop) (hgood : ∀ j, good j → t j * (ρ + 2 * Smax) ≤ 3) :
    ∃ z : ℕ → ℕ → ℕ → LiftSpace k, ∀ n j p, (good j → p < P →
      (z n j p).layer = ∑ i, ∫ g, rectangleWeight ζ g₀ (t j) (sp p) 4 i g • (y n i g).layer ∧
      (∀ G, (z n j p).functional G =
        ∑ i, ∫ g, rectangleWeight ζ g₀ (t j) (sp p) 4 i g * (y n i g).functional G) ∧
      pairing hk (z n j p) = (t j)⁻¹ • ∫ u, ζ u •
        (approxSum (S n) (ψ n) (V n) (g₀ * dilation (t j) (u * ⟨0, 0, 1⟩)) -
          approxSum (S n) (ψ n) (V n) (g₀ * dilation (t j) u))) ∧
      (¬ (good j ∧ p < P) → z n j p = 0) := by
  have hex : ∀ n j p, ∃ z : LiftSpace k, (good j → p < P →
      z.layer = ∑ i, ∫ g, rectangleWeight ζ g₀ (t j) (sp p) 4 i g • (y n i g).layer ∧
      (∀ G, z.functional G =
        ∑ i, ∫ g, rectangleWeight ζ g₀ (t j) (sp p) 4 i g * (y n i g).functional G) ∧
      pairing hk z = (t j)⁻¹ • ∫ u, ζ u •
        (approxSum (S n) (ψ n) (V n) (g₀ * dilation (t j) (u * ⟨0, 0, 1⟩)) -
          approxSum (S n) (ψ n) (V n) (g₀ * dilation (t j) u))) ∧
      (¬ (good j ∧ p < P) → z = 0) := by
    intro n j p
    by_cases hjp : good j ∧ p < P
    · obtain ⟨z, h1, h2, h3⟩ := exists_rectangle_lift hk (S n) (ψ n) (V n)
        (isCompact_closedBall 1 4) (hdiff n) (hder n) (hy n) (hyM n) (hyB n) hζc hζs (sp p) 4 g₀
        (ht j) (fun u hu j' hj' s hs => path_mem_closedBall hg₀ (ht j) (hgood j hjp.1) (sp p)
          (hSp p hjp.2) (hζt u hu) hj' hs)
        (fun j' hj' g hg => sideWeight_mem_closedBall hg₀ (ht j) (hgood j hjp.1) (sp p)
          (hSp p hjp.2) hζne hj' hg)
      rw [hstep p hjp.2] at h3
      exact ⟨z, fun _ _ => ⟨h1, h2, h3⟩, fun h => absurd hjp h⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hjp, fun _ => rfl⟩
  choose z hz using hex
  exact ⟨z, hz⟩

theorem lower_bound_of_norming {f : Heis l → lp (fun _ : testBall k => ℝ) ⊤} {L A : ℝ}
    (hL : 0 ≤ L)
    (hup : ∀ g ∈ closedBall (1 : Heis l) 4, ∀ h ∈ closedBall (1 : Heis l) 4,
      ‖f g - f h‖ ≤ L * heisDist g h + A)
    (hlow : ∀ g ∈ closedBall (1 : Heis l) 4, ∀ h ∈ closedBall (1 : Heis l) 4,
      heisDist g h - A ≤ ‖f g - f h‖)
    (hcont : ∀ g ∈ closedBall (1 : Heis l) 4, ContinuousAt f g)
    {ζ : Heis l → ℝ} (hζc : Continuous ζ) (hζs : HasCompactSupport ζ) (hζ0 : ∀ u, 0 ≤ ζ u)
    (hζ1 : ∫ u, ζ u = 1) {ρ : ℝ} (hζt : ∀ u ∈ tsupport ζ, heisDist 1 u ≤ ρ)
    (hρ : 4 * L * ρ ≤ heisDist (1 : Heis l) ⟨0, 0, 1⟩ / 4)
    {g₀ g' : Heis l} (hg₀ : heisDist 1 g₀ ≤ 1) {t : ℝ} (ht : 0 < t)
    (htρ : t * (ρ + heisDist (1 : Heis l) ⟨0, 0, 1⟩) ≤ 3) (hg' : heisDist g₀ g' ≤ t * ρ)
    (a : testBall k) {η : ℝ}
    (ha : ‖t⁻¹ • (f (g' * dilation t ⟨0, 0, 1⟩) - f g')‖ - η ≤
      |(t⁻¹ • (f (g' * dilation t ⟨0, 0, 1⟩) - f g')) a|) :
    3 / 4 * heisDist (1 : Heis l) ⟨0, 0, 1⟩ - η - 3 * A / t ≤
      |(t⁻¹ • ∫ u, ζ u • (f (g₀ * dilation t (u * ⟨0, 0, 1⟩)) - f (g₀ * dilation t u))) a| := by
  set cz := heisDist (1 : Heis l) ⟨0, 0, 1⟩
  have hcz0 : 0 ≤ cz := heisDist_nonneg _ _
  have hmemu : ∀ u ∈ tsupport ζ, g₀ * dilation t u ∈ closedBall (1 : Heis l) 4 ∧
      g₀ * dilation t (u * ⟨0, 0, 1⟩) ∈ closedBall (1 : Heis l) 4 := by
    intro u hu
    have h1 := hζt u hu
    refine ⟨mem_closedBall_iff_heisDist.2 ((heisDist_one_affine_le g₀ ht u).trans ?_),
      mem_closedBall_iff_heisDist.2 ((heisDist_one_affine_le g₀ ht _).trans ?_)⟩
    · nlinarith
    · have h2 := heisDist_one_mul_le u (⟨0, 0, 1⟩ : Heis l)
      nlinarith
  have hg'1 : heisDist 1 g' ≤ 1 + t * ρ := by
    linarith [heisDist_triangle Fact.out 1 g₀ g']
  have hmem' : g' ∈ closedBall (1 : Heis l) 4 ∧
      g' * dilation t ⟨0, 0, 1⟩ ∈ closedBall (1 : Heis l) 4 := by
    refine ⟨mem_closedBall_iff_heisDist.2 (by nlinarith),
      mem_closedBall_iff_heisDist.2 ((heisDist_one_affine_le g' ht _).trans (by nlinarith))⟩
  have hcontu : ∀ u ∈ tsupport ζ, ContinuousAt (fun u => f (g₀ * dilation t (u * ⟨0, 0, 1⟩)) -
      f (g₀ * dilation t u)) u := by
    intro u hu
    have hm1 : Continuous fun u : Heis l => g₀ * dilation t (u * ⟨0, 0, 1⟩) :=
      (continuous_mul_left_heis g₀).comp ((continuous_dilation t).comp
        (continuous_mul_heis.comp (continuous_id.prodMk continuous_const)))
    have hm2 : Continuous fun u : Heis l => g₀ * dilation t u :=
      (continuous_mul_left_heis g₀).comp (continuous_dilation t)
    exact (ContinuousAt.comp (g := f) (f := fun u => g₀ * dilation t (u * ⟨0, 0, 1⟩))
      (hcont _ (hmemu u hu).2) hm1.continuousAt).sub
      (ContinuousAt.comp (g := f) (f := fun u => g₀ * dilation t u)
        (hcont _ (hmemu u hu).1) hm2.continuousAt)
  have h := abs_average_apply_ge hL hup hlow hζc hζs hζ0 hζ1 hζt g₀ g' ht hg' hmemu hmem'
    hcontu a ha
  have e : 2 * (L * (2 * (t * ρ)) + A) / t = 4 * L * ρ + 2 * A / t := by
    field_simp
    ring
  rw [e] at h
  have e2 : 3 * A / t = A / t + 2 * A / t := by ring
  rw [e2]
  linarith

theorem abs_pairing_le_decomposition (hk : 0 < k) (z₀ : LiftSpace k) (zs : ℕ → LiftSpace k)
    (a : ℕ → Test k) (ha : ∀ q, a q ∈ testBall k) {χ : ℕ → C(TableSpace k, ℝ)} {P : ℕ}
    (hχ : ∑ p ∈ Finset.range P, χ p = 1) (q : ℕ) :
    |pairing hk z₀ ⟨a q, ha q⟩| ≤ ‖z₀.layer‖ +
      ∑ p ∈ Finset.range P, |(zs p).functional (transferField (continuous_tableMap hk a ha)
        (tendsto_tableMap hk a ha) (scaledTableVector (χ p) q).continuous)| +
      ∑ p ∈ Finset.range P, |(z₀ - zs p).functional (transferField (continuous_tableMap hk a ha)
        (tendsto_tableMap hk a ha) (scaledTableVector (χ p) q).continuous)| := by
  set G : ℕ → HorizontalFields k := fun p => transferField (continuous_tableMap hk a ha)
    (tendsto_tableMap hk a ha) (scaledTableVector (χ p) q).continuous
  rw [pairing_apply]
  have hlay : |inner ℝ z₀.layer (layerSequence k (a q))| ≤ ‖z₀.layer‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_layerSequence, Real.sqrt_le_one]
    exact testNormSq_le_one hk (ha q)
  have hsum : z₀.functional (gradientField hk (a q)) =
      ∑ p ∈ Finset.range P, ((zs p).functional (G p) + (z₀ - zs p).functional (G p)) := by
    rw [← sum_transferField_scaledTableVector hk a ha hχ q, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change z₀.functional (G p) = (zs p).functional (G p) +
      (z₀.functional (G p) - (zs p).functional (G p))
    ring
  rw [hsum, Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans ?_
  have h2 := Finset.abs_sum_le_sum_abs (fun p => (zs p).functional (G p)) (Finset.range P)
  have h3 := Finset.abs_sum_le_sum_abs (fun p => (z₀ - zs p).functional (G p)) (Finset.range P)
  have h4 := abs_add_le (∑ p ∈ Finset.range P, (zs p).functional (G p))
    (∑ p ∈ Finset.range P, (z₀ - zs p).functional (G p))
  linarith

theorem eventually_weightedIntegral_rectangle_small {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : ℕ → Heis l → E} {g₀ : Heis l}
    (hH : ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ φ : C₀(Heis l, ℝ),
      ∫ g, φ g = 0 → (∀ g, |φ g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
        ∀ᶠ n in atTop, ‖weightedIntegral (closedBall 1 4) (H n) φ‖ < ε)
    {ζ : Heis l → ℝ} (hζc : Continuous ζ) (hζs : HasCompactSupport ζ) {ρ B : ℝ}
    (hζne : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ) (hζB : ∀ u, |ζ u| ≤ B)
    (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (hp : ∑ j ∈ Finset.range 4, p j = 0)
    (hρp : 0 < ρ + 2 * stepLength p 4) (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (ht0 : Tendsto t atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ i,
      ‖weightedIntegral (closedBall 1 4) (H n) (rectangleField hζc hζne g₀ (ht j) p 4 i)‖ < ε := by
  intro ε hε
  set ρ' := ρ + 2 * stepLength p 4
  obtain ⟨δ, hδ, hδ'⟩ := hH (stepLength p 4 * B * ρ' ^ (2 * l + 2)) ε hε
  filter_upwards [ht0.eventually (gt_mem_nhds (show (0 : ℝ) < δ / ρ' by positivity))] with j hj
  have hr : t j * ρ' < δ := by
    rw [lt_div_iff₀ hρp] at hj
    exact hj
  refine Filter.eventually_all.2 fun i => hδ' (t j * ρ') (mul_pos (ht j) hρp) hr _ ?_ ?_
  · rw [show (∫ g, rectangleField hζc hζne g₀ (ht j) p 4 i g) =
      ∫ g, rectangleWeight ζ g₀ (t j) p 4 i g from rfl,
      integral_rectangleWeight hζc hζs hζne g₀ (ht j) p 4 i, hp, horizCoord_zero, zero_mul]
  · exact fun g => abs_rectangleWeight_le_indicator hζne hζB g₀ (ht j) p 4 i hρp g

theorem eventually_abs_side_le (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    (hac : (variationMeasure Ξ).fst ≪ volume)
    (Ξn : ℕ → C₀(Heis l × TableSpace k, JointValues k l) → ℝ)
    (hlim : ∀ G, Tendsto (fun n => Ξn n G) atTop (𝓝 (Ξ G)))
    {ζ : Heis l → ℝ} (hζc : Continuous ζ) (hζs : HasCompactSupport ζ) (hζ0 : ∀ u, 0 ≤ ζ u)
    (hζ1 : ∫ u, ζ u = 1) {ρ B : ℝ} (hζne : ∀ u, ζ u ≠ 0 → heisDist 1 u ≤ ρ)
    (hζB : ∀ u, |ζ u| ≤ B) {g₀ : Heis l} (c : Heis l) (q : (Fin l → ℝ) × (Fin l → ℝ))
    {Sq : ℝ} (hc : heisDist 1 c ≤ Sq) (hq : horizNorm q ≤ Sq) (hρS : 0 < ρ + 2 * Sq)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht0 : Tendsto t atTop (𝓝 0))
    (ξ : Fin l ⊕ Fin l → ℝ) (χ : C(TableSpace k, ℝ))
    (hN : ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ s : Heis l → ℝ,
      Continuous s → (∀ g, |s g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
        |(∫ g, s g * tableDensity Ξ ξ χ g) - tableDensity Ξ ξ χ g₀ * ∫ g, s g| ≤ ε)
    (Ψ : ℕ → C(TableSpace k, HorizontalSpace k)) {C : ℝ} (hC : 0 ≤ C)
    (hΨ : ∀ j y, ‖Ψ j y‖ ≤ C * |χ y|) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      |Ξn n (tensorField (sideField hζc hζne g₀ (ht j) c q) (jointValue ξ (Ψ j)))| ≤
        C * (tableDensity Ξ ξ χ g₀ + ε) + ε := by
  intro ε hε
  set ρ' := ρ + 2 * Sq
  obtain ⟨δ, hδ, hδ'⟩ := hN (B * ρ' ^ (2 * l + 2)) ε hε
  filter_upwards [ht0.eventually (gt_mem_nhds (show (0 : ℝ) < δ / ρ' by positivity))] with j hj
  have hr : t j * ρ' < δ := by
    rw [lt_div_iff₀ hρS] at hj
    exact hj
  set s := sideField hζc hζne g₀ (ht j) c q
  have hs0 : ∀ g, 0 ≤ s g := fun g => sideWeight_nonneg hζ0 g₀ (ht j) c q g
  have hleb := hδ' (t j * ρ') (mul_pos (ht j) hρS) hr s s.continuous
    (fun g => abs_sideWeight_le_indicator hζne hζB g₀ (ht j) c q hc hq hρS g)
  have hs1 : ∫ g, s g = 1 := by
    rw [show (∫ g, s g) = ∫ g, sideWeight ζ g₀ (t j) c q g from rfl,
      integral_sideWeight hζc hζs g₀ c (ht j) q, hζ1]
  rw [hs1, mul_one] at hleb
  have hsN : ∫ g, |s g| * tableDensity Ξ ξ χ g ≤ tableDensity Ξ ξ χ g₀ + ε := by
    have e : (fun g => |s g| * tableDensity Ξ ξ χ g) = fun g => s g * tableDensity Ξ ξ χ g :=
      funext fun g => by rw [abs_of_nonneg (hs0 g)]
    rw [e]
    linarith [le_abs_self ((∫ g, s g * tableDensity Ξ ξ χ g) - tableDensity Ξ ξ χ g₀)]
  have hΞ := abs_apply_tensorField_le Ξ hac s ξ (Ψ j) χ hC (hΨ j)
  filter_upwards [Metric.tendsto_nhds.1 (hlim (tensorField s (jointValue ξ (Ψ j)))) ε hε]
    with n hn
  rw [Real.dist_eq] at hn
  have h1 : |Ξn n (tensorField s (jointValue ξ (Ψ j)))| ≤
      |Ξ (tensorField s (jointValue ξ (Ψ j)))| + ε := by
    have := abs_sub_abs_le_abs_sub (Ξn n (tensorField s (jointValue ξ (Ψ j))))
      (Ξ (tensorField s (jointValue ξ (Ψ j))))
    linarith
  have h2 : C * ∫ g, |s g| * tableDensity Ξ ξ χ g ≤ C * (tableDensity Ξ ξ χ g₀ + ε) :=
    mul_le_mul_of_nonneg_left hsN hC
  linarith

theorem lebesgue_rectangleSteps (Ξ : StrongDual ℝ C₀(Heis l × TableSpace k, JointValues k l))
    {g₀ : Heis l} (χ : C(TableSpace k, ℝ)) (v w : (Fin l → ℝ) × (Fin l → ℝ)) (R : ℝ)
    (hv : ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ s : Heis l → ℝ,
      Continuous s → (∀ g, |s g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
        |(∫ g, s g * tableDensity Ξ (horizCoord v) χ g) -
          tableDensity Ξ (horizCoord v) χ g₀ * ∫ g, s g| ≤ ε)
    (hw : ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ s : Heis l → ℝ,
      Continuous s → (∀ g, |s g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
        |(∫ g, s g * tableDensity Ξ (horizCoord w) χ g) -
          tableDensity Ξ (horizCoord w) χ g₀ * ∫ g, s g| ≤ ε)
    {j : ℕ} (hj : j < 4) :
    ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ s : Heis l → ℝ,
      Continuous s → (∀ g, |s g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
        |(∫ g, s g * tableDensity Ξ (horizCoord (rectangleSteps v w R j)) χ g) -
          tableDensity Ξ (horizCoord (rectangleSteps v w R j)) χ g₀ * ∫ g, s g| ≤ ε := by
  obtain ⟨h0, h1, h2, h3⟩ := horizCoord_rectangleSteps v w R
  interval_cases j
  · rw [h0]
    exact lebesgue_smul (fun g => tableDensity_smul Ξ _ _ χ g) hv
  · rw [h1]
    exact lebesgue_smul (fun g => tableDensity_smul Ξ _ _ χ g) hw
  · rw [h2]
    exact lebesgue_smul (fun g => tableDensity_smul Ξ _ _ χ g) hv
  · rw [h3]
    exact lebesgue_smul (fun g => tableDensity_smul Ξ _ _ χ g) hw

omit [Fact (0 < l)] in
theorem false_of_estimates {P : ℕ} {cz dK ε Dv lay : ℝ} {X Y : ℕ → ℝ} {N : ℕ → ℕ → ℝ}
    (hcz : 0 < cz) (hdK : 1 ≤ dK) (hε : ε = cz / (4 * (2 + 4 * P * (dK + 1) + P)))
    (hlow : 3 / 4 * cz - ε ≤ Dv)
    (hdec : Dv ≤ lay + ∑ p ∈ Finset.range P, X p + ∑ p ∈ Finset.range P, Y p)
    (hlay : lay ≤ ε)
    (hX : ∀ p ∈ Finset.range P, X p ≤ ∑ j ∈ Finset.range 4, (dK * (N p j + ε) + ε))
    (hY : ∀ p ∈ Finset.range P, Y p ≤ ε)
    (hN : dK * ∑ p ∈ Finset.range P, ∑ j ∈ Finset.range 4, N p j ≤ cz / 4) : False := by
  have hX' : ∑ p ∈ Finset.range P, X p ≤
      dK * ∑ p ∈ Finset.range P, ∑ j ∈ Finset.range 4, N p j + P * (4 * (dK * ε + ε)) := by
    refine (Finset.sum_le_sum hX).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.mul_sum]
    push_cast
    ring
  have hY' : ∑ p ∈ Finset.range P, Y p ≤ P * ε := by
    refine (Finset.sum_le_sum hY).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : 0 < 4 * (2 + 4 * (P : ℝ) * (dK + 1) + P) := by positivity
  have hεe : ε * (4 * (2 + 4 * (P : ℝ) * (dK + 1) + P)) = cz := by
    rw [hε]
    field_simp
  nlinarith

end

end B0197
