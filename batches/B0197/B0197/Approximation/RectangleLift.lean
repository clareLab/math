module

public import B0197.Approximation.Lift

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set

noncomputable section

variable {k l : ℕ} [Fact (0 < l)]

def rectangleWeight (ζ : Heis l → ℝ) (g₀ : Heis l) (t : ℝ) (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ))
    (N : ℕ) (i : Fin l ⊕ Fin l) (g : Heis l) : ℝ :=
  ∑ j ∈ Finset.range N, horizCoord (p j) i * sideWeight ζ g₀ t (stepPoint p j) (p j) g

theorem abs_pairing_apply_le (hk : 0 < k) (y : LiftSpace k) (a : testBall k) :
    |pairing hk y a| ≤ ‖y‖ := by
  rw [pairing_apply]
  exact abs_pairing_le hk y a

theorem exists_rectangle_lift (hk : 0 < k) (S : Finset (Heis l)) (ψ : Heis l → Heis l → ℝ)
    (v : Heis l → lp (fun _ : testBall k => ℝ) ⊤) {B : Set (Heis l)} (hBc : IsCompact B)
    {L : ℝ} (hdiff : ∀ g ∈ B, ∀ γ ∈ S, DifferentiableAt ℝ (coordRep (ψ γ)) (coordEquiv l g))
    (hL : ∀ g ∈ B, ∀ q, ‖approxDeriv S ψ v g q‖ ≤ L * horizNorm q)
    {y : Fin l ⊕ Fin l → Heis l → LiftSpace k} (hy : ∀ i, StronglyMeasurable (y i))
    {M : ℝ} (hyM : ∀ i g, ‖y i g‖ ≤ M)
    (hyB : ∀ i, ∀ g ∈ B, pairing hk (y i g) = approxDeriv S ψ v g (horizBasisVec i))
    {ζ : Heis l → ℝ} (hζ : Continuous ζ) (hζs : HasCompactSupport ζ)
    (p : ℕ → (Fin l → ℝ) × (Fin l → ℝ)) (N : ℕ) (g₀ : Heis l) {t : ℝ} (ht : 0 < t)
    (hpath : ∀ u ∈ tsupport ζ, ∀ j < N, ∀ s ∈ Icc (0 : ℝ) 1,
      g₀ * dilation t (u * stepPoint p j * horiz (s • p j)) ∈ B)
    (hsupp : ∀ j < N, ∀ g, sideWeight ζ g₀ t (stepPoint p j) (p j) g ≠ 0 → g ∈ B) :
    ∃ z : LiftSpace k,
      z.layer = ∑ i, ∫ g, rectangleWeight ζ g₀ t p N i g • (y i g).layer ∧
      (∀ G, z.functional G = ∑ i, ∫ g, rectangleWeight ζ g₀ t p N i g * (y i g).functional G) ∧
      pairing hk z = t⁻¹ • ∫ u, ζ u • (approxSum S ψ v (g₀ * dilation t (u * stepPoint p N)) -
        approxSum S ψ v (g₀ * dilation t u)) := by
  have hsw : ∀ j < N, Integrable (sideWeight ζ g₀ t (stepPoint p j) (p j)) := fun j hj =>
    (continuous_sideWeight hζ g₀ t _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hBc fun g hg => by
        by_contra h
        exact hg (hsupp j hj g h))
  have hφ : ∀ i, Integrable (rectangleWeight ζ g₀ t p N i) := fun i =>
    integrable_finsetSum _ fun j hj => (hsw j (Finset.mem_range.1 hj)).const_mul _
  choose Λ hΛ using fun i => exists_integral_functional (hφ i) (hy i) (hyM i)
  refine ⟨LiftSpace.mk (∑ i, ∫ g, rectangleWeight ζ g₀ t p N i g • (y i g).layer) (∑ i, Λ i),
    rfl, fun G => ?_, ?_⟩
  · change (∑ i, Λ i) G = _
    rw [sum_apply]
    exact Finset.sum_congr rfl fun i _ => hΛ i G
  set Mp := max L 0 * ∑ j ∈ Finset.range N, horizNorm (p j) with hMp
  have hMp0 : 0 ≤ Mp := mul_nonneg (le_max_right L 0)
    (Finset.sum_nonneg fun i _ => horizNorm_nonneg (p i))
  have hD : ∀ j < N, ∀ g ∈ B, ‖approxDeriv S ψ v g (p j)‖ ≤ Mp := fun j hj g hg =>
    (hL g hg _).trans ((mul_le_mul_of_nonneg_right (le_max_left L 0) (horizNorm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => horizNorm_nonneg (p i))
        (Finset.mem_range.2 hj)) (le_max_right L 0)))
  have hrep := integral_smul_sub_eq_sum ζ hζ hζs (approxSum S ψ v)
    (fun j g => approxDeriv S ψ v g (p j)) (fun j => stronglyMeasurable_approxDeriv S ψ v (p j))
    p N g₀ ht (M := Mp) hMp0
    (fun u hu j hj s hs => hasDerivAt_approxSum S ψ v g₀ (u * stepPoint p j) t (p j) s
      fun γ hγ => hdiff _ (hpath u hu j hj s hs) γ hγ)
    (fun u hu j hj s hs => hD j hj _ (hpath u hu j hj s hs))
  rw [hrep, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hP : ∀ (i : Fin l ⊕ Fin l) (a : testBall k),
      StronglyMeasurable fun g => pairing hk (y i g) a := fun i a =>
    (evalCLM a).continuous.comp_stronglyMeasurable
      ((pairing hk).continuous.comp_stronglyMeasurable (hy i))
  have hPb : ∀ i a g, ‖pairing hk (y i g) a‖ ≤ M := fun i a g =>
    (Real.norm_eq_abs _).trans_le ((abs_pairing_apply_le hk _ a).trans (hyM i g))
  refine lp.ext (funext fun a => ?_)
  change evalCLM a (pairing hk _) = evalCLM a (∑ j ∈ Finset.range N, _)
  rw [map_sum]
  have hpt : ∀ j < N, ∀ g, sideWeight ζ g₀ t (stepPoint p j) (p j) g •
      approxDeriv S ψ v g (p j) = sideWeight ζ g₀ t (stepPoint p j) (p j) g •
        B.indicator (fun g => approxDeriv S ψ v g (p j)) g := by
    intro j hj g
    by_cases h : sideWeight ζ g₀ t (stepPoint p j) (p j) g = 0
    · rw [h, zero_smul, zero_smul]
    · rw [indicator_of_mem (hsupp j hj g h)]
  have hev : ∀ j < N, evalCLM a (∫ g, sideWeight ζ g₀ t (stepPoint p j) (p j) g •
      approxDeriv S ψ v g (p j)) = ∫ g, ∑ i, horizCoord (p j) i *
        sideWeight ζ g₀ t (stepPoint p j) (p j) g * pairing hk (y i g) a := by
    intro j hj
    have hint : Integrable fun g => sideWeight ζ g₀ t (stepPoint p j) (p j) g •
        approxDeriv S ψ v g (p j) := by
      simp_rw [hpt j hj]
      refine (hsw j hj).smul_bdd Mp
        ((stronglyMeasurable_approxDeriv S ψ v (p j)).indicator
          hBc.measurableSet).aestronglyMeasurable
        (Eventually.of_forall fun g => ?_)
      by_cases hg : g ∈ B
      · rw [indicator_of_mem hg]
        exact hD j hj g hg
      · rw [indicator_of_notMem hg, norm_zero]
        exact hMp0
    rw [← (evalCLM a).integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    by_cases h : sideWeight ζ g₀ t (stepPoint p j) (p j) g = 0
    · simp [h]
    · have hg := hsupp j hj g h
      dsimp only
      rw [map_smul, approxDeriv_eq_sum, map_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, evalCLM_apply, hyB i g hg]
      ring
  rw [Finset.sum_congr rfl fun j hj => hev j (Finset.mem_range.1 hj)]
  have hi2 : ∀ j ∈ Finset.range N, ∀ i ∈ (Finset.univ : Finset (Fin l ⊕ Fin l)), Integrable
      fun g => horizCoord (p j) i * sideWeight ζ g₀ t (stepPoint p j) (p j) g *
        pairing hk (y i g) a := fun j hj i _ =>
    ((hsw j (Finset.mem_range.1 hj)).const_mul _).mul_bdd (c := M)
      (hP i a).aestronglyMeasurable (Eventually.of_forall (hPb i a))
  have hL1 : evalCLM a (pairing hk (LiftSpace.mk
      (∑ i, ∫ g, rectangleWeight ζ g₀ t p N i g • (y i g).layer) (∑ i, Λ i))) =
        ∑ i, ∫ g, rectangleWeight ζ g₀ t p N i g * pairing hk (y i g) a := by
    rw [evalCLM_apply, pairing_apply]
    change inner ℝ (∑ i, ∫ g, rectangleWeight ζ g₀ t p N i g • (y i g).layer)
      (layerSequence k a) + (∑ i, Λ i) (gradientField hk a) = _
    rw [sum_inner, sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pairing_integral hk (hφ i) (hy i) (hyM i) (hΛ i) a, pairing_apply]
    rfl
  rw [hL1, ← integral_finsetSum (Finset.range N) fun j hj => integrable_finsetSum _ (hi2 j hj),
    ← integral_finsetSum Finset.univ fun i _ => (hφ i).mul_bdd (c := M)
      (hP i a).aestronglyMeasurable (Eventually.of_forall (hPb i a))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [rectangleWeight, Finset.sum_mul]
  exact Finset.sum_comm

end

end B0197
