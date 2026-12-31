module

public import B0197.Heis.Measure
public import B0197.Heis.Lipschitz
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

namespace B0197

open Statements MeasureTheory

noncomputable section

variable {k : ℕ}

def bumpRadius (k : ℕ) : ℝ := 1 / (2 ^ 12 * ((k : ℝ) + 1) ^ 2)

theorem bumpRadius_pos : 0 < bumpRadius k := by
  unfold bumpRadius
  positivity

def bumpCoord (k : ℕ) : ContDiffBump (0 : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) where
  rIn := bumpRadius k / 2
  rOut := bumpRadius k
  rIn_pos := half_pos bumpRadius_pos
  rIn_lt_rOut := half_lt_self bumpRadius_pos

def bump (k : ℕ) (g : Heis k) : ℝ := bumpCoord k (coordMeasurableEquiv k g)

theorem continuous_bump : Continuous (bump k) :=
  (bumpCoord k).continuous.comp continuous_coord

theorem bump_nonneg (g : Heis k) : 0 ≤ bump k g := (bumpCoord k).nonneg

theorem bump_le_one (g : Heis k) : bump k g ≤ 1 := (bumpCoord k).le_one

theorem abs_bump_le_one (g : Heis k) : |bump k g| ≤ 1 := by
  rw [abs_of_nonneg (bump_nonneg g)]
  exact bump_le_one g

theorem horizNorm_sq_le_of_abs_le {u : (Fin k → ℝ) × (Fin k → ℝ)} {ρ : ℝ}
    (h1 : ∀ i, |u.1 i| ≤ ρ) (h2 : ∀ i, |u.2 i| ≤ ρ) : horizNorm u ^ 2 ≤ 2 * k * ρ ^ 2 := by
  rw [horizNorm_sq]
  calc ∑ i, (u.1 i ^ 2 + u.2 i ^ 2) ≤ ∑ _i : Fin k, (ρ ^ 2 + ρ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
        · rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
        · rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h2 i) 2
    _ = 2 * k * ρ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem coord_abs_le_of_norm_le {e : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ} {ρ : ℝ} (he : ‖e‖ ≤ ρ) :
    (∀ i, |e.1.1 i| ≤ ρ) ∧ (∀ i, |e.1.2 i| ≤ ρ) ∧ |e.2| ≤ ρ := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm e.1.1 i).trans ((norm_fst_le e.1).trans (norm_fst_le e))).trans he
  · rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm e.1.2 i).trans ((norm_snd_le e.1).trans (norm_fst_le e))).trans he
  · rw [← Real.norm_eq_abs]
    exact (norm_snd_le e).trans he

theorem horizNorm_le_of_norm_le {e : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ}
    (he : ‖e‖ ≤ bumpRadius k) : horizNorm e.1 ≤ 1 / 2 ^ 11 := by
  obtain ⟨h1, h2, -⟩ := coord_abs_le_of_norm_le he
  have h := horizNorm_sq_le_of_abs_le h1 h2
  have hρ : bumpRadius k * ((k : ℝ) + 1) ≤ 1 / 2 ^ 12 := by
    unfold bumpRadius
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) + 1)]
  have hρ0 := (bumpRadius_pos (k := k)).le
  have hk : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have h3 : 2 * (k : ℝ) * bumpRadius k ^ 2 ≤ (1 / 2 ^ 11) ^ 2 := by
    have : (k : ℝ) * bumpRadius k ≤ 1 / 2 ^ 12 :=
      (mul_le_mul_of_nonneg_right hk hρ0).trans (by rw [mul_comm]; exact hρ)
    have hρ1 : bumpRadius k ≤ 1 / 2 ^ 12 := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (k : ℝ) + 1 by
        have := Nat.cast_nonneg (α := ℝ) k; linarith) hρ0
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith [horizNorm_nonneg e.1]

theorem heisDist_lt_of_bump_ne_zero (hk : 0 < k) {g : Heis k} (hg : bump k g ≠ 0) :
    heisDist 1 g < 1 / 8 := by
  have hmem : coordMeasurableEquiv k g ∈ Metric.ball (0 : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)
      (bumpRadius k) := by
    have : coordMeasurableEquiv k g ∈ Function.support (bumpCoord k) := hg
    rwa [(bumpCoord k).support_eq] at this
  rw [mem_ball_zero_iff] at hmem
  have hv := horizNorm_le_of_norm_le hmem.le
  obtain ⟨-, -, ht⟩ := coord_abs_le_of_norm_le hmem.le
  have ht' : |g.t| ≤ bumpRadius k := ht
  have hsq : √(bumpRadius k) = 1 / (2 ^ 6 * ((k : ℝ) + 1)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq bumpRadius_pos.le (by positivity)]
    unfold bumpRadius
    field_simp
  have hs : √|g.t| ≤ 1 / 2 ^ 6 := by
    refine (Real.sqrt_le_sqrt ht').trans ?_
    rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) k
    nlinarith
  have hD := heisDist_one_le hk g
  have : horizNorm (hproj g) ≤ 1 / 2 ^ 11 := hv
  linarith

theorem bump_one : bump k 1 = 1 := by
  refine (bumpCoord k).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff]
  show ‖(((0 : Fin k → ℝ), (0 : Fin k → ℝ)), (0 : ℝ))‖ ≤ bumpRadius k / 2
  simp only [Prod.mk_zero_zero, norm_zero]
  exact (half_pos bumpRadius_pos).le

theorem symp_smul_self (s : ℝ) (x y : Fin k → ℝ) : symp (s • x) (s • y) x y = 0 := by
  unfold symp
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem norm_step_vector_le (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)) (s : ℝ)
    (hs : ‖(((g.x, g.y), g.t) : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) +
      s • (((p.1, p.2), symp g.x g.y p.1 p.2 / 2) : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)‖ ≤
        bumpRadius k) :
    ‖(((p.1, p.2), symp g.x g.y p.1 p.2 / 2) : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ)‖ ≤
      horizNorm p := by
  have hu := horizNorm_le_of_norm_le hs
  have hsy : symp g.x g.y p.1 p.2 = symp (g.x + s • p.1) (g.y + s • p.2) p.1 p.2 := by
    rw [symp_add_left, symp_smul_self, add_zero]
  have habs := abs_symp_le ((g.x + s • p.1), (g.y + s • p.2)) p
  rw [← hsy] at habs
  have hu' : horizNorm ((g.x + s • p.1), (g.y + s • p.2)) ≤ 1 / 2 ^ 11 := hu
  have hp0 := horizNorm_nonneg p
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (max_le ?_ ?_) ?_
  · refine (pi_norm_le_iff_of_nonneg hp0).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact abs_le_horizNorm_left (horiz p) i
  · refine (pi_norm_le_iff_of_nonneg hp0).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact abs_le_horizNorm_right (horiz p) i
  · show ‖symp g.x g.y p.1 p.2 / 2‖ ≤ horizNorm p
    rw [Real.norm_eq_abs, abs_div, abs_two]
    have : horizNorm ((g.x + s • p.1), (g.y + s • p.2)) * horizNorm p ≤ horizNorm p := by
      nlinarith [horizNorm_nonneg ((g.x + s • p.1), (g.y + s • p.2))]
    linarith

theorem bump_step_le : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (g : Heis k) (p : (Fin k → ℝ) × (Fin k → ℝ)),
      ‖bump k (g * horiz p) - bump k g‖ ≤ L * horizNorm p := by
  set f := bumpCoord k
  have hf1 : ContDiff ℝ 1 f := f.contDiff
  obtain ⟨C, hC⟩ := (hf1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (f.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun g p => ?_⟩
  set e : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ := ((g.x, g.y), g.t)
  set w : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ := ((p.1, p.2), symp g.x g.y p.1 p.2 / 2)
  have he : coordMeasurableEquiv k (g * horiz p) = e + (1 : ℝ) • w := by
    rw [one_smul]
    show ((g.x + p.1, g.y + p.2), g.t + 0 + symp g.x g.y p.1 p.2 / 2) = _
    rw [add_zero]
    rfl
  have hφ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (e + s • w)) (fderiv ℝ f (e + s • w) w) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => e + s • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add e
    exact (hf1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ f (e + s • w) w‖ ≤ C * horizNorm p := by
    intro s _
    by_cases hs : e + s • w ∈ tsupport f
    · rw [f.tsupport_eq, mem_closedBall_zero_iff] at hs
      have hw := norm_step_vector_le g p s hs
      calc ‖fderiv ℝ f (e + s • w) w‖ ≤ ‖fderiv ℝ f (e + s • w)‖ * ‖w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * horizNorm p := mul_le_mul (hC _) hw (norm_nonneg _) hC0
    · have h0 : fderiv ℝ f (e + s • w) w = 0 := by simp [fderiv_of_notMem_tsupport ℝ hs]
      rw [h0, norm_zero]
      exact mul_nonneg hC0 (horizNorm_nonneg p)
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => f (e + s • w)) (C := C * horizNorm p)
    (fun s _ => (hφ s).hasDerivWithinAt) hbound
  simp only [zero_smul, add_zero] at key
  show ‖f (coordMeasurableEquiv k (g * horiz p)) - f (coordMeasurableEquiv k g)‖ ≤
    C * horizNorm p
  rw [he]
  exact key

theorem bump_lipschitz (hk : 0 < k) : ∃ L : ℝ, 0 ≤ L ∧ ∀ g g' : Heis k,
    |bump k g' - bump k g| ≤ L * heisDist g g' := by
  obtain ⟨L, hL, h⟩ := bump_step_le (k := k)
  exact ⟨L, hL, fun g g' => norm_sub_le_heisDist hk (bump k) hL h g g'⟩

theorem memLp_bump : MemLp (bump k) 2 volume := by
  have h : MemLp (bumpCoord k : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ → ℝ) 2 volume :=
    (bumpCoord k).continuous.memLp_of_hasCompactSupport (bumpCoord k).hasCompactSupport
  exact h.comp_measurePreserving measurePreserving_coord

theorem integral_bump_sq_pos : 0 < ∫ g, bump k g ^ 2 := by
  have hint : Integrable (fun g => bump k g ^ 2) volume := (memLp_bump (k := k)).integrable_sq
  rw [integral_pos_iff_support_of_nonneg (fun g => sq_nonneg _) hint]
  have hs : Function.support (fun g => bump k g ^ 2) =
      coordMeasurableEquiv k ⁻¹' Metric.ball 0 (bumpRadius k) := by
    ext g
    simp only [Function.mem_support, ne_eq, pow_eq_zero_iff two_ne_zero, Set.mem_preimage]
    change ¬bump k g = 0 ↔ coordMeasurableEquiv k g ∈ Metric.ball 0 (bumpCoord k).rOut
    rw [← (bumpCoord k).support_eq]
    exact Iff.rfl
  rw [hs, measurePreserving_coord.measure_preimage measurableSet_ball.nullMeasurableSet]
  exact Metric.measure_ball_pos _ _ bumpRadius_pos

end

end B0197
