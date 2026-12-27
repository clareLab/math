module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace B0142

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_sub_le_sum_inner_sq {K : Submodule ℝ H} [FiniteDimensional ℝ K] (x : H) {w : H}
    (hw : w ∈ K) :
    (max (‖x‖ - ‖x - w‖) 0) ^ 2 ≤ ∑ j, ⟪((stdOrthonormalBasis ℝ K j : K) : H), x⟫ ^ 2 := by
  set b := stdOrthonormalBasis ℝ K
  have h1 : ∑ j, ⟪((b j : K) : H), x⟫ ^ 2 = ‖K.orthogonalProjectionOnto x‖ ^ 2 := by
    have e : ∀ j, ⟪((b j : K) : H), x⟫ = ⟪b j, K.orthogonalProjectionOnto x⟫ := fun j ↦
      (K.inner_orthogonalProjectionOnto_eq_of_mem_left (b j) x).symm
    simp_rw [e]
    exact b.sum_sq_inner_right _
  rw [h1]
  have h2 : ‖x - K.starProjection x‖ ≤ ‖x - w‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : K)
  have h3 : ‖x‖ ≤ ‖K.orthogonalProjectionOnto x‖ + ‖x - K.starProjection x‖ := by
    have := norm_le_norm_add_norm_sub' x (K.starProjection x)
    rw [Submodule.starProjection_apply, Submodule.norm_coe] at this
    rw [Submodule.starProjection_apply]
    linarith
  have h4 : max (‖x‖ - ‖x - w‖) 0 ≤ ‖K.orthogonalProjectionOnto x‖ :=
    max_le (by linarith) (norm_nonneg _)
  exact pow_le_pow_left₀ (le_max_right _ _) h4 2

theorem sum_inner_sq_le_norm_sq {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) (x : H) :
    ∑ j, ⟪e j, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := he.sum_inner_products_le x (s := Finset.univ)
  simpa only [Real.norm_eq_abs, sq_abs] using h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem integral_norm_sq_le_of_orthonormal {U : Ω → H} (hU : StronglyMeasurable U) {B : ℝ}
    (hB : ∀ (k : ℕ) (e : Fin k → H), Orthonormal ℝ e →
      ∑ j, ∫ ω, ⟪e j, U ω⟫ ^ 2 ∂P ≤ B) :
    ∫ ω, ‖U ω‖ ^ 2 ∂P ≤ B := by
  have hB0 : 0 ≤ B := by
    have h := hB 0 (fun i ↦ i.elim0) ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    simpa using h
  by_cases hint : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P
  swap
  · rw [integral_undef hint]
    exact hB0
  set s := hU.approx
  have hs : ∀ ω, Tendsto (fun n ↦ s n ω) atTop (𝓝 (U ω)) := hU.tendsto_approx
  set K : ℕ → Submodule ℝ H := fun n ↦ Submodule.span ℝ (Set.range (s n))
  have hK : ∀ n, FiniteDimensional ℝ (K n) := fun n ↦
    FiniteDimensional.span_of_finite ℝ (s n).finite_range
  set g : ℕ → Ω → ℝ := fun n ω ↦
    ∑ j, ⟪((stdOrthonormalBasis ℝ (K n) j : K n) : H), U ω⟫ ^ 2 with hg
  have hgm : ∀ n, AEStronglyMeasurable (g n) P := by
    intro n
    have hc : Continuous fun x : H ↦
        ∑ j, ⟪((stdOrthonormalBasis ℝ (K n) j : K n) : H), x⟫ ^ 2 := by fun_prop
    exact (hc.comp_stronglyMeasurable hU).aestronglyMeasurable
  have hgle : ∀ n ω, g n ω ≤ ‖U ω‖ ^ 2 := fun n ω ↦
    sum_inner_sq_le_norm_sq ((stdOrthonormalBasis ℝ (K n)).orthonormal.comp_linearIsometry
      (K n).subtypeₗᵢ) (U ω)
  have hg0 : ∀ n ω, 0 ≤ g n ω := fun n ω ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hlow : ∀ n ω, (max (‖U ω‖ - ‖U ω - s n ω‖) 0) ^ 2 ≤ g n ω := fun n ω ↦
    norm_sub_le_sum_inner_sq (U ω) (Submodule.subset_span ⟨ω, rfl⟩)
  have hlim : ∀ ω, Tendsto (fun n ↦ g n ω) atTop (𝓝 (‖U ω‖ ^ 2)) := by
    intro ω
    have h1 : Tendsto (fun n ↦ ‖U ω - s n ω‖) atTop (𝓝 0) := by
      have := ((hs ω).const_sub (U ω)).norm
      simpa using this
    have h2 : Tendsto (fun n ↦ (max (‖U ω‖ - ‖U ω - s n ω‖) 0) ^ 2) atTop
        (𝓝 ((max (‖U ω‖ - 0) 0) ^ 2)) :=
      ((((tendsto_const_nhds (x := ‖U ω‖)).sub h1).max
        (tendsto_const_nhds (x := (0 : ℝ)))).pow 2)
    rw [sub_zero, max_eq_left (norm_nonneg _)] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (hlow · ω) (hgle · ω)
  have hconv := tendsto_integral_of_dominated_convergence (fun ω ↦ ‖U ω‖ ^ 2) hgm hint
    (fun n ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 n ω)]
      exact hgle n ω) (ae_of_all _ hlim)
  refine le_of_tendsto' hconv fun n ↦ ?_
  have he := (stdOrthonormalBasis ℝ (K n)).orthonormal.comp_linearIsometry (K n).subtypeₗᵢ
  have hi : ∀ j, Integrable (fun ω ↦
      ⟪((stdOrthonormalBasis ℝ (K n) j : K n) : H), U ω⟫ ^ 2) P := by
    intro j
    refine hint.mono' (((continuous_const.inner continuous_id).comp_stronglyMeasurable
      hU).pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := sum_inner_sq_le_norm_sq he (U ω)
    refine le_trans ?_ this
    exact Finset.single_le_sum (f := fun i ↦ ⟪((stdOrthonormalBasis ℝ (K n) i : K n) : H), U ω⟫ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [hg]
  simp only
  rw [integral_finsetSum _ fun j _ ↦ hi j]
  exact hB _ _ he

end B0142
