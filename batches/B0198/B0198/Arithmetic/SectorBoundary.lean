module

public import B0198.Arithmetic.RadialCoordinates
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

namespace B0198.Arithmetic

open NumberField InfinitePlace mixedEmbedding fundamentalCone MeasureTheory Set
open scoped Classical Real

abbrev PolarIndex (K : Type*) [Field K] :=
  InfinitePlace K ⊕ {v : InfinitePlace K // IsComplex v}

variable {K : Type*} [Field K] [NumberField K]

theorem polarIndex_card (K : Type*) [Field K] [NumberField K] :
    Module.finrank ℝ (mixedSpace K) = Fintype.card (PolarIndex K) := by
  rw [mixedEmbedding.finrank, ← card_add_two_mul_card_eq_rank, Fintype.card_sum,
    card_eq_nrRealPlaces_add_nrComplexPlaces, two_mul, add_assoc]

noncomputable def polarMap (x : PolarIndex K → ℝ) : mixedSpace K :=
  let r := radialMap (fun w => x (.inl w))
  (fun w => r w.val, fun w => (r w.val : ℂ) *
    Complex.exp (((2 * π * x (.inr w) - π : ℝ) : ℂ) * Complex.I))

theorem polarMap_smooth : ContDiff ℝ 1 (polarMap (K := K)) := by
  have hr : ContDiff ℝ 1 (fun x : PolarIndex K → ℝ => radialMap (fun w => x (.inl w))) :=
    radialMap_smooth.comp (show ContDiff ℝ 1
      (fun x : PolarIndex K → ℝ => fun w => x (.inl w)) by fun_prop)
  unfold polarMap
  apply ContDiff.prodMk
  · exact contDiff_pi.mpr fun w => (contDiff_pi.mp hr) w.val
  · apply contDiff_pi.mpr
    intro w
    have hw := (contDiff_pi.mp hr) w.val
    apply ContDiff.mul
    · exact Complex.ofRealCLM.contDiff.comp hw
    · apply (Complex.contDiff_exp (𝕜 := ℝ)).comp
      apply ContDiff.mul _ contDiff_const
      exact Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ 1 (fun x : PolarIndex K → ℝ => 2 * π * x (.inr w) - π) by fun_prop)

theorem frontier_polar {z : mixedSpace K} (hz : z ∈ frontier (plusPart (normLeOne K))) :
    ∃ x ∈ Icc (0 : PolarIndex K → ℝ) 1, polarMap x = z ∧ ∃ i, x i = 0 ∨ x i = 1 := by
  obtain ⟨r, hr, he, i, hi⟩ := frontier_radial (frontier_plusPart_subset hz)
  let a (w : {v : InfinitePlace K // IsComplex v}) := (Complex.arg (z.2 w) + π) / (2 * π)
  let x : PolarIndex K → ℝ := Sum.elim r a
  have ha (w) : a w ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg (z.2 w)]) (by positivity), ?_⟩
    unfold a
    rw [div_le_iff₀ Real.two_pi_pos]
    linarith [Complex.arg_le_pi (z.2 w)]
  have hx (j) : x j ∈ Icc (0 : ℝ) 1 := by
    cases j with
    | inl v => exact ⟨hr.1 v, hr.2 v⟩
    | inr w => exact ha w
  refine ⟨x, ⟨fun j => (hx j).1, fun j => (hx j).2⟩, ?_, .inl i, hi⟩
  apply Prod.ext
  · funext w
    have hn : 0 ≤ z.1 w :=
      closure_minimal (t := {y : mixedSpace K | 0 ≤ y.1 w})
        (fun _ h => (h.2 w).le) (isClosed_le continuous_const (by fun_prop)) hz.1
    change radialMap r w.val = z.1 w
    rw [he, normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.property,
      Real.norm_of_nonneg hn]
  · funext w
    have h : 2 * π * a w - π = Complex.arg (z.2 w) := by
      unfold a
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', add_sub_cancel_right]
    change (radialMap r w.val : ℂ) * Complex.exp (((2 * π * a w - π : ℝ) : ℂ) *
      Complex.I) = z.2 w
    rw [he, normAtAllPlaces_apply, normAtPlace_apply_of_isComplex w.property, h,
      Complex.norm_mul_exp_arg_mul_I]

theorem signedSector_boundary_bound (t : RealSigns K) :
    LinearVolumeBound volume (frontier (signedSector t)) := by
  apply volume_bound_of_faces volume (polarIndex_card K)
    ((negAt t).contDiff.comp polarMap_smooth)
  intro z hz
  rw [signedSector, ← (negAt t).coe_toHomeomorph, ← Homeomorph.preimage_frontier,
    (negAt t).coe_toHomeomorph] at hz
  obtain ⟨x, hx, he, hi⟩ := frontier_polar (z := negAt t z) hz
  refine ⟨x, hx, ?_, hi⟩
  rw [Function.comp_apply, he]
  simpa only [negAt_symm] using (negAt t).symm_apply_apply z

end B0198.Arithmetic
