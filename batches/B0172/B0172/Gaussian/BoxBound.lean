module

public import B0172.Gaussian.GramLaw
public import B0172.Gaussian.Density
public import B0172.Kernel.Comparison
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {d : ℕ}

theorem stdGaussian_le_volume {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) S ≤
      ENNReal.ofReal ((√(2 * π)) ^ d)⁻¹ * volume S := by
  rw [stdGaussian_eq_withDensity, withDensity_apply _ hS, ← setLIntegral_const]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  unfold gaussianDensity
  have : exp (-‖x‖ ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x‖])
  have hp : 0 ≤ ((√(2 * π)) ^ d)⁻¹ := by positivity
  nlinarith

theorem volume_box (a : Fin d → ℝ) {L : ℝ} (_hL : 0 ≤ L) :
    volume {y : EuclideanSpace ℝ (Fin d) | ∀ r, a r ≤ y r ∧ y r ≤ a r + L} =
      ENNReal.ofReal L ^ d := by
  have e : {y : EuclideanSpace ℝ (Fin d) | ∀ r, a r ≤ y r ∧ y r ≤ a r + L} =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Icc a (fun r ↦ a r + L) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def]
    exact forall_and
  rw [e, (PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

theorem measurableSet_box (a : Fin d → ℝ) (L : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ∀ r, a r ≤ y r ∧ y r ≤ a r + L} := by
  have e : {y : EuclideanSpace ℝ (Fin d) | ∀ r, a r ≤ y r ∧ y r ≤ a r + L} =
      ⋂ r, ({y : EuclideanSpace ℝ (Fin d) | a r ≤ y r} ∩ {y | y r ≤ a r + L}) := by
    ext y
    simp
  rw [e]
  exact MeasurableSet.iInter fun r ↦ (measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))

theorem exists_measureReal_box_le {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    ∃ K : ℝ, ∀ (N : ℕ) (v : Fin d → EuclideanSpace ℝ (Fin N)), (∀ r s, ⟪v r, v s⟫ = G r s) →
      ∀ (a : Fin d → ℝ) (L : ℝ), 0 ≤ L →
        (stdGaussian (EuclideanSpace ℝ (Fin N))).real
          {x | ∀ r, a r ≤ ⟪v r, x⟫ ∧ ⟪v r, x⟫ ≤ a r + L} ≤ K * L ^ d := by
  obtain ⟨X, hX⟩ := exists_eq_sum_mul_of_posSemidef hG.posSemidef
  set w : Fin d → EuclideanSpace ℝ (Fin d) := fun r ↦ WithLp.toLp 2 fun c ↦ X c r
  have hw : ∀ r s, ⟪w r, w s⟫ = G r s := fun r s ↦ by
    rw [hX, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [w, RCLike.inner_apply, conj_trivial]
    ring
  have hind : ∀ t : Fin d → ℝ, ∑ r, t r • w r = 0 → t = 0 := by
    intro t ht
    have h0 : ∑ r, ∑ s, t r * t s * G r s = 0 := by
      have := norm_sum_smul_sq_eq w t
      rw [ht, norm_zero] at this
      simp_rw [hw] at this
      linarith [this]
    by_contra hne
    have hpos := hG.dotProduct_mulVec_pos hne
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at hpos
    have e : ∑ r, ∑ s, t r * (G r s * t s) = ∑ r, ∑ s, t r * t s * G r s := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    linarith
  have hspan : ∀ x : EuclideanSpace ℝ (Fin d), (∀ r, ⟪w r, x⟫ = 0) → x = 0 := by
    intro x hx
    rcases isEmpty_or_nonempty (Fin d) with hd | hd
    · exact PiLp.ext fun i ↦ (IsEmpty.false i).elim
    have hli : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro t ht i
      exact congrFun (hind t ht) i
    have htop : Submodule.span ℝ (range w) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp)
    have hmem : x ∈ Submodule.span ℝ (range w) := htop ▸ Submodule.mem_top
    obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    have : ⟪∑ r, t r • w r, ∑ r, t r • w r⟫ = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [real_inner_smul_left, hx r, mul_zero]
    exact inner_self_eq_zero.1 this
  set M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (innerMap w).toLinearMap
  have hdet : LinearMap.det M ≠ 0 := by
    intro h0
    obtain ⟨x, hxk, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    refine hx0 (hspan x fun r ↦ ?_)
    have : M x = 0 := hxk
    have h := congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y r) this
    simpa [M, innerMap_apply] using h
  refine ⟨((√(2 * π)) ^ d)⁻¹ * |(LinearMap.det M)⁻¹|, fun N v hv a L hL ↦ ?_⟩
  set B := {y : EuclideanSpace ℝ (Fin d) | ∀ r, a r ≤ y r ∧ y r ≤ a r + L}
  have hB : MeasurableSet B := measurableSet_box a L
  have e1 : {x : EuclideanSpace ℝ (Fin N) | ∀ r, a r ≤ ⟪v r, x⟫ ∧ ⟪v r, x⟫ ≤ a r + L} =
      innerMap v ⁻¹' B := rfl
  have hvw : ∀ r s, ⟪v r, v s⟫ = ⟪w r, w s⟫ := fun r s ↦ by rw [hv, hw]
  rw [e1, measureReal_def, measure_preimage_innerMap_eq hvw hB]
  have e2 : (innerMap w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⁻¹' B =
      M ⁻¹' B := rfl
  rw [e2]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (stdGaussian_le_volume (hB.preimage M.continuous_of_finiteDimensional.measurable)).trans
    ?_
  rw [Measure.addHaar_preimage_linearMap _ hdet, volume_box a hL, ← ENNReal.ofReal_pow hL,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by ring_nf)

end B0172
