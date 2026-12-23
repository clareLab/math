module

public import B0068.Basic

@[expose] public section

namespace B0068

open MeasureTheory ProbabilityTheory Real Set Filter B0049
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [DecidableEq E]

theorem mul_norm_scaledFirstMoment_le {k : ℕ} [NeZero k] {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin k → E} (hM : medianValue w x = bestBlockValue w * firstIntrinsicVolume x)
    (i₀ : Fin k) :
    bestBlockValue w * ‖scaledFirstMoment (normalCone x (x i₀))‖ ≤ ∑ i with x i = x i₀, w i := by
  obtain ⟨f, hf0, hfw, hfv⟩ := exists_dual_vectors hw x
  set b := scaledFirstMoment (normalCone x (x i₀)) with hbdef
  set F := ∑ i with x i = x i₀, f i with hFdef
  have hd : ∀ u, bestBlockValue w * ⟪u, b⟫ = ⟪F, u⟫ := by
    intro u
    have hF : ⟪F, u⟫ = ∑ i, if x i = x i₀ then ⟪f i, u⟫ else 0 := by
      rw [hFdef, sum_inner, Finset.sum_filter]
    have hlin : (fun s ↦ ∑ i, ⟪f i, perturbPoint x (x i₀) u s i⟫) =
        fun s ↦ ∑ i, ⟪f i, x i⟫ + s * ⟪F, u⟫ := by
      ext s
      rw [hF, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : x i = x i₀ <;>
        simp [perturbPoint, h, inner_add_right, real_inner_smul_right]
    have h1 := (hasDerivAt_firstIntrinsicVolume_perturbPoint (x := x) (p := x i₀) ⟨i₀, rfl⟩
      u).const_mul (bestBlockValue w)
    have h2 : HasDerivAt (fun s ↦ ∑ i, ⟪f i, perturbPoint x (x i₀) u s i⟫) ⟪F, u⟫ 0 := by
      rw [hlin]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪F, u⟫).const_add (∑ i, ⟪f i, x i⟫)
    have hloc : IsLocalMin (fun s ↦
        bestBlockValue w * firstIntrinsicVolume (perturbPoint x (x i₀) u s) -
          ∑ i, ⟪f i, perturbPoint x (x i₀) u s i⟫) 0 := by
      refine Eventually.of_forall fun s ↦ ?_
      simp only [perturbPoint_zero, hfv]
      have h3 := inner_sum_le_medianValue (w := w) (perturbPoint x (x i₀) u s) hf0 hfw
      have h4 := medianValue_le_firstIntrinsicVolume w hw (perturbPoint x (x i₀) u s)
      linarith
    have := hloc.hasDerivAt_eq_zero (h1.sub h2)
    linarith
  have hFn : ‖F‖ ≤ ∑ i with x i = x i₀, w i := by
    rw [hFdef]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hfw i)
  have h5 := hd b
  rw [real_inner_self_eq_norm_sq] at h5
  have h6 : ⟪F, b⟫ ≤ (∑ i with x i = x i₀, w i) * ‖b‖ :=
    (real_inner_le_norm F b).trans (mul_le_mul_of_nonneg_right hFn (norm_nonneg b))
  rcases (norm_nonneg b).eq_or_lt with hb0 | hb0
  · rw [← hb0, mul_zero]
    exact Finset.sum_nonneg fun i _ ↦ hw i
  · nlinarith

theorem mul_sin_le_weight {k : ℕ} [NeZero k] {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : Fin k → E} (hM : medianValue w x = bestBlockValue w * firstIntrinsicVolume x)
    (i₀ : Fin k) :
    bestBlockValue w * sin (π * gaussianMass (normalCone x (x i₀))) ≤
      ∑ i with x i = x i₀, w i := by
  have hA := scaledFirstMoment_bound_of_poly polyhedralBound (isClosed_normalCone x (x i₀))
    (convex_normalCone x (x i₀)) (fun g hg t ht ↦ smul_mem_normalCone hg ht)
  exact (mul_le_mul_of_nonneg_left hA (bestBlockValue_nonneg w hw)).trans
    (mul_norm_scaledFirstMoment_le hw hM i₀)

end B0068
