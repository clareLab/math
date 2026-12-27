module

public import B0142.Recovery.Projection

@[expose] public section

namespace B0142

open Real Set WithLp
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}

noncomputable def extendedCoordinates (e : Fin k → H) (x : H) : EuclideanSpace ℝ (Fin (k + 1)) :=
  toLp 2 fun i ↦ if h : (i : ℕ) < k then ⟪e ⟨i, h⟩, x⟫ else √(1 - ∑ j, ⟪e j, x⟫ ^ 2)

theorem extendedCoordinates_castSucc (e : Fin k → H) (x : H) (j : Fin k) :
    extendedCoordinates e x (Fin.castSucc j) = ⟪e j, x⟫ := by
  simp [extendedCoordinates, j.isLt]

theorem extendedCoordinates_last (e : Fin k → H) (x : H) :
    extendedCoordinates e x (Fin.last k) = √(1 - ∑ j, ⟪e j, x⟫ ^ 2) := by
  simp [extendedCoordinates]

theorem continuous_extendedCoordinates (e : Fin k → H) :
    Continuous (extendedCoordinates e) := by
  unfold extendedCoordinates
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases h : (i : ℕ) < k
  · simp only [h, dite_true]
    fun_prop
  · simp only [h, dite_false]
    fun_prop

theorem norm_extendedCoordinates {e : Fin k → H} (he : Orthonormal ℝ e) {x : H} (hx : ‖x‖ ≤ 1) :
    ‖extendedCoordinates e x‖ = 1 := by
  have hB : ∑ j, ⟪e j, x⟫ ^ 2 ≤ 1 :=
    (sum_inner_sq_le_norm_sq he x).trans (by nlinarith [norm_nonneg x])
  have h2 : ‖extendedCoordinates e x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp_rw [extendedCoordinates_castSucc, extendedCoordinates_last]
    rw [sq_sqrt (by linarith)]
    ring
  have h0 := norm_nonneg (extendedCoordinates e x)
  nlinarith

end B0142
