module

public import B0059.ControlledPhase.Chars

@[expose] public section

namespace B0059

open Matrix Statements

noncomputable section

theorem norm_sq_phase_expand (a : Fin 4 → ℂ) (w : Target) :
    ((‖∑ j, a j * phase w j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, a j * star (a k) * (star (phase w k) * phase w j) := by
  rw [← mul_star_self_eq, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul']
  ring

theorem sum_sq_phase (c : Fin 4 → ℂ) :
    ∑ w : Target, ‖∑ j, c j * phase w j‖ ^ 2 = 64 * ∑ j, ‖c j‖ ^ 2 := by
  have e : ∀ j k, ∑ w : Target, c j * star (c k) * (star (phase w k) * phase w j) =
      if k = j then 64 * ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro j k
    rw [← Finset.mul_sum, sum_phase2]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_star_self_eq]
      ring
    · rw [ite_eq_right hkj, ite_eq_right hkj, mul_zero]
  apply Complex.ofReal_injective
  calc ((∑ w : Target, ‖∑ j, c j * phase w j‖ ^ 2 : ℝ) : ℂ)
      = ∑ w : Target, ∑ j, ∑ k, c j * star (c k) * (star (phase w k) * phase w j) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun w _ => norm_sq_phase_expand c w
    _ = ∑ j, ∑ k, ∑ w : Target, c j * star (c k) * (star (phase w k) * phase w j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ k, if k = j then 64 * ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e j k
    _ = ((64 * ∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        push_cast
        rw [Finset.mul_sum]

theorem fourth_moment (κ ξ : Fin 4 → ℂ) :
    ∑ w : Target, ‖∑ j, star (κ j) * phase w j‖ ^ 2 * ‖∑ j, star (ξ j) * phase w j‖ ^ 2 =
      64 * ((∑ j, ‖κ j‖ ^ 2) * (∑ j, ‖ξ j‖ ^ 2) + ‖∑ j, star (ξ j) * κ j‖ ^ 2 -
        ∑ j, ‖κ j‖ ^ 2 * ‖ξ j‖ ^ 2) := by
  apply Complex.ofReal_injective
  have step : ((∑ w : Target, ‖∑ j, star (κ j) * phase w j‖ ^ 2 *
      ‖∑ j, star (ξ j) * phase w j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ l, ∑ k, ∑ m, star (κ j) * star (star (κ k)) * (star (ξ l) * star (star (ξ m))) *
        (if (k = j ∧ m = l) ∨ (k = l ∧ m = j) then 64 else 0) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, norm_sq_phase_expand, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sum_phase4 k j m l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [step]
  simp only [star_star]
  simp +decide only [Fin.sum_univ_four, Fin.isValue, mul_ite, mul_zero,
    ite_true, ite_false]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_ofNat, ← mul_star_self_eq, star_add, star_mul', star_star]
  ring

end

end B0059
