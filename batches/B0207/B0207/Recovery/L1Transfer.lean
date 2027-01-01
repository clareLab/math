module

public import B0207.Base.Main.HeisenbergNonembedding
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

namespace B0207

noncomputable section

open B0207 B0207.DiscreteHeisenberg

def lOneNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, |v i|

def lOneToDual {n : ℕ} (v : Fin n → ℝ) : StrongDual ℂ (Fin n → ℂ) :=
  ∑ i, (v i : ℂ) • ContinuousLinearMap.proj i

theorem lOneToDual_apply {n : ℕ} (v : Fin n → ℝ) (w : Fin n → ℂ) :
    lOneToDual v w = ∑ i, (v i : ℂ) * w i := by
  simp [lOneToDual]

theorem lOneToDual_sub {n : ℕ} (v v' : Fin n → ℝ) :
    lOneToDual (v - v') = lOneToDual v - lOneToDual v' := by
  ext w
  simp [lOneToDual_apply, sub_mul, Finset.sum_sub_distrib]

theorem norm_lOneToDual {n : ℕ} (v : Fin n → ℝ) : ‖lOneToDual v‖ = lOneNorm v := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _)
      fun w => ?_
    rw [lOneToDual_apply, lOneNorm, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact norm_le_pi_norm w i
  · set w : Fin n → ℂ := fun i => if 0 ≤ v i then 1 else -1
    have hw : ‖w‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      simp only [w]
      split_ifs <;> simp
    have hval : lOneToDual v w = (lOneNorm v : ℂ) := by
      rw [lOneToDual_apply, lOneNorm]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w]
      split_ifs with h
      · rw [abs_of_nonneg h]; simp
      · rw [abs_of_neg (not_le.mp h)]; push_cast; ring
    have := (lOneToDual v).le_opNorm w
    rw [hval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)] at this
    exact this.trans (mul_le_of_le_one_right (norm_nonneg _) hw)

theorem heisenbergBalls_lOne_distortion_unbounded (D : ℝ) :
    ∃ N : ℕ, ∀ (n : ℕ) (f : DiscreteHeisenberg → Fin n → ℝ),
      ¬ HasDistortionLE (fun g h => (wordDist g h : ℝ)) lOneNorm (wordBall N) f D := by
  obtain ⟨N, hN⟩ := heisenbergBallsDualDistortion D
  refine ⟨N, fun n f hf => hN (Fin n → ℂ) (fun g => lOneToDual (f g)) ?_⟩
  obtain ⟨c, hc, hcf⟩ := hf
  refine ⟨c, hc, fun x hx y hy => ?_⟩
  have e : ‖lOneToDual (f x) - lOneToDual (f y)‖ = lOneNorm (f x - f y) := by
    rw [← lOneToDual_sub, norm_lOneToDual]
  simp only [e]
  exact hcf x hx y hy

end

end B0207
