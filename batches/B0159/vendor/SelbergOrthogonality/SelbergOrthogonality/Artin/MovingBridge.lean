module

public import SelbergOrthogonality.Artin.MovingTwo
public import SelbergOrthogonality.TwistPrimitive.Laplace

@[expose] public section

noncomputable section

open Complex Real Set MeasureTheory

namespace Selberg.Artin.Profile

lemma prof_supp {m δ : ℝ} (hδ : 0 < δ) : Function.support (prof m δ) ⊆ Icc 0 m := by
  intro v hv
  by_contra h
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  apply hv
  rcases h with h | h
  · exact prof_zero hδ (Or.inl (by linarith))
  · exact prof_zero hδ (Or.inr (by linarith))

theorem prof_bump {m δ : ℝ} (hδ : 0 < δ) : Selberg.Explicit.Bump (prof m δ) :=
  ⟨prof_smooth m δ, HasCompactSupport.intro' isCompact_Icc isClosed_Icc fun v hv => by
    by_contra h
    exact hv (prof_supp hδ h)⟩

theorem lap_prof {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (x : ℝ) :
    (Selberg.Explicit.lap (prof m δ) (1 / 2 - x * I)).re = ph m δ x := by
  unfold Selberg.Explicit.lap ph
  congr 1
  have e : ∀ ξ : ℝ, prof m δ ξ * cexp ((1 / 2 - (x : ℂ) * I - 1 / 2) * ξ) =
      prof m δ ξ * cexp (-(x : ℂ) * I * ξ) := fun ξ => by ring_nf
  simp_rw [e]
  rw [intervalIntegral.integral_of_le hm.le, ← integral_Icc_eq_integral_Ioc]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
  have : prof m δ v = 0 := by
    by_contra h
    exact hv (prof_supp hδ h)
  rw [this, zero_mul]

end Selberg.Artin.Profile
