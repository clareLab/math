module

public import B0198.Arithmetic.SmoothSum
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

namespace B0198.Arithmetic

open scoped ContDiff ComplexConjugate

noncomputable def intervalWeight : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem intervalWeight_one {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    intervalWeight x = 1 := by
  apply intervalWeight.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(1 / 2 : ℝ) ≤ _ ∧ _ ≤ (1 / 2 : ℝ)
  constructor <;> linarith [hx.1, hx.2]

theorem intervalWeight_zero {x : ℝ} (hx : 3 < x) : intervalWeight x = 0 := by
  apply intervalWeight.zero_of_le_dist
  rw [Real.dist_eq]
  change (1 : ℝ) ≤ _
  exact le_trans (by linarith : (1 : ℝ) ≤ x - 3 / 2) (le_abs_self _)

theorem intervalWeight_support :
    tsupport (fun x => (intervalWeight x : ℂ)) ⊆ Set.Ioi (0 : ℝ) ∧
    HasCompactSupport (fun x => (intervalWeight x : ℂ)) := by
  have he : tsupport (fun x => (intervalWeight x : ℂ)) = tsupport intervalWeight := by
    simp [tsupport, Function.support]
  rw [HasCompactSupport, he]
  refine ⟨?_, intervalWeight.hasCompactSupport⟩
  rw [intervalWeight.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq] at hx
  change |x - 3 / 2| ≤ 1 at hx
  exact show 0 < x by linarith [(abs_le.mp hx).1]

universe u

theorem rectangle_correlation (h : Statements.SmoothRaySum.{u}) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ n → ∀ (B : ℝ), 1 ≤ B → ∀ χ ψ : RayCharacter K,
      χ.Distinct ψ → ψ.Quadratic →
      ‖∑ I ∈ idealsUpTo K (3 * B), (intervalWeight (idealNorm I / B) : ℂ) *
        (χ.value I.val * conj (ψ.value I.val))‖ ≤ C * rayBound n (χ.product ψ) * Real.sqrt B := by
  have hw : ContDiff ℝ ∞ (fun x => (intervalWeight x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp intervalWeight.contDiff
  obtain ⟨C, hc, he⟩ := h n _ hw intervalWeight_support.2 intervalWeight_support.1
  refine ⟨C, hc, fun K _ _ hn B hb χ ψ hd hq => ?_⟩
  have hp := one_pos.trans_le hb
  refine le_trans (le_of_eq (congrArg norm ?_))
    (he K hn (χ.product ψ) (RayCharacter.product_nonprincipal hd hq) B hb)
  symm
  simp_rw [RayCharacter.product_value hq]
  apply finsum_eq_sum_of_support_subset
  intro I hi
  rw [Finset.mem_coe, mem_idealsUpTo (by positivity)]
  by_contra! hlt
  exact hi (by simp [intervalWeight_zero ((lt_div_iff₀ hp).mpr hlt)])

end B0198.Arithmetic
