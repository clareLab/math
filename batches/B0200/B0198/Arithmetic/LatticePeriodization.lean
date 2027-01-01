module

public import B0198.Arithmetic.CoveringRadius
public import B0198.Arithmetic.PeriodicOscillation
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace B0198.Arithmetic

open Metric Set Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable {f : E → F} {r ρ C : ℝ}

noncomputable def latticeSum (L : Submodule ℤ E) (f : E → F) (x : E) : F :=
  ∑ᶠ z : L, f (x + z.val)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]
    [NormedSpace ℝ F] in
theorem latticeSum_period (f : E → F) (x : E) (w : L) :
    latticeSum L f (x + w.val) = latticeSum L f x := by
  apply finsum_eq_of_bijective (Equiv.addLeft w) (Equiv.addLeft w).bijective
  intro z
  exact congrArg f (add_assoc _ _ _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]
    [NormedSpace ℝ F] in
theorem latticeSum_periods (f : E → F) (h : ∀ x : E, ∃ w : L, ‖x - w.val‖ ≤ ρ) :
    coversByPeriods (latticeSum L f) ρ := by
  intro x
  obtain ⟨w, hw⟩ := h x
  exact ⟨w.val, hw, fun y => latticeSum_period L f y w⟩

omit [NormedSpace ℝ F] in
theorem latticeSum_local (hf : Function.support f ⊆ closedBall 0 r) (x : E) :
    latticeSum L f =ᶠ[𝓝 x] fun y =>
      ∑ z ∈ (latticePoints_finite L x (isBounded_closedBall (x := 0) (r := r + 1))).toFinset,
        f (y + z.val) := by
  filter_upwards [ball_mem_nhds x one_pos] with y hy
  apply finsum_eq_sum_of_support_subset
  intro z hz
  apply (Set.Finite.mem_toFinset _).mpr
  change dist (x + z.val) 0 ≤ r + 1
  have hh : dist (y + z.val) 0 ≤ r := hf hz
  refine (dist_triangle _ (y + z.val) _).trans ?_
  rw [dist_add_right, add_comm r]
  exact add_le_add (by rw [dist_comm]; exact (mem_ball.mp hy).le) hh

theorem latticeSum_smooth (hf : Function.support f ⊆ closedBall 0 r) (hd : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (latticeSum L f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact ContDiffAt.congr_of_eventuallyEq
    (ContDiffAt.sum fun _ _ => hd.contDiffAt.comp _ (contDiffAt_id.add contDiffAt_const))
    (latticeSum_local L hf x)

theorem latticeSum_derivative (hf : Function.support f ⊆ closedBall 0 r)
    (hd : ContDiff ℝ ∞ f) (n : ℕ) (hb : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (x : E) :
    ‖iteratedFDeriv ℝ n (latticeSum L f) x‖ ≤
      Nat.card (latticePoints L x (closedBall 0 (r + 1))) * C := by
  let s := latticePoints_finite L x (isBounded_closedBall (x := 0) (r := r + 1))
  have hl (z : L) (_ : z ∈ s.toFinset) :
      ContDiffAt ℝ n (fun y => f (y + z.val)) x :=
    (hd.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _
      (contDiffAt_id.add contDiffAt_const)
  rw [((latticeSum_local L hf x).iteratedFDeriv ℝ n).self_of_nhds,
    iteratedFDeriv_fun_sum_apply hl]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => C) (fun z _ => ?_)).trans ?_)
  · rw [iteratedFDeriv_comp_add_right]
    exact hb _
  · rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset, Nat.card_coe_set_eq]

end B0198.Arithmetic
