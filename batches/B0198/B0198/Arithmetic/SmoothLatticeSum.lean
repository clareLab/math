module

public import B0198.Arithmetic.LatticeCountBound

public section

namespace B0198.Arithmetic

open MeasureTheory Metric Set Bornology
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem smoothLatticeSum {f : E → F} {r ρ C : ℝ} (n : ℕ)
    (hf : Function.support f ⊆ closedBall 0 r) (hd : ContDiff ℝ ∞ f)
    (hc : 0 ≤ C) (hb : ∀ x, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ C)
    (hp : 0 ≤ ρ) (hr : ρ ≤ 1) (h : ∀ x : E, ∃ w : L, ‖x - w.val‖ ≤ ρ) (a : E) :
    ‖ZLattice.covolume L μ • latticeSum L f a - ∫ x, f x ∂μ‖ ≤
      μ.real (closedBall (0 : E) (r + 2)) * C * ρ ^ (n + 1) := by
  let V := ZLattice.covolume L μ
  let B := μ.real (closedBall (0 : E) (r + 2))
  have hv : 0 < V := ZLattice.covolume_pos L μ
  have hb' (x : E) : ‖iteratedFDeriv ℝ (n + 1) (latticeSum L f) x‖ ≤ B / V * C := by
    refine (latticeSum_derivative L hf hd _ hb x).trans
      (mul_le_mul_of_nonneg_right ((le_div_iff₀ hv).mpr ?_) hc)
    refine latticePoints_upper L μ isBounded_closedBall measurableSet_closedBall h ?_ x
    intro y hy z hz
    rw [mem_closedBall] at hy ⊢
    exact (dist_triangle z y 0).trans (by linarith)
  have hc' : 0 ≤ B := measureReal_nonneg
  have he (x : E) : ‖latticeSum L f a - latticeSum L f x‖ ≤ B / V * C * ρ ^ (n + 1) :=
    (latticeSum_periods L f h).iterated_bound hp (latticeSum_smooth L hf hd)
      (by positivity) n hb' a x
  have hi : Integrable f μ := hd.continuous.integrable_of_hasCompactSupport
    (show HasCompactSupport f from (isCompact_closedBall (0 : E) r).of_isClosed_subset
      isClosed_closure (closure_minimal hf isClosed_closedBall))
  have hs := integrableOn_latticeSum L μ hi (isBounded_closedBall.subset hf)
  have hm := (latticeCell_bounded L).measure_lt_top (μ := μ)
  have ht := integral_mono
    ((integrableOn_const (C := latticeSum L f a) hm.ne).sub hs).norm
    (integrableOn_const hm.ne) he
  have hu := (norm_integral_le_integral_norm _).trans ht
  change ‖∫ x in latticeCell L, latticeSum L f a - latticeSum L f x ∂μ‖ ≤
    ∫ _ in latticeCell L, B / V * C * ρ ^ (n + 1) ∂μ at hu
  rw [integral_sub (integrableOn_const hm.ne) hs, setIntegral_const, setIntegral_const,
    latticeMean L μ hi (isBounded_closedBall.subset hf), smul_eq_mul] at hu
  have hm' : μ.real (latticeCell L) = V :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L μ
      (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ)).symm
  rw [hm', ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hv.ne'] at hu
  exact hu

end B0198.Arithmetic
