module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace B0198.Moment.Means

open Filter Topology

theorem tendsto_re_div_of_bound {S : ℕ → ℂ} {N ε : ℕ → ℝ} (hN : ∀ᶠ X in atTop, 0 < N X)
    (hε : Tendsto ε atTop (𝓝 0)) (hS : ∀ᶠ X in atTop, ‖S X‖ ≤ ε X * N X) :
    Tendsto (fun X => (S X).re / N X) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ hε
  filter_upwards [hN, hS] with X hX hSX
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hX, div_le_iff₀ hX]
  exact (Complex.abs_re_le_norm (S X)).trans hSX

theorem tendsto_loglog_atTop :
    Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_inv_loglog_pow (M : ℕ) (hM : 0 < M) :
    Tendsto (fun X : ℕ => (Real.log (Real.log X) ^ M)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hM.ne').comp tendsto_loglog_atTop)

end B0198.Moment.Means
