module

public import B0182.Correspondence.LimitKernel
public import B0182.Correspondence.System
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology Metric
open scoped ENNReal

attribute [local instance] shiftAction measurableConstVAdd_closedBall

variable {m : ℕ} [NeZero m]

theorem empiricalMeasure_fixed {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → closedBall (0 : ℂ) 1) (L : (ℕ →₀ ZMod m) →+ G) {γ : ℕ →₀ ZMod m} (h : L γ = 0) :
    empiricalMeasure f L {x | γ +ᵥ x = x} = 1 := by
  have hc : IsClosed {x : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1 | γ +ᵥ x = x} :=
    isClosed_eq (continuous_shift_closedBall γ) continuous_id
  have he (x : G) : γ +ᵥ orbitPoint f L x = orbitPoint f L x := by
    rw [vadd_orbitPoint, h, add_zero]
  refine Eq.trans ?_ (measure_univ (μ := empiricalMeasure f L))
  rw [empiricalMeasure_apply f L hc.measurableSet,
    empiricalMeasure_apply f L MeasurableSet.univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Set.indicator_of_mem (show orbitPoint f L x ∈ {y | γ +ᵥ y = y} from he x),
    Set.indicator_univ]

theorem ae_fixed_limitKernel {G : ℕ → Type} [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)]
    (f : ∀ j, G j → closedBall (0 : ℂ) 1) (L : ∀ j, (ℕ →₀ ZMod m) →+ G j)
    (ν : ProbabilityMeasure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))
    (hlim : Tendsto (fun j => empiricalProbability (f j) (L j)) atTop (𝓝 ν))
    (γ : ℕ →₀ ZMod m) (hγ : γ ∈ limitKernel L (Ultrafilter.of atTop)) :
    ∀ᵐ x ∂(ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)), γ +ᵥ x = x := by
  let S := {x : (ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1 | γ +ᵥ x = x}
  have hc : IsClosed S := isClosed_eq (continuous_shift_closedBall γ) continuous_id
  have : CompactSpace (closedBall (0 : ℂ) 1) := compactSpace_closedBall_complex
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (hlim.mono_left (Ultrafilter.of_le atTop)) hc
  have he : Tendsto (fun j => (empiricalProbability (f j) (L j) :
      Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) S)
      (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    change ∀ᶠ j in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), L j γ = 0 at hγ
    exact hγ.mono fun j hj => (empiricalMeasure_fixed (f j) (L j) hj).symm
  exact (mem_ae_iff_prob_eq_one hc.measurableSet).2
    (le_antisymm prob_le_one (he.limsup_eq.symm.le.trans h))

end B0182
