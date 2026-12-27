module

public import SelbergOrthogonality.TwistPrimitive.Slice
public import SelbergOrthogonality.TwistPrimitive.SliceVolume
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Selberg

def unif : Measure ℝ := volume[|Icc (-1 : ℝ) 1]

instance : IsProbabilityMeasure unif :=
  cond_isProbabilityMeasure_of_finite (by simp) (by simp)

theorem unif_apply (s : Set ℝ) : unif s = 2⁻¹ * volume (Icc (-1 : ℝ) 1 ∩ s) := by
  rw [unif, cond_apply measurableSet_Icc, Real.volume_Icc]
  norm_num

theorem pi_unif_eq {κ : Type*} [Fintype κ] :
    Measure.pi (fun _ : κ => unif) = ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card κ •
      volume.restrict (unitCube κ) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    unitCube, ← Set.pi_inter_distrib, volume_pi, Measure.pi_pi, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [unif_apply, Set.inter_comm]

theorem measure_null_of_eventually {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {B : Set Ω} {E : ℕ → Set Ω} (hB : ∀ y ∈ B, ∀ᶠ T in atTop, y ∈ E T)
    (hE : Tendsto (fun T => μ (E T)) atTop (𝓝 0)) : μ B = 0 := by
  have hsub : B ⊆ ⋃ T₀ : ℕ, ⋂ T ∈ Ici T₀, E T := by
    intro y hy
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hB y hy)
    exact mem_iUnion.2 ⟨T₀, mem_iInter₂.2 fun T hT => hT₀ T hT⟩
  refine measure_mono_null hsub (measure_iUnion_null fun T₀ => ?_)
  refine le_antisymm (ge_of_tendsto hE ?_) zero_le
  filter_upwards [eventually_ge_atTop T₀] with T hT
  exact measure_mono (iInter₂_subset T hT)

end Selberg
