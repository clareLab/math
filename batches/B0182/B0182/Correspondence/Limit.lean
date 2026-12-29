module

public import B0182.ShiftSystem.Subgroup
public import B0182.HostKra.Average
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Sequences

@[expose] public section

namespace B0182

open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal

attribute [local instance] shiftAction

section Limit

variable {Λ : Type*} [AddCommGroup Λ]

theorem compactSpace_closedBall_complex : CompactSpace (closedBall (0 : ℂ) 1) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

theorem continuous_shift_closedBall (l : Λ) :
    Continuous fun ζ : Λ → closedBall (0 : ℂ) 1 => l +ᵥ ζ :=
  continuous_pi fun _ => continuous_apply _

def orbitPoint {G : Type*} [AddCommGroup G] (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G)
    (x : G) : Λ → closedBall (0 : ℂ) 1 :=
  fun l => f (x + L l)

theorem vadd_orbitPoint {G : Type*} [AddCommGroup G] (f : G → closedBall (0 : ℂ) 1)
    (L : Λ →+ G) (x : G) (l : Λ) : l +ᵥ orbitPoint f L x = orbitPoint f L (x + L l) := by
  funext l'
  change f (x + L (l' + l)) = f (x + L l + L l')
  congr 1
  rw [map_add]
  abel

noncomputable def empiricalMeasure {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G) : Measure (Λ → closedBall (0 : ℂ) 1) :=
  ∑ x : G, (Fintype.card G : ℝ≥0∞)⁻¹ • Measure.dirac (orbitPoint f L x)

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem empiricalMeasure_apply (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G)
    {s : Set (Λ → closedBall (0 : ℂ) 1)} (hs : MeasurableSet s) :
    empiricalMeasure f L s =
      ∑ x : G, (Fintype.card G : ℝ≥0∞)⁻¹ * s.indicator 1 (orbitPoint f L x) := by
  simp only [empiricalMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs]

instance isProbabilityMeasure_empiricalMeasure (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G) :
    IsProbabilityMeasure (empiricalMeasure f L) := by
  constructor
  rw [empiricalMeasure_apply f L MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

theorem map_vadd_empiricalMeasure [Countable Λ] (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G)
    (l : Λ) : Measure.map (l +ᵥ ·) (empiricalMeasure f L) = empiricalMeasure f L := by
  have hm : Measurable fun ζ : Λ → closedBall (0 : ℂ) 1 => l +ᵥ ζ :=
    (continuous_shift_closedBall l).measurable
  ext s hs
  rw [Measure.map_apply hm hs, empiricalMeasure_apply f L (hm hs), empiricalMeasure_apply f L hs]
  refine Fintype.sum_equiv (Equiv.addRight (L l)) _ _ fun x => ?_
  classical
  simp only [Equiv.coe_addRight]
  rw [← vadd_orbitPoint]
  simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply]

theorem integral_empiricalMeasure (f : G → closedBall (0 : ℂ) 1) (L : Λ →+ G)
    {φ : (Λ → closedBall (0 : ℂ) 1) → ℂ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ ζ, ‖φ ζ‖ ≤ C) :
    ∫ ζ, φ ζ ∂empiricalMeasure f L = 𝔼 x, φ (orbitPoint f L x) := by
  rw [empiricalMeasure, integral_finsetSum_measure fun x _ =>
    (integrable_of_bound hφ hC).smul_measure (ENNReal.inv_ne_top.2 (by simp))]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hφ.stronglyMeasurable, Complex.real_smul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.card_univ]
  push_cast
  ring

theorem exists_subseq_tendsto_invariant [Countable Λ]
    (μ : ℕ → ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1))
    (hμ : ∀ n (l : Λ), Measure.map (l +ᵥ ·) (μ n : Measure (Λ → closedBall (0 : ℂ) 1)) = μ n) :
    ∃ (ν : ProbabilityMeasure (Λ → closedBall (0 : ℂ) 1)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧
        ∀ l : Λ, Measure.map (l +ᵥ ·) (ν : Measure (Λ → closedBall (0 : ℂ) 1)) = ν := by
  have := compactSpace_closedBall_complex
  obtain ⟨ν, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq μ
  refine ⟨ν, φ, hφ, hlim, fun l => ?_⟩
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
    (continuous_shift_closedBall l)
  have e : (fun n => ((μ ∘ φ) n).map (l +ᵥ ·)) = μ ∘ φ :=
    funext fun n => Subtype.ext (hμ (φ n) l)
  rw [e] at h1
  have h2 := tendsto_nhds_unique h1 hlim
  exact congrArg Subtype.val h2

end Limit

end B0182
