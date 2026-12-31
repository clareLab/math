module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0197

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem tendsto_measure_compl_closedBall (ν : Measure X) [IsFiniteMeasure ν] (x₀ : X) :
    Tendsto (fun n : ℕ => ν (closedBall x₀ n)ᶜ) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => (closedBall x₀ n)ᶜ)
    (fun n => MeasurableSet.nullMeasurableSet (MeasurableSet.compl measurableSet_closedBall))
    (fun m n hmn => compl_subset_compl.2 (closedBall_subset_closedBall (by exact_mod_cast hmn)))
    ⟨0, measure_ne_top _ _⟩
  have he : (⋂ n : ℕ, (closedBall x₀ n)ᶜ) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (dist y x₀)
    exact (mem_iInter.1 hy n) hn
  rw [he, measure_empty] at h
  exact h

theorem tendsto_measure_closedBall_singleton (ν : Measure X) [IsFiniteMeasure ν] (a : X) :
    Tendsto (fun m : ℕ => ν (closedBall a (1 / ((m : ℝ) + 1)))) atTop (𝓝 (ν {a})) := by
  have h := tendsto_measure_iInter_atTop (μ := ν)
    (s := fun m : ℕ => closedBall a (1 / ((m : ℝ) + 1)))
    (fun m => MeasurableSet.nullMeasurableSet measurableSet_closedBall)
    (fun m n hmn => closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)))
    ⟨0, measure_ne_top _ _⟩
  have he : (⋂ m : ℕ, closedBall a (1 / ((m : ℝ) + 1))) = {a} := by
    ext y
    simp only [mem_iInter, mem_closedBall, mem_singleton_iff]
    constructor
    · intro hy
      refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      linarith [hy m]
    · rintro rfl m
      rw [dist_self]
      positivity
  rw [he] at h
  exact h

theorem exists_measure_closedBall_lt [ProperSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (hν : ∀ x, ν {x} = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, ν (closedBall x δ) < ε := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_lt] at hcon
  choose x hx using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  set x₀ := x 0
  obtain ⟨R, hR⟩ := ((tendsto_measure_compl_closedBall ν x₀).eventually (gt_mem_nhds hε)).exists
  have hmem : ∀ n, x n ∈ closedBall x₀ (R + 1) := by
    intro n
    by_contra hn
    have hsub : closedBall (x n) (1 / ((n : ℝ) + 1)) ⊆ (closedBall x₀ R)ᶜ := by
      intro y hy hy'
      apply hn
      rw [mem_closedBall] at hy hy' ⊢
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [dist_triangle (x n) y x₀, dist_comm (x n) y]
    exact absurd ((hx n).trans (measure_mono hsub)) (not_le.2 hR)
  obtain ⟨a, -, φ, hφ, hlim⟩ := IsCompact.tendsto_subseq (isCompact_closedBall x₀ (R + 1)) hmem
  have hge : ∀ m : ℕ, ε ≤ ν (closedBall a (1 / ((m : ℝ) + 1))) := by
    intro m
    set η : ℝ := 1 / ((m : ℝ) + 1)
    have hη : 0 < η := by positivity
    have h1 : ∀ᶠ n in atTop, dist (x (φ n)) a < η / 2 :=
      (tendsto_iff_dist_tendsto_zero.1 hlim).eventually (gt_mem_nhds (half_pos hη))
    have h2 : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < η / 2 := by
      have ht : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact ht.eventually (gt_mem_nhds (half_pos hη))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    refine (hx (φ n)).trans (measure_mono fun y hy => ?_)
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle y (x (φ n)) a]
  have h := ge_of_tendsto (tendsto_measure_closedBall_singleton ν a) (Eventually.of_forall hge)
  rw [hν a] at h
  exact absurd hε (not_lt.2 h)

end

end B0197
