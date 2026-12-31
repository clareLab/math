module

public import B0197.Profile.Extraction
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem exists_tendsto_subseq_of_lipschitz [Fact (0 < k)] (φ : ℕ → HorizontalFields k)
    {B R K : ℝ} (hK0 : 0 ≤ K) (hB : ∀ n x, ‖φ n x‖ ≤ B)
    (hR : ∀ n x, R < heisDist 1 x → φ n x = 0)
    (hK : ∀ n x y, ‖φ n x - φ n y‖ ≤ K * heisDist x y) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ φ₀ : HorizontalFields k,
      Tendsto (fun n => φ (ψ n)) atTop (𝓝 φ₀) := by
  set S := closedBall (1 : Heis k) R
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let f : ℕ → BoundedContinuousFunction S (HorizontalSpace k) := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => φ n x, (map_continuous (φ n)).comp continuous_subtype_val⟩
  have hf : ∀ n (x : S), f n x = φ n x := fun n x => rfl
  set A := Set.range f
  have hlip : ∀ n, LipschitzWith ⟨K, hK0⟩ (f n) := fun n =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [hf, hf, dist_eq_norm, Subtype.dist_eq, dist_eq_heisDist]
      exact hK n x y
  have heq : Equicontinuous ((↑) : A → S → HorizontalSpace k) := by
    have h := LipschitzWith.uniformEquicontinuous (fun a : A => (a : S → HorizontalSpace k))
      ⟨K, hK0⟩ fun a => by
        obtain ⟨n, hn⟩ := a.2
        rw [← hn]
        exact hlip n
    exact h.equicontinuous
  have hcpt := BoundedContinuousFunction.arzela_ascoli (closedBall (0 : HorizontalSpace k) B)
    (isCompact_closedBall _ _) A (fun g x hg => by
      obtain ⟨n, rfl⟩ := hg
      rw [mem_closedBall, dist_zero_right, hf]
      exact hB n x) heq
  obtain ⟨g, -, ψ, hψ, hlim⟩ := hcpt.tendsto_subseq fun n => subset_closure (Set.mem_range_self n)
  have hdist : ∀ a b, dist (φ a) (φ b) ≤ dist (f a) (f b) := fun a b => by
    rw [dist_eq_norm]
    refine norm_zeroAtInfty_le dist_nonneg fun x => ?_
    rw [sub_apply]
    by_cases hx : x ∈ S
    · have := BoundedContinuousFunction.dist_coe_le_dist (f := f a) (g := f b) ⟨x, hx⟩
      rwa [hf, hf, dist_eq_norm] at this
    · rw [mem_closedBall, dist_eq_heisDist, heisDist_comm, not_le] at hx
      rw [hR a x hx, hR b x hx, sub_zero, norm_zero]
      exact dist_nonneg
  have hc : CauchySeq fun n => φ (ψ n) := by
    have hc' := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hc' ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc' ε hε
    exact ⟨N, fun m hm n hn => lt_of_le_of_lt (hdist _ _) (hN m hm n hn)⟩
  obtain ⟨φ₀, hφ₀⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨ψ, hψ, φ₀, hφ₀⟩

end

end B0197
