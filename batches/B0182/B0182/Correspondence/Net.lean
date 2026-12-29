module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

namespace B0182

open Metric Set
open scoped NNReal BoundedContinuousFunction

section Net

theorem isClosed_lipschitz_norm_le_one (α : Type*) [PseudoMetricSpace α] (L : ℝ≥0) :
    IsClosed {g : α →ᵇ ℂ | LipschitzWith L g ∧ ∀ x, ‖g x‖ ≤ 1} := by
  have h1 : {g : α →ᵇ ℂ | LipschitzWith L g} =
      ⋂ x, ⋂ y, {g : α →ᵇ ℂ | dist (g x) (g y) ≤ L * dist x y} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    exact lipschitzWith_iff_dist_le_mul
  have h2 : {g : α →ᵇ ℂ | ∀ x, ‖g x‖ ≤ 1} = ⋂ x, {g : α →ᵇ ℂ | ‖g x‖ ≤ 1} := by
    ext g
    simp
  rw [ofPred_and, h1, h2]
  refine (isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
    (isClosed_iInter fun x => ?_)
  · exact isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  · exact isClosed_le (continuous_eval_const x).norm continuous_const

theorem exists_finset_lipschitz_net {E : Type*} [PseudoMetricSpace E] (K : Set E)
    (hK : IsCompact K) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (E → ℂ), (∀ F ∈ N, LipschitzOnWith L F K ∧ ∀ x ∈ K, ‖F x‖ ≤ 1) ∧
      ∀ F : E → ℂ, LipschitzOnWith L F K → (∀ x ∈ K, ‖F x‖ ≤ 1) →
        ∃ F' ∈ N, ∀ x ∈ K, dist (F x) (F' x) < ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let A := {g : K →ᵇ ℂ | LipschitzWith L g ∧ ∀ x, ‖g x‖ ≤ 1}
  have hAc : IsCompact A := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (closedBall (0 : ℂ) 1)
      (isCompact_closedBall 0 1) A (isClosed_lipschitz_norm_le_one K L)
      (fun g x hg => mem_closedBall_zero_iff.2 (hg.2 x)) ?_
    exact (LipschitzWith.uniformEquicontinuous (fun g : A => ((g : K →ᵇ ℂ) : K → ℂ)) L
      fun g => g.2.1).equicontinuous
  obtain ⟨T, hTA, hT, hcov⟩ := finite_cover_balls_of_compact hAc hε
  let ext : (K →ᵇ ℂ) → E → ℂ := fun g x => if h : x ∈ K then g ⟨x, h⟩ else 0
  refine ⟨hT.toFinset.image ext, ?_, ?_⟩
  · intro F hF
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hF
    have hgA := hTA (hT.mem_toFinset.1 hg)
    refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
    · have ex : ext g x = g ⟨x, hx⟩ := dite_eq_left hx
      have ey : ext g y = g ⟨y, hy⟩ := dite_eq_left hy
      rw [ex, ey]
      exact hgA.1 ⟨x, hx⟩ ⟨y, hy⟩
    · have ex : ext g x = g ⟨x, hx⟩ := dite_eq_left hx
      rw [ex]
      exact hgA.2 ⟨x, hx⟩
  · intro F hF hF1
    let g : K →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
      ⟨fun x : K => F x, hF.to_restrict.continuous⟩ 2 fun x y =>
        (dist_le_norm_add_norm (F x) (F y)).trans (by linarith [hF1 x x.2, hF1 y y.2])
    have hg : g ∈ A := ⟨hF.to_restrict, fun x => hF1 x x.2⟩
    obtain ⟨g', hg', hgg'⟩ := mem_iUnion₂.1 (hcov hg)
    refine ⟨ext g', Finset.mem_image.2 ⟨g', hT.mem_toFinset.2 hg', rfl⟩, fun x hx => ?_⟩
    have ex : ext g' x = g' ⟨x, hx⟩ := dite_eq_left hx
    rw [ex]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := g') ⟨x, hx⟩).trans_lt
      (mem_ball.1 hgg')

end Net

end B0182
