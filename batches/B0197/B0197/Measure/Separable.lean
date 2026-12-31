module

public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Analysis.Normed.Module.WeakDual

@[expose] public section

namespace B0197

open TopologicalSpace Filter Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X]

theorem secondCountableTopology_onePoint [SecondCountableTopology X] [LocallyCompactSpace X]
    [T2Space X] : SecondCountableTopology (OnePoint X) := by
  set K := CompactExhaustion.choice X
  let B : Set (Set (OnePoint X)) :=
    ((fun U : Set X => ((↑) '' U : Set (OnePoint X))) '' countableBasis X) ∪
      Set.range fun n : ℕ => ((↑) '' (K n : Set X) : Set (OnePoint X))ᶜ
  refine IsTopologicalBasis.secondCountableTopology (b := B) ?_ ?_
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u (⟨U, hU, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpen_image_coe.2 (isOpen_of_mem_countableBasis hU)
      · exact OnePoint.isOpen_compl_image_coe.2 ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro a u ha hu
      induction a with
      | infty =>
        obtain ⟨n, hn⟩ :=
          K.exists_superset_of_isCompact ((OnePoint.isOpen_iff_of_mem ha).1 hu).2
        refine ⟨_, Or.inr ⟨n, rfl⟩, OnePoint.infty_notMem_image_coe, fun y hy => ?_⟩
        induction y with
        | infty => exact ha
        | coe y =>
          by_contra h
          exact hy ⟨y, hn h, rfl⟩
      | coe x =>
        have ho : IsOpen ((↑) ⁻¹' u : Set X) := hu.preimage OnePoint.continuous_coe
        obtain ⟨U, hU, hxU, hUu⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open ha ho
        exact ⟨_, Or.inl ⟨U, hU, rfl⟩, ⟨x, hxU, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hUu hy⟩
  · exact ((countable_countableBasis X).image _).union (Set.countable_range _)

variable {E : Type*} [NormedAddCommGroup E]

theorem isometry_toOnePoint [R1Space X] :
    Isometry fun f : ZeroAtInftyContinuousMap X E => f.toOnePoint := by
  refine Isometry.of_dist_eq fun f g => le_antisymm ?_ ?_
  · refine (ContinuousMap.dist_le dist_nonneg).2 fun y => ?_
    induction y with
    | infty => simp
    | coe x =>
      rw [ZeroAtInftyContinuousMap.toOnePoint_coe, ZeroAtInftyContinuousMap.toOnePoint_coe,
        ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x
  · rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x => ?_
    have h := ContinuousMap.dist_apply_le_dist (f := f.toOnePoint) (g := g.toOnePoint)
      (x : OnePoint X)
    rwa [ZeroAtInftyContinuousMap.toOnePoint_coe, ZeroAtInftyContinuousMap.toOnePoint_coe] at h

theorem secondCountableTopology_zeroAtInfty [SecondCountableTopology X] [LocallyCompactSpace X]
    [T2Space X] [SecondCountableTopology E] :
    SecondCountableTopology (ZeroAtInftyContinuousMap X E) := by
  have := secondCountableTopology_onePoint (X := X)
  exact (isometry_toOnePoint (X := X) (E := E)).isEmbedding.secondCountableTopology

theorem exists_weakStar_subseq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SeparableSpace V] {Λ : ℕ → StrongDual ℝ V} {M : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (L : StrongDual ℝ V), StrictMono φ ∧ ‖L‖ ≤ M ∧
      ∀ G, Tendsto (fun n => Λ (φ n) G) atTop (𝓝 (L G)) := by
  have hs := WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := V) 0 M
  obtain ⟨L, hL, φ, hφ, hlim⟩ := hs (x := fun n => StrongDual.toWeakDual (Λ n)) fun n => by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      StrongDual.toStrongDual_toWeakDual]
    exact hM n
  refine ⟨φ, WeakDual.toStrongDual L, hφ, ?_, fun G => ?_⟩
  · simpa [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hL
  · exact ((WeakDual.eval_continuous G).tendsto L).comp hlim

end

end B0197
