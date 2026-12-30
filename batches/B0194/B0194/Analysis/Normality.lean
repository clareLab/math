module

public import B0194.Analysis.Dimension

@[expose] public noncomputable section

namespace B0194

open Filter Topology
open scoped Classical

variable {ι G : Type*} [Group G]

theorem topologicalClosure_iSup_topologicalClosure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {J : Type*} (U : J → Submodule ℂ E) :
    (⨆ j, (U j).topologicalClosure).topologicalClosure = (⨆ j, U j).topologicalClosure := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun j => ?_)
      (Submodule.isClosed_topologicalClosure _)
    exact Submodule.topologicalClosure_mono (le_iSup U j)
  · exact Submodule.topologicalClosure_mono
      (iSup_mono fun j => Submodule.le_topologicalClosure (U j))

theorem tendsto_vnDim_iSup [Fintype ι] {J : Type*} [Preorder J]
    (U : J → Submodule ℂ (L2 (ι × G))) (hU : Monotone U) :
    Tendsto (fun j => vnDim (U j)) atTop (𝓝 (vnDim (⨆ j, U j))) := by
  have hW : Monotone fun j => (U j).topologicalClosure := fun a b hab =>
    Submodule.topologicalClosure_mono (hU hab)
  simp only [vnDim]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h := Submodule.starProjection_tendsto_closure_iSup (fun j => (U j).topologicalClosure) hW
    (lp.single 2 (i, (1 : G)) (1 : ℂ))
  rw [starProjection_eq_of_eq (topologicalClosure_iSup_topologicalClosure U)] at h
  exact (h.norm).pow 2

end B0194
