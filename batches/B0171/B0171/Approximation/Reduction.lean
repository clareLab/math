module

public import B0171.Statements.Main
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

namespace B0171

open B0096

open Filter Topology

theorem residuallyFinite_of_isResidualChain {G : Type} [Group G] {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) : Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  by_contra h
  push Not at h
  apply hg
  have hmem : g ∈ ⨅ j, c j := Subgroup.mem_iInf.mpr fun j => h (c j) (hc.2.1 j)
  rw [hc.2.2.2] at hmem
  exact Subgroup.mem_bot.mp hmem

theorem not_hughesFreeApproximation_of_tendsto {F G : Type} [DivisionRing F] [Group G] (n : ℕ)
    (hT : IsTorsionFree G) (hL : LocallyIndicable G) {D : Type} [DivisionRing D]
    (ι : MonoidAlgebra F G →+* D) (hι : IsHughesFree ι) (R : TrivialModuleResolution F G)
    (hR : ∀ i ≤ n + 1, Module.Finite (MonoidAlgebra F G) (R.P i)) {m : ℕ} (hm : m ≤ n)
    {c c' : ℕ → Subgroup G} (hc : IsResidualChain c) (hc' : IsResidualChain c') {x x' : ℝ}
    (hx : Tendsto (fun j => (R.betti (subgroupInclusion F (c j))
      (groupAugmentation F (c j)) m : ℝ) / (c j).index) atTop (𝓝 x))
    (hx' : Tendsto (fun j => (R.betti (subgroupInclusion F (c' j))
      (groupAugmentation F (c' j)) m : ℝ) / (c' j).index) atTop (𝓝 x'))
    (hne : x ≠ x') : ¬ HughesFreeApproximation F G n := by
  intro h
  have h1 := h hT hL (residuallyFinite_of_isResidualChain hc) D ι hι R hR c hc m hm
  have h2 := h hT hL (residuallyFinite_of_isResidualChain hc) D ι hι R hR c' hc' m hm
  rw [hx.limsup_eq] at h1
  rw [hx'.limsup_eq] at h2
  exact hne (h1.trans h2.symm)

end B0171
