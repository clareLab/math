module

public import B0193.Statements.Main
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

theorem group_separation {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (N : Subgroup G)
    (hn : IsClosed (N : Set G)) : TotallySeparatedSpace (G ⧸ N) := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro a b hab
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  let L : ClosedSubgroup G := ⟨N, hn⟩
  have h : x⁻¹ * y ∉ L.toSubgroup := fun h => hab (QuotientGroup.eq.mpr h)
  rw [ProfiniteGrp.closedSubgroup_eq_sInf_open L, Subgroup.mem_sInf] at h
  obtain ⟨V, hv⟩ := not_forall.mp h
  obtain ⟨⟨ho, hl⟩, hxy⟩ := not_imp.mp hv
  let : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology ho
  let f : G ⧸ N → G ⧸ V := Quotient.lift QuotientGroup.mk
    (fun _ _ h => QuotientGroup.eq.mpr (hl (QuotientGroup.eq.mp (Quotient.sound h))))
  have hf : Continuous f := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    QuotientGroup.continuous_mk
  refine ⟨_, (isClopen_discrete {(x : G ⧸ V)}).preimage hf, rfl, ?_⟩
  exact fun hy => hxy (QuotientGroup.eq.mp (show (y : G ⧸ V) = x from hy).symm)

end B0193
