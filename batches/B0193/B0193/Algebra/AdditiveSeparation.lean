module

public import B0193.Statements.Main
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

theorem additive_separation : Statements.AdditiveSeparation := by
  intro M _ _ _ _ _ _ V hv
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro a b hab
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  let L : ClosedAddSubgroup M := ⟨V, hv⟩
  have hn : -x + y ∉ L.toAddSubgroup := fun h => hab (QuotientAddGroup.eq.mpr h)
  rw [ProfiniteGrp.closedAddSubgroup_eq_sInf_open L, AddSubgroup.mem_sInf] at hn
  obtain ⟨U, hu⟩ := not_forall.mp hn
  obtain ⟨⟨ho, hl⟩, h⟩ := not_imp.mp hu
  let : DiscreteTopology (M ⧸ U) := QuotientAddGroup.discreteTopology ho
  have hm : V ≤ (QuotientAddGroup.mk' U).ker := by
    rw [QuotientAddGroup.ker_mk']
    exact hl
  let f := QuotientAddGroup.lift V (QuotientAddGroup.mk' U) hm
  have hf : Continuous f := (QuotientAddGroup.isQuotientMap_mk V).continuous_iff.mpr
    QuotientAddGroup.continuous_mk
  refine ⟨_, (isClopen_discrete {(x : M ⧸ U)}).preimage hf, rfl, ?_⟩
  exact fun hy => h (QuotientAddGroup.eq.mp (show (y : M ⧸ U) = x from hy).symm)

end B0193
