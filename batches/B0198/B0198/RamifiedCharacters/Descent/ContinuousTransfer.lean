module

public import B0198.RamifiedCharacters.Descent.TransferRestriction
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

theorem continuous_transfer : Statements.ContinuousTransfer := by
  classical
  intro G I M _ _ _ _ _ _ _ _ _ π H z sur ker op cont cross
  let : Fintype I := Fintype.ofFinite I
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let : MulAction G I := MulAction.compHom I π
  have loc : IsLocallyConstant π := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hc : Continuous (fun x : G => g⁻¹ * x) := continuous_const.mul continuous_id
    have mem : g⁻¹ * g ∈ H := by simp
    filter_upwards [hc.continuousAt.preimage_mem_nhds (op.mem_nhds mem)] with x hx
    change g⁻¹ * x ∈ H at hx
    rw [← ker, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hx
    exact hx.symm
  choose s hs using sur
  let r (i : I) := if i = 1 then (1 : G) else s i
  have hr (i : I) : π (r i) = i := by
    by_cases h : i = 1 <;> simp [r, h, hs]
  have tr (g : G) (i : I) : transition r g i ∈ H := by
    rw [← ker, MonoidHom.mem_ker, transition, map_mul, map_mul, map_inv, hr, hr]
    change (π g * i)⁻¹ * π g * i = 1
    rw [mul_assoc, inv_mul_cancel]
  have hc (i : I) : Continuous (fun g => inducedCochain r z g i) := by
    have hi : Continuous (fun g : G => g • i) :=
      (continuous_of_discreteTopology (f := fun j : I => j * i)).comp loc.continuous
    have ht : Continuous (fun g : G => transition r g i) :=
      (((continuous_of_discreteTopology (f := r)).comp hi).inv.mul continuous_id).mul
        continuous_const
    have hz := cont.comp (ht.subtype_mk fun g => tr g i)
    exact (continuous_of_discreteTopology (f := fun p : I × M => r p.1 • p.2)).comp
      (hi.prodMk hz)
  obtain ⟨mul, ev⟩ := transfer_crossed H r z tr cross
  refine ⟨transfer r z, continuous_finsetSum _ (fun i _ => hc i), mul, ?_, ?_⟩
  · intro u hu vanish
    have hu' := MonoidHom.mem_ker.mp (ker.symm ▸ hu : u ∈ π.ker)
    have fix (i : I) : u • i = i := by
      change π u * i = i
      rw [hu', one_mul]
    rw [ev u 1 fix (fun j hj => vanish _ (by rwa [hr]))]
    simp [r]
  intro K vanish
  apply transfer_restriction H K r z tr cross
  intro u hu i fix
  change π u * i = i at fix
  apply vanish u hu _ (r i)
  rw [← ker, MonoidHom.mem_ker]
  exact mul_right_cancel (fix.trans (one_mul i).symm)

end B0198.RamifiedCharacters
