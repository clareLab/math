module

public import B0193.Algebra.CompactNakayama
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

open Submodule

theorem radical_divisibility : Statements.RadicalDivisibility := by
  intro R M _ _ _ _ _ _ _ _ _ _ _ Z hz S hs x hx
  let H : ClosedAddSubgroup M := ⟨Z.toAddSubgroup, hz⟩
  change x ∈ H.toAddSubgroup
  rw [ProfiniteGrp.closedAddSubgroup_eq_sInf_open H]
  apply AddSubgroup.mem_sInf.mpr
  intro U hU
  obtain ⟨W, hw, hu⟩ := open_submodule (R := R) U hU.1
  let V := Z ⊔ W
  have ho : IsOpen (V : Set M) :=
    AddSubgroup.isOpen_mono (H₁ := W.toAddSubgroup) (H₂ := V.toAddSubgroup)
      (show W ≤ V from le_sup_right) hw
  have : Finite (M ⧸ V) := AddSubgroup.quotient_finite_of_isOpen V.toAddSubgroup ho
  let N := span R (V.mkQ '' S)
  have : Module.Finite R N := Module.Finite.of_finite
  have hn : N ≤ Ring.jacobson R • N := by
    apply span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, r, hr, hab⟩ := hs a ha
    have he : V.mkQ a = V.mkQ (r • b) :=
      (Submodule.Quotient.eq V).mpr ((show Z ≤ V from le_sup_left) hab)
    rw [he, map_smul]
    exact smul_mem_smul hr (subset_span ⟨_, hb, rfl⟩)
  have he := eq_bot_of_le_smul_of_le_jacobson _ N FG.of_finite hn le_rfl
  have hx' : V.mkQ x ∈ N := subset_span ⟨_, hx, rfl⟩
  rw [he] at hx'
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ((Quotient.mk_eq_zero V).mp hx')
  exact U.add_mem (hU.2 ha) (hu hb)

end B0193
