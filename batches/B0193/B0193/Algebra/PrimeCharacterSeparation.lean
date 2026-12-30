module

public import B0193.Statements.Main
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

private theorem linear_form {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] (v : V) (hv : v ≠ 0) : ∃ f : V →+ ZMod p, f v = 1 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod p) hv
  exact ⟨f.toAddMonoidHom, hf⟩

theorem prime_character_separation : Statements.PrimeCharacterSeparation := by
  intro p hp M _ _ _ _ _ _ H hc hm x hx
  let L : ClosedAddSubgroup M := ⟨H, hc⟩
  change x ∉ L.toAddSubgroup at hx
  rw [ProfiniteGrp.closedAddSubgroup_eq_sInf_open L, AddSubgroup.mem_sInf] at hx
  obtain ⟨U, hu⟩ := not_forall.mp hx
  obtain ⟨⟨ho, hl⟩, h⟩ := not_imp.mp hu
  let : Module (ZMod p) (M ⧸ U) :=
    QuotientAddGroup.zmodModule (H := U) (n := p) (fun y => hl (hm y))
  let q := QuotientAddGroup.mk' U
  have hn : q x ≠ 0 := fun he => h ((QuotientAddGroup.eq_zero_iff _).mp he)
  obtain ⟨a, ha⟩ := linear_form (p := p) (q x) hn
  let f := a.comp q
  have hk : U ≤ f.ker := by
    intro y hy
    change a (q y) = 0
    rw [show q y = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hy, map_zero]
  exact ⟨f, AddSubgroup.isOpen_mono hk ho, le_trans hl hk, ha⟩

end B0193
