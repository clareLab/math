module

public import B0193.Statements.Main
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.GroupAction.ConjAct

public section

namespace B0193

theorem abelian_conjugation : Statements.AbelianConjugation := by
  intro K Ω _ _ _ E D C _ _ q hq f π hπ τ
  let : E.fixingSubgroup.Normal := Subgroup.Normal.of_commutator_le _
    ((Group.Abelianization.commutator_le_ker q).trans hq)
  let a := E.fixingSubgroupEquiv
  let α : MulAut (Ω ≃ₐ[E] Ω) := (a.symm.trans (MulAut.conjNormal τ)).trans a
  have ha (g : Ω ≃ₐ[E] Ω) (x : Ω) : α g (τ x) = τ (g x) := by
    change τ (g (τ.symm (τ x))) = τ (g x)
    rw [τ.symm_apply_apply]
  refine ⟨α, ⟨ha, fun g => hπ _ _ ?_⟩, ?_⟩
  · change q (τ * f g * τ⁻¹) = q (f g)
    rw [map_mul, map_mul, map_inv, mul_comm (q τ), mul_inv_cancel_right]
  · rintro β ⟨hb, _⟩
    ext g y
    obtain ⟨x, rfl⟩ := τ.surjective y
    exact (hb g x).trans (ha g x).symm

end B0193
