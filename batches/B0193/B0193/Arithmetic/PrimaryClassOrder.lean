module

public import B0193.Statements.Main

public section

namespace B0193

open NumberField

theorem primary_order (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Finite G] :
    Nat.card (CommGroup.primaryComponent G p) = p ^ (Nat.card G).factorization p := by
  have hp : IsPGroup p (CommGroup.primaryComponent G p) :=
    CommGroup.primaryComponent.isPGroup
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  have he : CommGroup.primaryComponent G p = P.toSubgroup := by
    refine le_antisymm hP ?_
    intro x hx
    obtain ⟨n, hn⟩ := P.isPGroup ⟨x, hx⟩
    exact CommGroup.mem_primaryComponent.mpr ⟨n, congrArg Subtype.val hn⟩
  rw [he]
  exact P.card_eq_multiplicity

theorem primary_class_order : Statements.PrimaryClassOrder := by
  intro p _ K _ _
  unfold PrimaryClasses
  rw [primary_order, Nat.card_eq_fintype_card]
  rfl

end B0193
