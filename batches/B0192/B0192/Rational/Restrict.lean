module

public import B0192.Rational.ExpansionValue
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace B0192

noncomputable section

variable {U : Type*} [Group U] (H : Subgroup U)

mutual

def RationalTerm.restrict : (t : RationalTerm U) → t.unitSet ⊆ H → RationalTerm H
  | .mono m, h => .mono (RationalMonomial.restrict m h)
  | .add m t, h => .add (RationalMonomial.restrict m fun _ hx => h (Or.inl hx))
      (RationalTerm.restrict t fun _ hx => h (Or.inr hx))

def RationalMonomial.restrict : (m : RationalMonomial U) → m.unitSet ⊆ H → RationalMonomial H
  | .unit u, h => .unit ⟨u, h rfl⟩
  | .atom f m, h => .atom (RationalTerm.restrict f fun _ hx => h (Or.inl hx))
      (RationalMonomial.restrict m fun _ hx => h (Or.inr hx))

end

mutual

theorem RationalTerm.mapUnits_restrict :
    ∀ (t : RationalTerm U) (h : t.unitSet ⊆ H), (t.restrict H h).mapUnits H.subtype = t
  | .mono m, h => congrArg RationalTerm.mono (RationalMonomial.mapUnits_restrict m h)
  | .add m t, _ => congrArg₂ RationalTerm.add (RationalMonomial.mapUnits_restrict m _)
      (RationalTerm.mapUnits_restrict t _)

theorem RationalMonomial.mapUnits_restrict :
    ∀ (m : RationalMonomial U) (h : m.unitSet ⊆ H), (m.restrict H h).mapUnits H.subtype = m
  | .unit _, _ => rfl
  | .atom f m, _ => congrArg₂ RationalMonomial.atom (RationalTerm.mapUnits_restrict f _)
      (RationalMonomial.mapUnits_restrict m _)

end

theorem RationalTerm.tree_restrict (t : RationalTerm U) (h : t.unitSet ⊆ H) :
    (t.restrict H h).tree = t.tree := by
  conv_rhs => rw [← t.mapUnits_restrict H h]
  exact (tree_mapUnits _ _).symm

theorem RationalTerm.value_restrict {D : Type*} [DivisionRing D] (φ : U →* Dˣ) (K : Subfield D)
    (φH : H →* Kˣ) (hφH : ∀ u : H, ((φH u : K) : D) = φ u) (t : RationalTerm U)
    (h : t.unitSet ⊆ H) : t.value φ = ((t.restrict H h).value φH).map K.subtype := by
  conv_lhs => rw [← t.mapUnits_restrict H h]
  rw [value_mapUnits]
  have he : φ.comp H.subtype = (Units.map K.subtype.toMonoidHom).comp φH :=
    MonoidHom.ext fun u => Units.ext (hφH u).symm
  rw [he]
  exact value_map_ringHom _ φH Subtype.val_injective _

omit [Group U] in
mutual

theorem RationalTerm.unitSet_finite : ∀ t : RationalTerm U, t.unitSet.Finite
  | .mono m => RationalMonomial.unitSet_finite m
  | .add m t => (RationalMonomial.unitSet_finite m).union (RationalTerm.unitSet_finite t)

theorem RationalMonomial.unitSet_finite : ∀ m : RationalMonomial U, m.unitSet.Finite
  | .unit _ => Set.finite_singleton _
  | .atom f m => (RationalTerm.unitSet_finite f).union (RationalMonomial.unitSet_finite m)

end

end

end B0192
