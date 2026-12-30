module

public import B0193.Arithmetic.OrdinaryClassGroup
public import B0193.Arithmetic.PrimaryClassOrder
import all B0193.Arithmetic.OrdinaryBaseChange

public section

namespace B0193

theorem finite_layer_classes : Statements.FiniteLayerClasses := by
  intro p hp K Ω _ _ _ _ _ E _ H M
  let : NumberField E := NumberField.of_module_finite K E
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  let a := E.fixingSubgroupEquiv.symm
  let f := E.fixingSubgroup.subtype.comp a.toMonoidHom
  obtain ⟨cf, hi, hr⟩ := absolute_transport E K Ω (RingEquiv.refl Ω) f (fun _ _ => rfl)
  have ca : Continuous a := cf.subtype_mk _
  have ci : Continuous a.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := a.toEquiv) ca
  obtain ⟨b, _⟩ := abelian_pro_p_equiv p (ordinaryRelations E Ω)
    (H.subtype ⁻¹' ordinaryRelations K Ω) a ca ci (fun g => or_congr (hi g) (hr g))
  obtain ⟨e⟩ := ordinary_class_group p E Ω
  let w : M ≃+ Additive (PrimaryClasses p E) := b.symm.trans e.toAdditive
  let : Finite M := Finite.of_injective w w.injective
  refine ⟨⟨w⟩, (Nat.card_congr w.toEquiv).trans ?_, ?_⟩
  · exact primary_class_order p E
  · intro r α
    exact Finite.of_surjective _ (QuotientAddGroup.mk'_surjective (traceImage p r H α))

end B0193
