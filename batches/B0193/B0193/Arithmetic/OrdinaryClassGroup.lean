module

public import B0193.Arithmetic.OrdinaryEmbeddings
public import B0193.Arithmetic.ClassNormTower
import
  Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldMathlibArtin

public section

open ClassFieldTheory NumberField
open ClassFieldTheory.SmallHilbertClassFieldComparison

namespace B0193

private theorem hilbert_field (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (F : Type) [Field F] [NumberField F]
    [Algebra K F] [IsAbelianGalois K F] :
    ∃ (E : IntermediateField K Ω) (_ : FiniteDimensional K E) (_ : IsAbelianGalois K E),
      Nonempty (F ≃ₐ[K] E) := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let f : F →ₐ[K] Ω := IsAlgClosed.lift
  let E := f.fieldRange
  let e : F ≃ₐ[K] E := f.equivFieldRange
  exact ⟨E, e.toLinearEquiv.finiteDimensional, .of_algHom e.symm.toAlgHom, ⟨e⟩⟩

private noncomputable def primary_equiv (p : ℕ) {G H : Type} [CommGroup G]
    [CommGroup H] (w : G ≃* H) :
    CommGroup.primaryComponent G p ≃* CommGroup.primaryComponent H p :=
  { primaryMap p w.toMonoidHom with
    invFun := primaryMap p w.symm.toMonoidHom
    left_inv := fun x => Subtype.ext (w.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (w.apply_symm_apply x.val) }

theorem ordinary_class_group : Statements.OrdinaryClassGroup := by
  intro p hp K Ω _ _ _ _ _
  obtain ⟨F, hF⟩ := GlobalClassFieldComparison.exists_smallHilbertClassField K
  obtain ⟨E, hE, hG, ⟨a⟩⟩ := hilbert_field K Ω F
  let : NumberField E := NumberField.of_module_finite K E
  have hu := (isEverywhereUnramified_iff_of_algEquiv K F E a).mp hF.1
  let D := E ≃ₐ[K] E
  let : CommGroup D :=
    { (inferInstance : Group D) with mul_comm := isMulCommutative_iff.mp inferInstance }
  have hm := (ordinary_embeddings p K Ω E hu.1 hu.2).mp
  have he : ∃ _e : ((Ω ≃ₐ[K] Ω) ⧸ abelianProPKernel p (ordinaryRelations K Ω)) ≃*
      CommGroup.primaryComponent D p, True := by
    refine Exists.imp (fun _ _ => trivial) (hm ?_).exists
    intro L _ _ hL _ hf hi
    let : NumberField L := NumberField.of_module_finite K L
    let : IsAbelianGalois K L := { }
    obtain ⟨M, hM, hA, ⟨b⟩⟩ := hilbert_field K (SeparableClosure K) L
    let F' : FiniteAbelianExtension K := ⟨M, hM, hA⟩
    have hu' := (isEverywhereUnramified_iff_of_algEquiv K L F' b).mp ⟨hf, hi⟩
    obtain ⟨g⟩ := hF.2 F' hu'
    exact ⟨a.toAlgHom.comp (g.comp b.toAlgHom)⟩
  obtain ⟨e, _⟩ := he
  let u := arithmeticSmallHilbertClassFieldGaloisEquivClassGroup_of_isSmall F hF
  let w := a.symm.autCongr.trans u
  exact ⟨e.trans (primary_equiv p (G := D) w)⟩

end B0193
