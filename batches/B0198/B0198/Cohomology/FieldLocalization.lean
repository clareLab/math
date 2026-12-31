module

public import B0198.Cohomology.Defs

public section

namespace B0198.Cohomology

variable {K k : Type} [Field K] [Field k]

theorem unitValue_injective :
    Function.Injective (unitValue (K := K) (L := AlgebraicClosure K)) :=
  fun _ _ h => congrArg Additive.ofMul (Units.ext h)

theorem InducedBy.unique {f : AlgebraicClosure K →+* AlgebraicClosure k}
    {r s : Localization (absoluteUnits K) (absoluteUnits k)}
    (hr : InducedBy r f) (hs : InducedBy s f) : r = s := by
  have he : r.res = s.res := by
    apply MonoidHom.ext
    intro g
    apply AlgEquiv.ext
    intro x
    exact f.injective ((hr.1 g x).trans (hs.1 g x).symm)
  have hi : r.incl = s.incl := by
    apply AddMonoidHom.ext
    intro x
    exact unitValue_injective ((hr.2 x).trans (hs.2 x).symm)
  cases r
  cases s
  congr

theorem fieldLocalization : Statements.FieldLocalization := by
  intro K k _ _ i f hf
  let : Algebra K k := i.toAlgebra
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure k) := f.toAlgebra
  let : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq fun x => (hf x).symm
  let ρ := Field.absoluteGaloisGroup.mapOfAlgebra K k
  have comm (g : Gal(AlgebraicClosure k/k)) (x : AlgebraicClosure K) :
      f ((g.restrictScalars K).restrictNormal (AlgebraicClosure K) x) = g (f x) :=
    (g.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x
  let r : Localization (absoluteUnits K) (absoluteUnits k) := {
    res := ρ.toMonoidHom
    continuous := ρ.continuous
    incl := (Units.map f.toMonoidHom).toAdditive
    equivariant := fun g x => congrArg Additive.ofMul (Units.ext (comm g x.toMul.val)) }
  have h : InducedBy r f := ⟨comm, fun _ => rfl⟩
  exact ⟨r, h, fun _ hs => hs.unique h⟩

end B0198.Cohomology
