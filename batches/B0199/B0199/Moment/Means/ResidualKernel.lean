module

public import B0199.Moment.Means.ExtendedModule
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology

variable {D : Datum}

def residualKernel (T : Set (SpaceP D.p D.n)) : Subgroup Gal(D.L/D.F) where
  carrier := {g | (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧
    g (zetaL D : D.L) = zetaL D}
  one_mem' := ⟨fun x => residueAct_one D T 1 x, rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨fun x => by rw [residueAct_mul, hb.1, ha.1],
    by rw [AlgEquiv.mul_apply, hb.2, ha.2]⟩
  inv_mem' := fun {a} ha => ⟨fun x => by
      conv_lhs => rw [← ha.1 x]
      rw [← residueAct_mul, inv_mul_cancel, residueAct_one],
    by
      calc a⁻¹ (zetaL D : D.L) = a⁻¹ (a (zetaL D : D.L)) := by rw [ha.2]
        _ = (zetaL D : D.L) := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]⟩

theorem residualKernel_isOpen (hlat : Main.LowLatticesSpec) (T : Set (SpaceP D.p D.n))
    (hT : T ∈ lowLattices D) : IsOpen (residualKernel T : Set Gal(D.L/D.F)) := by
  have hTs := (hlat D).1 T hT
  have : Finite (Residue D T 1) := residue_finite D T hTs
  have hint : IsIntegral D.F (zetaL D : D.L) := Algebra.IsIntegral.isIntegral _
  have : FiniteDimensional D.F (IntermediateField.adjoin D.F {(zetaL D : D.L)}) :=
    IntermediateField.adjoin.finiteDimensional hint
  let S₁ : Set Gal(D.L/D.F) := ⋂ x : Residue D T 1, {g | residueAct D T 1 g x = x}
  have h₁ : IsOpen S₁ := isOpen_iInter_of_finite fun x =>
    (residueAct_locallyConstant D T hTs x).isOpen_fiber x
  have h₂ := (IntermediateField.adjoin D.F {(zetaL D : D.L)}).fixingSubgroup_isOpen
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  refine Filter.mem_of_superset ((h₁.inter h₂).mem_nhds ⟨?_, ?_⟩) ?_
  · simp only [S₁, Set.mem_iInter, Set.mem_ofPred_eq]
    exact fun x => residueAct_one D T 1 x
  · exact Subgroup.one_mem _
  · rintro g ⟨hg₁, hg₂⟩
    simp only [S₁, Set.mem_iInter, Set.mem_ofPred_eq] at hg₁
    refine ⟨hg₁, ?_⟩
    have hg₂' : g ∈ (IntermediateField.adjoin D.F {(zetaL D : D.L)}).fixingSubgroup := hg₂
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg₂'
    exact hg₂' _ (IntermediateField.mem_adjoin_simple_self D.F _)

theorem residueAct_of_mem_fixing (hlat : Main.LowLatticesSpec) (T : Set (SpaceP D.p D.n))
    (hT : T ∈ lowLattices D) (g : Gal(D.L/D.F))
    (hg : g ∈ (residualField D T).fixingSubgroup) (x : Residue D T 1) :
    residueAct D T 1 g x = x := by
  have hc : Subgroup.closure {g : Gal(D.L/D.F) |
      (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧ g (zetaL D : D.L) = zetaL D} =
      residualKernel T :=
    Subgroup.closure_eq (residualKernel T)
  have hcl : IsClosed (residualKernel T : Set Gal(D.L/D.F)) :=
    Subgroup.isClosed_of_isOpen _ (residualKernel_isOpen hlat T hT)
  have e := InfiniteGalois.fixingSubgroup_fixedField
    (⟨residualKernel T, hcl⟩ : ClosedSubgroup Gal(D.L/D.F))
  rw [residualField, hc] at hg
  have hmem : g ∈ (⟨residualKernel T, hcl⟩ : ClosedSubgroup Gal(D.L/D.F)).1 := by
    rw [← e]
    exact hg
  exact hmem.1 x

theorem extendedAction_of_mem_fixing (hlat : Main.LowLatticesSpec) (hcol : Main.LowColumnsSpec)
    (d : LowDatum D) (g : Gal(D.L/D.F)) (hg : g ∈ (residualField D d.lattice).fixingSubgroup)
    (m : Residue D d.lattice 1 × ZMod D.p) : extendedAction d g m = m :=
  extendedAction_eq_self d g (residueAct_of_mem_fixing hlat d.lattice d.1.1.2 g hg)
    (column_fixing hcol d g hg) m

end B0199.Moment.Means
