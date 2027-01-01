module

public import B0198.Moment.Means.ColumnSpec
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

theorem extendedAction_of_mem (d : LowDatum D) (g : Gal(D.L/D.F))
    (hg : g ∈ residueKernel (lowLattice_stable d)) (m : Residue D d.lattice 1 × ZMod 2) :
    extendedAction d g m = m := by
  refine Prod.ext ?_ rfl
  change residueAction D d.lattice 1 g m.1 + m.2 • d.column g = m.1
  rw [(mem_residueKernel_iff (lowLattice_stable d) g).mp hg, column_zero_of_mem d g hg,
    smul_zero, add_zero]

theorem isOpen_stabilizer_extended (d : LowDatum D) (m : Residue D d.lattice 1 × ZMod 2) :
    IsOpen (@MulAction.stabilizer Gal(D.L/D.F) _ _
      (extendedDistribMulAction d (column_crossed d)).toMulAction m : Set Gal(D.L/D.F)) := by
  let _ := extendedDistribMulAction d (column_crossed d)
  refine Subgroup.isOpen_mono (H₁ := residueKernel (lowLattice_stable d)) ?_
    (isOpen_residueKernel (lowLattice_isStable d))
  intro g hg
  rw [MulAction.mem_stabilizer_iff]
  exact extendedAction_of_mem d g hg m

theorem inertia_le_residueKernel (d : LowDatum D) (p : PrimeIdeal D.F) (hp : p ∉ D.S) :
    ∀ g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F), g ∈ residueKernel (lowLattice_stable d) := by
  intro g hg y _
  obtain ⟨h1, h2⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  rw [D.unram p hp _ h1 h2 g hg, one_apply_eq_self, sub_self]
  exact zero_mem _

theorem extendedAction_inertia (d : LowDatum D) (p : PrimeIdeal D.F) (hp : p ∉ D.S)
    (g : Gal(D.L/D.F)) (hg : g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F))
    (m : Residue D d.lattice 1 × ZMod 2) : extendedAction d g m = m :=
  extendedAction_of_mem d g (inertia_le_residueKernel d p hp g hg) m

end B0198.Moment.Means
