module

public import B0198.Moment.Means.Residues

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

theorem column_one (d : LowDatum D)
    (hv : ∀ g h, d.column (g * h) = d.column g + residueAction D d.lattice 1 g (d.column h)) :
    d.column 1 = 0 := by
  have h := hv 1 1
  rw [one_mul, residueAction_one (lowLattice_stable d)] at h
  exact left_eq_add.mp h

theorem extendedAction_add (d : LowDatum D) (g : Gal(D.L/D.F))
    (m m' : Residue D d.lattice 1 × ZMod 2) :
    extendedAction d g (m + m') = extendedAction d g m + extendedAction d g m' := by
  refine Prod.ext ?_ rfl
  change residueAction D d.lattice 1 g (m.1 + m'.1) + (m.2 + m'.2) • d.column g =
    residueAction D d.lattice 1 g m.1 + m.2 • d.column g +
      (residueAction D d.lattice 1 g m'.1 + m'.2 • d.column g)
  rw [residueAction_add (lowLattice_stable d), add_smul]
  abel

theorem extendedAction_zero (d : LowDatum D) (g : Gal(D.L/D.F)) :
    extendedAction d g 0 = 0 := by
  refine Prod.ext ?_ rfl
  change residueAction D d.lattice 1 g 0 + (0 : ZMod 2) • d.column g = 0
  have h0 : (0 : ZMod 2) • d.column g = 0 := by
    have h := congrArg (fun t : ZMod 2 => t • d.column g) (add_zero (0 : ZMod 2))
    rw [add_smul] at h
    exact add_eq_left.mp h
  rw [residueAction_zero (lowLattice_stable d), h0, add_zero]

theorem extendedAction_one (d : LowDatum D)
    (hv : ∀ g h, d.column (g * h) = d.column g + residueAction D d.lattice 1 g (d.column h))
    (m : Residue D d.lattice 1 × ZMod 2) : extendedAction d 1 m = m := by
  refine Prod.ext ?_ rfl
  change residueAction D d.lattice 1 1 m.1 + m.2 • d.column 1 = m.1
  rw [residueAction_one (lowLattice_stable d), column_one d hv, smul_zero, add_zero]

theorem extendedAction_mul (d : LowDatum D)
    (hv : ∀ g h, d.column (g * h) = d.column g + residueAction D d.lattice 1 g (d.column h))
    (g h : Gal(D.L/D.F)) (m : Residue D d.lattice 1 × ZMod 2) :
    extendedAction d (g * h) m = extendedAction d g (extendedAction d h m) := by
  refine Prod.ext ?_ rfl
  change residueAction D d.lattice 1 (g * h) m.1 + m.2 • d.column (g * h) =
    residueAction D d.lattice 1 g (residueAction D d.lattice 1 h m.1 + m.2 • d.column h) +
      m.2 • d.column g
  rw [residueAction_mul (lowLattice_stable d), hv, residueAction_add (lowLattice_stable d),
    residueAction_smul_two (lowLattice_stable d), smul_add]
  abel

def extendedHom (d : LowDatum D) (g : Gal(D.L/D.F)) :
    Residue D d.lattice 1 × ZMod 2 →+ Residue D d.lattice 1 × ZMod 2 :=
  AddMonoidHom.mk' (extendedAction d g) (extendedAction_add d g)

abbrev extendedDistribMulAction (d : LowDatum D)
    (hv : ∀ g h, d.column (g * h) = d.column g + residueAction D d.lattice 1 g (d.column h)) :
    DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod 2) where
  smul g m := extendedAction d g m
  one_smul := extendedAction_one d hv
  mul_smul g h m := extendedAction_mul d hv g h m
  smul_zero := extendedAction_zero d
  smul_add := extendedAction_add d

theorem extendedDualAction_apply (d : LowDatum D) (g : Gal(D.L/D.F))
    (l : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) (m : Residue D d.lattice 1 × ZMod 2) :
    extendedDualAction d g l m = l (extendedAction d g⁻¹ m) := by
  have ex : ∃ l' : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2,
      ∀ m, l' m = l (extendedAction d g⁻¹ m) := ⟨l.comp (extendedHom d g⁻¹), fun _ => rfl⟩
  exact Classical.epsilon_spec ex m

theorem dualAction_apply (T : Set (Space D.n)) (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T)
    (g : Gal(D.L/D.F)) (l : Residue D T 1 →+ ZMod 2) (x : Residue D T 1) :
    dualAction D T g l x = l (residueAction D T 1 g⁻¹ x) := by
  have ex : ∃ l' : Residue D T 1 →+ ZMod 2, ∀ x, l' x = l (residueAction D T 1 g⁻¹ x) :=
    ⟨l.comp (AddMonoidHom.mk' (residueAction D T 1 g⁻¹) (residueAction_add hT 1 g⁻¹)),
      fun _ => rfl⟩
  exact Classical.epsilon_spec ex x

end B0198.Moment.Means
