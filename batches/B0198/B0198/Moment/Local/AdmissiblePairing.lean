module

public import B0198.Moment.Local.PairingLaws

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment Topology Filter
open B0198.RamifiedCharacters (pow_val_add pow_val_mul)

variable {D : Datum} {T : Set (Space D.n)}

theorem lowDatum_stable (d : LowDatum D) : IsStableLattice D.ρ d.lattice :=
  (lowLattices_spec D).1 _ d.1.2

theorem levelBeta_add_right (hT : IsStableLattice D.ρ T) (k : ℕ) (x y z : Residue D T k) :
    levelBeta T k x (y + z) = levelBeta T k x y + levelBeta T k x z := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨z₁, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_add]
  change levelBeta T k (toResidue D T k x₁) (toResidue D T k (y₁ + z₁)) =
    levelBeta T k (toResidue D T k x₁) (toResidue D T k y₁) +
      levelBeta T k (toResidue D T k x₁) (toResidue D T k z₁)
  rw [levelBeta_mk hT, levelBeta_mk hT, levelBeta_mk hT, latticeValue_add_right, map_add]

theorem levelBeta_add_left (hT : IsStableLattice D.ρ T) (k : ℕ) (x y z : Residue D T k) :
    levelBeta T k (x + y) z = levelBeta T k x z + levelBeta T k y z := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨z₁, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [← QuotientAddGroup.mk_add]
  change levelBeta T k (toResidue D T k (x₁ + y₁)) (toResidue D T k z₁) =
    levelBeta T k (toResidue D T k x₁) (toResidue D T k z₁) +
      levelBeta T k (toResidue D T k y₁) (toResidue D T k z₁)
  rw [levelBeta_mk hT, levelBeta_mk hT, levelBeta_mk hT, latticeValue_add_left, map_add]

theorem rootSystem_pow (j : ℕ) : rootSystem D.L (j + 3) ^ (2 ^ (j + 3)) = 1 := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed (R := D.F)
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  exact (rootSystem_spec D.L (j + 3)).1.pow_eq_one

theorem levelForm_add_right (d : LowDatum D) (j : ℕ) (x y z : Residue D d.lattice (j + 3)) :
    levelForm d j x (y + z) = levelForm d j x y + levelForm d j x z := by
  have : NeZero (2 ^ (j + 3) : ℕ) := ⟨by positivity⟩
  unfold levelForm
  rw [levelBeta_add_right (lowDatum_stable d), pow_val_add (rootSystem_pow j), ofMul_mul]

theorem levelForm_add_left (d : LowDatum D) (j : ℕ) (x y z : Residue D d.lattice (j + 3)) :
    levelForm d j (x + y) z = levelForm d j x z + levelForm d j y z := by
  have : NeZero (2 ^ (j + 3) : ℕ) := ⟨by positivity⟩
  unfold levelForm
  rw [levelBeta_add_left (lowDatum_stable d), pow_val_add (rootSystem_pow j), ofMul_mul]

theorem twistedAction_mk (hT : IsStableLattice D.ρ T) (k : ℕ) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (y : Lat D T) :
    twistedAction D T k a g (toResidue D T k y) = toResidue D T k
      (((quadraticCharacter D.L a g : ℤˣ) : ℤ) • ⟨D.ρ g y, lat_stable hT.2 g y.2⟩) := by
  unfold twistedAction
  rw [residueAction_mk hT.2]
  rfl

theorem beta_twist (a : SquareClass D.F) (g : Gal(D.L/D.F)) (A B : Space D.n) :
    D.β (((quadraticCharacter D.L a g : ℤˣ) : ℤ) • D.ρ g A)
      (((quadraticCharacter D.L a g : ℤˣ) : ℤ) • D.ρ g B) =
      (B0198.Twists.cyclotomic D.L g : ℚ_[2]) * D.β A B := by
  have sq : ((quadraticCharacter D.L a g : ℤˣ) : ℤ) * ((quadraticCharacter D.L a g : ℤˣ) : ℤ)
      = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, sq, one_smul, D.cyc]

theorem latticeValue_twist (hT : IsStableLattice D.ρ T) (a : SquareClass D.F)
    (g : Gal(D.L/D.F)) (x y : Lat D T) :
    latticeValue hT (((quadraticCharacter D.L a g : ℤˣ) : ℤ) • ⟨D.ρ g x, lat_stable hT.2 g x.2⟩)
      (((quadraticCharacter D.L a g : ℤˣ) : ℤ) • ⟨D.ρ g y, lat_stable hT.2 g y.2⟩) =
      B0198.Twists.cyclotomic D.L g * latticeValue hT x y := by
  apply PadicInt.ext
  push_cast [latticeValue_coe]
  change normalScale D T * D.β (((quadraticCharacter D.L a g : ℤˣ) : ℤ) • D.ρ g x)
      (((quadraticCharacter D.L a g : ℤˣ) : ℤ) • D.ρ g y) = _
  rw [beta_twist]
  ring

end B0198.Moment.Local
