module

public import B0198.RamifiedCharacters.Core.SmallRankDetection
public import B0198.RamifiedCharacters.Core.CharacterExpansion

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

theorem residueAction_add_level {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ)
    (g : Gal(D.L/D.F)) (x x' : Residue D T k) :
    residueAction D T k g (x + x') = residueAction D T k g x + residueAction D T k g x' := by
  obtain ⟨y, rfl⟩ := exists_toResidue k x
  obtain ⟨y', rfl⟩ := exists_toResidue k x'
  rw [← toResidue_add, residueAction_toResidue hT, residueAction_toResidue hT,
    residueAction_toResidue hT, ← toResidue_add]
  congr 1
  exact Subtype.ext (by simp)

def residueActionHom {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ)
    (g : Gal(D.L/D.F)) : Residue D T k →+ Residue D T k :=
  AddMonoidHom.mk' (residueAction D T k g) (residueAction_add_level hT k g)

theorem residueAction_sub_zsmul {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ)
    (g : Gal(D.L/D.F)) (x y : Residue D T k) (n : ℤ) :
    residueAction D T k g (x - n • y) = residueAction D T k g x - n • residueAction D T k g y := by
  have e := map_sub (residueActionHom hT k g) x (n • y)
  rw [map_zsmul] at e
  exact e

def residueMapHom (T : Set (Space D.n)) {k l : ℕ} (h : l ≤ k) : Residue D T k →+ Residue D T l :=
  AddMonoidHom.mk' (residueMap D T k l) (residueMap_add T h)

theorem residueMap_sub_zsmul (T : Set (Space D.n)) {k l : ℕ} (h : l ≤ k) (x y : Residue D T k)
    (n : ℤ) : residueMap D T k l (x - n • y) = residueMap D T k l x - n • residueMap D T k l y := by
  have e := map_sub (residueMapHom T h) x (n • y)
  rw [map_zsmul] at e
  exact e

theorem unit_zsmul_residue_one (T : Set (Space D.n)) (u : ℤˣ) (x : Residue D T 1) :
    (u : ℤ) • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [Units.val_one, one_zsmul]
  · rw [Units.val_neg, Units.val_one, neg_one_zsmul, residue_neg]

theorem residue_two_four (T : Set (Space D.n)) (x : Residue D T 2) : x + x + x + x = 0 := by
  have h : ((2 ^ 2 : ℕ) : ZMod (2 ^ 2)) • x = 0 := by
    rw [ZMod.natCast_self]
    exact zero_smul (ZMod (2 ^ 2)) x
  rw [Nat.cast_smul_eq_nsmul, show (2 ^ 2 : ℕ) = 4 from rfl] at h
  rw [← h]
  abel

theorem scale_residueMap (T : Set (Space D.n)) (x : Residue D T 2) :
    (scaleResidue D T 1 1 (residueMap D T 2 1 x) : Residue D T 2) = x + x := by
  obtain ⟨y, rfl⟩ := exists_toResidue 2 x
  rw [residueMap_toResidue (by norm_num), scaleResidue_toResidue_two, ← toResidue_add]
  congr 1
  apply Subtype.ext
  simp [two_nsmul]

theorem referenceCocycle_spec {d : LowDatum D} (hd : HasReferencePair d) :
    referenceCocycle d ∈ representatives d 2 (referenceClass d) ∧
      ∀ g, residueMap D d.lattice 2 1 (referenceCocycle d g) = d.column g :=
  Classical.epsilon_spec hd

theorem units_one_ne_neg_one : (1 : ℤˣ) ≠ -1 := by decide

theorem units_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

theorem sign_identity {R : Type} [AddCommGroup R] (ug u0g uh u0h : ℤˣ) (t A c B : R)
    (hc : c + c + c + c = 0) :
    t + (ug : ℤ) • A - ((ug * uh * (u0g * u0h) : ℤˣ) : ℤ) • (c + (u0g : ℤ) • B) =
      t - ((ug * u0g : ℤˣ) : ℤ) • c +
        ((ug : ℤ) • (A - ((uh * u0h : ℤˣ) : ℤ) • B) + if uh = u0h then 0 else c + c) := by
  rcases Int.units_eq_one_or ug with rfl | rfl <;>
    rcases Int.units_eq_one_or u0g with rfl | rfl <;>
    rcases Int.units_eq_one_or uh with rfl | rfl <;>
    rcases Int.units_eq_one_or u0h with rfl | rfl <;>
    simp <;>
    first
    | (abel; done)
    | (rw [← sub_eq_zero, ← hc]; abel; done)
    | (rw [← sub_eq_zero, ← neg_eq_zero, ← hc]; abel)

def referenceDifference (d : LowDatum D) (a : SquareClass D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice 2) (g : Gal(D.L/D.F)) : Residue D d.lattice 2 :=
  θ g - ((quadraticCharacter D.L a g * quadraticCharacter D.L (referenceClass d) g : ℤˣ) : ℤ) •
    referenceCocycle d g

theorem referenceDifference_mul {d : LowDatum D} (hd : HasReferencePair d) {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2} (hθ : θ ∈ representatives d 2 a)
    (g h : Gal(D.L/D.F)) :
    referenceDifference d a θ (g * h) = referenceDifference d a θ g +
      (twistedAction D d.lattice 2 a g (referenceDifference d a θ h) +
        if quadraticCharacter D.L a h = quadraticCharacter D.L (referenceClass d) h then 0
        else referenceCocycle d g + referenceCocycle d g) := by
  have hT := lattice_stable d
  have hc := (referenceCocycle_spec hd).1.2.1
  have hθc := hθ.2.1
  unfold referenceDifference
  rw [hθc g h, hc g h, map_mul (quadraticCharacter D.L a), map_mul (quadraticCharacter D.L _)]
  unfold twistedAction
  rw [residueAction_sub_zsmul hT]
  exact sign_identity _ _ _ _ _ _ _ _ (residue_two_four _ _)

theorem referenceDifference_residueMap {d : LowDatum D} (hd : HasReferencePair d)
    {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) (g : Gal(D.L/D.F)) :
    residueMap D d.lattice 2 1 (referenceDifference d a θ g) = 0 := by
  unfold referenceDifference
  rw [residueMap_sub_zsmul _ (by norm_num), hcol, (referenceCocycle_spec hd).2,
    unit_zsmul_residue_one, sub_self]

def extendedCocycle (d : LowDatum D) (a : SquareClass D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice 2) (g : Gal(D.L/D.F)) :
    Residue D d.lattice 1 × ZMod 2 :=
  (Function.invFun (scaleResidue D d.lattice 1 1) (referenceDifference d a θ g),
    referenceSign d a g)

theorem extendedCocycle_fst {d : LowDatum D} (hd : HasReferencePair d) {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) (g : Gal(D.L/D.F)) :
    (scaleResidue D d.lattice 1 1 (extendedCocycle d a θ g).1 : Residue D d.lattice 2) =
      referenceDifference d a θ g :=
  Function.invFun_eq (mem_range_scaleResidue 1 1 (referenceDifference_residueMap hd hcol g))

theorem referenceSign_mul (d : LowDatum D) (a : SquareClass D.F) (g h : Gal(D.L/D.F)) :
    referenceSign d a (g * h) = referenceSign d a g + referenceSign d a h := by
  unfold referenceSign
  rw [map_mul (quadraticCharacter D.L a), map_mul (quadraticCharacter D.L _)]
  generalize quadraticCharacter D.L a g = u₁
  generalize quadraticCharacter D.L a h = u₂
  generalize quadraticCharacter D.L (referenceClass d) g = u₃
  generalize quadraticCharacter D.L (referenceClass d) h = u₄
  rcases Int.units_eq_one_or u₁ with rfl | rfl <;> rcases Int.units_eq_one_or u₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or u₃ with rfl | rfl <;>
    rcases Int.units_eq_one_or u₄ with rfl | rfl <;>
    simp [zmod_two_one_add_one]

theorem scale_column {d : LowDatum D} (hd : HasReferencePair d) (g : Gal(D.L/D.F)) :
    (scaleResidue D d.lattice 1 1 (d.column g) : Residue D d.lattice 2) =
      referenceCocycle d g + referenceCocycle d g := by
  rw [← (referenceCocycle_spec hd).2 g]
  exact scale_residueMap _ _

theorem extendedCocycle_mul {d : LowDatum D} (hd : HasReferencePair d) {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2} (hθ : θ ∈ representatives d 2 a)
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) (g h : Gal(D.L/D.F)) :
    extendedCocycle d a θ (g * h) =
      extendedCocycle d a θ g + extendedAction d g (extendedCocycle d a θ h) := by
  have hT := lattice_stable d
  apply Prod.ext
  · apply scaleResidue_injective 1 1
    show (scaleResidue D d.lattice 1 1 (extendedCocycle d a θ (g * h)).1 :
        Residue D d.lattice 2) = scaleResidue D d.lattice 1 1 ((extendedCocycle d a θ g).1 +
          (residueAction D d.lattice 1 g (extendedCocycle d a θ h).1 +
            (extendedCocycle d a θ h).2 • d.column g))
    rw [scaleResidue_add, scaleResidue_add, extendedCocycle_fst hd hcol,
      extendedCocycle_fst hd hcol, ← twistedAction_level_one _ a,
      scaleResidue_twistedAction_two hT, extendedCocycle_fst hd hcol,
      referenceDifference_mul hd hθ]
    congr 2
    show _ = (scaleResidue D d.lattice 1 1 (referenceSign d a h • d.column g) :
      Residue D d.lattice 2)
    unfold referenceSign
    split_ifs
    · rw [show (0 : ZMod 2) • d.column g = 0 from
        zero_smul (ZMod 2) (d.column g), scaleResidue_zero]
    · rw [show (1 : ZMod 2) • d.column g = d.column g from
        one_smul (ZMod 2) (d.column g), scale_column hd]
  · exact referenceSign_mul d a g h

theorem extendedCocycle_injOn {d : LowDatum D} (hd : HasReferencePair d) (a : SquareClass D.F) :
    Set.InjOn (extendedCocycle d a) {θ | ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g} := by
  intro θ hθ θ' hθ' e
  funext g
  have h := congrArg (fun z => (scaleResidue D d.lattice 1 1 (z g).1 : Residue D d.lattice 2)) e
  rw [extendedCocycle_fst hd hθ, extendedCocycle_fst hd hθ'] at h
  unfold referenceDifference at h
  exact sub_left_injective h

end B0198.Moment
