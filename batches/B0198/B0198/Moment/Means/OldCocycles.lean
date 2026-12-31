module

public import B0198.Moment.Means.SeparatingSize

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField

variable {D : Datum}

theorem oldCocycle_character {d : LowDatum D} {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2}
    (hz : IsOldCocycle d z) :
    IsLocallyConstant (fun g => (z g).2) ∧ (∀ g h, (z (g * h)).2 = (z g).2 + (z h).2) ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), (z g).2 = 0 := by
  refine ⟨hz.1.comp Prod.snd, fun g h => ?_, fun q hq g hg => by rw [hz.2.2 q hq g hg]; rfl⟩
  rw [hz.2.1 g h]
  rfl

def oldCharacter {d : LowDatum D} (z : {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2 //
    IsOldCocycle d z}) : UnramifiedCharacters D.L (enlargedSet D) :=
  ⟨fun g => (z.1 g).2, oldCocycle_character z.2⟩

open scoped Classical in
def oldBase (d : LowDatum D) (χ : UnramifiedCharacters D.L (enlargedSet D)) :
    Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2 :=
  if h : ∃ z, IsOldCocycle d z ∧ ∀ g, (z g).2 = χ.1 g then Classical.choose h else 0

theorem oldBase_spec {d : LowDatum D} {χ : UnramifiedCharacters D.L (enlargedSet D)}
    (h : ∃ z, IsOldCocycle d z ∧ ∀ g, (z g).2 = χ.1 g) :
    IsOldCocycle d (oldBase d χ) ∧ ∀ g, (oldBase d χ g).2 = χ.1 g := by
  classical
  unfold oldBase
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem finite_oldCocycles (hbig : Arith.IsEnlargedAll) (htame : Local.TameGeneratorVanishing)
    (d : LowDatum D) :
    Finite {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2 // IsOldCocycle d z} := by
  classical
  have := finite_tameCocycles_empty hbig htame d
  have := finite_unramifiedCharacters D.L (enlargedSet D)
  have hT := lowLattice_stable d
  have hb : ∀ z : {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2 // IsOldCocycle d z},
      IsOldCocycle d (oldBase d (oldCharacter z)) ∧
        ∀ g, (oldBase d (oldCharacter z) g).2 = (z.1 g).2 := fun z =>
    oldBase_spec ⟨z.1, z.2, fun _ => rfl⟩
  have hw : ∀ z : {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2 // IsOldCocycle d z},
      (fun g => (z.1 g).1 - (oldBase d (oldCharacter z) g).1) ∈ tameCocycles d ∅ := by
    intro z
    obtain ⟨hb1, hb2⟩ := hb z
    refine ⟨(z.2.1.comp Prod.fst).comp₂ (hb1.1.comp Prod.fst) (· - ·), fun g h => ?_,
      fun g hg => ?_⟩
    · have e1 := z.2.2.1 g h
      have e2 := hb1.2.1 g h
      have e3 := hb2 h
      simp only [extendedAction] at e1 e2
      beta_reduce
      rw [e1, e2]
      simp only [Prod.fst_add, e3]
      have ha := residueAction_add hT 1 g ((z.1 h).1 - (oldBase d (oldCharacter z) h).1)
        (oldBase d (oldCharacter z) h).1
      rw [sub_add_cancel] at ha
      rw [ha]
      abel
    · obtain ⟨q, hq, -, h2, rfl⟩ := hg
      have hin := (B0198.Moment.Means.selTau_spec (L := D.L) q h2).1
      simp only [z.2.2.2 q hq _ hin, hb1.2.2 q hq _ hin, Prod.fst_zero, sub_self]
  let ι : {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2 // IsOldCocycle d z} →
      UnramifiedCharacters D.L (enlargedSet D) × tameCocycles d ∅ := fun z =>
    (oldCharacter z, ⟨_, hw z⟩)
  refine Finite.of_injective ι fun z z' e => ?_
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e2' := congrArg Subtype.val e2
  have ebase : oldBase d (oldCharacter z) = oldBase d (oldCharacter z') := by rw [e1]
  refine Subtype.ext (funext fun g => Prod.ext ?_ ?_)
  · have := congrFun e2' g
    simp only [ebase] at this
    exact sub_left_inj.mp this
  · exact congrFun (congrArg Subtype.val e1) g

end B0198.Moment.Means
