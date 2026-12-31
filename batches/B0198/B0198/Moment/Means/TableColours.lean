module

public import B0198.Moment.Means.LiftBounds
public import B0198.Moment.Means.ColourBound
public import B0198.Moment.Means.FrobeniusDetermination
public import B0198.Moment.Means.OldCocycles
public import B0198.Moment.Cube.LiftLabels

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField

variable {D : Datum}

section ResidualField

theorem residueKernel_normal (d : LowDatum D) : (residueKernel (lowLattice_stable d)).Normal := by
  refine ⟨fun g hg h => ?_⟩
  rw [mem_residueKernel_iff] at hg ⊢
  intro x
  rw [residueAction_mul (lowLattice_stable d), residueAction_mul (lowLattice_stable d), hg,
    ← residueAction_mul (lowLattice_stable d), mul_inv_cancel,
    residueAction_one (lowLattice_stable d)]

theorem isGalois_residualField (d : LowDatum D) : IsGalois D.F (residualField D d.lattice) := by
  have : IsGalois D.F D.L := {}
  refine (InfiniteGalois.normal_iff_isGalois _).mp ?_
  rw [fixingSubgroup_residualField (lowLattice_isStable d)]
  exact residueKernel_normal d

theorem residualField_le_levelField (d : LowDatum D) (j : ℕ) :
    residualField D d.lattice ≤ levelField d j := by
  intro x hx
  change x ∈ IntermediateField.fixedField _
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  have hle : Subgroup.closure {g : Gal(D.L/D.F) | g ∈ referenceKernel d ∧
      (∀ y ∈ Lat D d.lattice, D.ρ g y - y ∈ scaled D d.lattice (j + 5)) ∧
      g (rootSystem D.L (j + 5) : D.L) = rootSystem D.L (j + 5)} ≤
        (residualField D d.lattice).fixingSubgroup :=
    (Subgroup.closure_le _).mpr fun g hg => hg.1.2.2.2.1
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).mp (hle hg) x hx

variable {d : LowDatum D} {g : Gal(D.L/D.F)}

theorem residueAction_fix (hg : g ∈ (residualField D d.lattice).fixingSubgroup)
    (x : Residue D d.lattice 1) : residueAction D d.lattice 1 g x = x := by
  rw [fixingSubgroup_residualField (lowLattice_isStable d)] at hg
  exact (mem_residueKernel_iff _ g).mp hg x

theorem column_fix (hg : g ∈ (residualField D d.lattice).fixingSubgroup) : d.column g = 0 := by
  rw [fixingSubgroup_residualField (lowLattice_isStable d)] at hg
  exact column_zero_of_mem d g hg

theorem dualAction_fix (hg : g ∈ (residualField D d.lattice).fixingSubgroup)
    (l : Residue D d.lattice 1 →+ ZMod 2) : dualAction D d.lattice g l = l :=
  DFunLike.ext _ _ fun x => by
    rw [dualAction_apply _ (lowLattice_stable d), residueAction_fix (inv_mem hg)]

theorem extendedAction_fix (hg : g ∈ (residualField D d.lattice).fixingSubgroup)
    (m : Residue D d.lattice 1 × ZMod 2) : extendedAction d g m = m := by
  refine Prod.ext ?_ rfl
  change residueAction D d.lattice 1 g m.1 + m.2 • d.column g = m.1
  rw [residueAction_fix hg, column_fix hg, smul_zero, add_zero]

theorem extendedDualAction_fix (hg : g ∈ (residualField D d.lattice).fixingSubgroup)
    (l : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) : extendedDualAction d g l = l :=
  DFunLike.ext _ _ fun m => by
    rw [extendedDualAction_apply, extendedAction_fix (inv_mem hg)]

end ResidualField

section Actions

variable (d : LowDatum D)

def residueHom (g : Gal(D.L/D.F)) : Residue D d.lattice 1 →+ Residue D d.lattice 1 :=
  AddMonoidHom.mk' (residueAction D d.lattice 1 g) (residueAction_add (lowLattice_stable d) 1 g)

def dualHom (g : Gal(D.L/D.F)) :
    (Residue D d.lattice 1 →+ ZMod 2) →+ (Residue D d.lattice 1 →+ ZMod 2) :=
  AddMonoidHom.mk' (dualAction D d.lattice g) fun l l' => DFunLike.ext _ _ fun x => by
    rw [AddMonoidHom.add_apply, dualAction_apply _ (lowLattice_stable d),
      dualAction_apply _ (lowLattice_stable d), dualAction_apply _ (lowLattice_stable d),
      AddMonoidHom.add_apply]

def extendedDualHom (g : Gal(D.L/D.F)) :
    (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) →+ (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) :=
  AddMonoidHom.mk' (extendedDualAction d g) fun l l' => DFunLike.ext _ _ fun m => by
    rw [AddMonoidHom.add_apply, extendedDualAction_apply, extendedDualAction_apply,
      extendedDualAction_apply, AddMonoidHom.add_apply]

def trivialHom (_ : Gal(D.L/D.F)) : ZMod 2 →+ ZMod 2 := AddMonoidHom.id (ZMod 2)

end Actions

section Restrictions

def restrictionSet {Ξ : Type} [AddCommGroup Ξ] (act : Gal(D.L/D.F) → Ξ →+ Ξ) (v : Place D.F) :
    Set (decomposition D.L v → Ξ) :=
  {r | ∃ Y : Gal(D.L/D.F) → Ξ, IsLocallyConstant Y ∧ (∀ g h, Y (g * h) = Y g + act g (Y h)) ∧
    r = fun g => Y g.1}

theorem restrictionSet_finite (d : LowDatum D) {Ξ : Type} [AddCommGroup Ξ] [Module (ZMod 2) Ξ]
    [Finite Ξ] (act : Gal(D.L/D.F) → Ξ →+ Ξ)
    (hact : ∀ g ∈ (residualField D d.lattice).fixingSubgroup, ∀ x, act g x = x)
    (v : Place D.F) : (restrictionSet act v).Finite := by
  cases v with
  | inr w =>
    have := (finite_decomposition_infinite (L := D.L) w).1
    exact Set.toFinite _
  | inl p =>
    have : FiniteDimensional D.F (residualField D d.lattice) := finiteDimensional_residualField d
    have : NumberField (residualField D d.lattice) := numberField_intermediateField _
    have : IsGalois D.F (residualField D d.lattice) := isGalois_residualField d
    obtain ⟨hP₀, -⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
    obtain ⟨κ, hκ⟩ := exists_decompositionColour (residualField D d.lattice) (primeAbove D.L p)
      hP₀ (under_primeAbove_ne_bot _ p) act hact
    have : Finite (oldColourType (residualField D d.lattice) Ξ p) :=
      (oldColourType_card (residualField D d.lattice) Ξ le_rfl p).1
    have hr : ∀ r : restrictionSet act (.inl p), ∃ Y : Gal(D.L/D.F) → Ξ, IsLocallyConstant Y ∧
        (∀ g h, Y (g * h) = Y g + act g (Y h)) ∧ r.1 = fun g => Y g.1 := fun r => r.2
    choose Y hY using hr
    let c : restrictionSet act (.inl p) → oldColourType (residualField D d.lattice) Ξ p :=
      fun r => κ ⟨Y r, (hY r).1, (hY r).2.1⟩
    refine Set.finite_coe_iff.mp (Finite.of_injective c fun r r' e => ?_)
    have h := hκ _ _ e
    apply Subtype.ext
    rw [(hY r).2.2, (hY r').2.2]
    funext g
    exact h g.1 g.2

open scoped Classical in
def restrictionColour {Ξ : Type} [AddCommGroup Ξ] (act : Gal(D.L/D.F) → Ξ →+ Ξ) (v : Place D.F)
    (Y : Gal(D.L/D.F) → Ξ) : Option (restrictionSet act v) :=
  if h : (fun g : decomposition D.L v => Y g.1) ∈ restrictionSet act v then some ⟨_, h⟩ else none

theorem eq_of_restrictionColour {Ξ : Type} [AddCommGroup Ξ] {act : Gal(D.L/D.F) → Ξ →+ Ξ}
    {v : Place D.F} {Y Y' : Gal(D.L/D.F) → Ξ} (hY : IsLocallyConstant Y)
    (hYm : ∀ g h, Y (g * h) = Y g + act g (Y h)) (hY' : IsLocallyConstant Y')
    (hYm' : ∀ g h, Y' (g * h) = Y' g + act g (Y' h))
    (e : restrictionColour act v Y = restrictionColour act v Y') :
    ∀ g ∈ decomposition D.L v, Y g = Y' g := by
  have h1 : (fun g : decomposition D.L v => Y g.1) ∈ restrictionSet act v := ⟨Y, hY, hYm, rfl⟩
  have h2 : (fun g : decomposition D.L v => Y' g.1) ∈ restrictionSet act v := ⟨Y', hY', hYm', rfl⟩
  unfold restrictionColour at e
  rw [dite_eq_left h1, dite_eq_left h2] at e
  have e' := congrArg Subtype.val (Option.some_injective _ e)
  intro g hg
  exact congrFun e' ⟨g, hg⟩

def IsUnramifiedCharacter (χ : Gal(D.L/D.F) → ZMod 2) : Prop :=
  IsLocallyConstant χ ∧ (∀ g h, χ (g * h) = χ g + χ h) ∧
    ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F),
      χ g = 0

open scoped Classical in
def characterColour (χ : Gal(D.L/D.F) → ZMod 2) :
    Option (UnramifiedCharacters D.L (enlargedSet D)) :=
  if h : IsUnramifiedCharacter χ then some ⟨χ, h⟩ else none

theorem eq_of_characterColour {χ χ' : Gal(D.L/D.F) → ZMod 2} (h : IsUnramifiedCharacter χ)
    (h' : IsUnramifiedCharacter χ') (e : characterColour χ = characterColour χ') : χ = χ' := by
  unfold characterColour at e
  rw [dite_eq_left h, dite_eq_left h'] at e
  exact congrArg Subtype.val (Option.some_injective _ e)

theorem ite_zero_eq {Ξ : Type} [Zero Ξ] {c c' : Prop} {_ : Decidable c} {_ : Decidable c'}
    {y y' : Ξ} (hc : c ↔ c') (h : c → y = y') :
    (if c then y else 0) = (if c' then y' else 0) := by
  by_cases h0 : c
  · rw [ite_eq_left h0, ite_eq_left (hc.mp h0), h h0]
  · rw [ite_eq_right h0, ite_eq_right (mt hc.mpr h0)]

end Restrictions

section Colours

def IsActivePrime (d : LowDatum D) (p : PrimeIdeal D.F) : Prop :=
  p ∉ enlargedSet D ∧ selPhi D.L p ∈ (residualField D d.lattice).fixingSubgroup

abbrev LocalColour (d : LowDatum D) (v : Place D.F) : Type :=
  (Residue D d.lattice 1 → Option (restrictionSet (residueHom d) v)) ×
  ((Residue D d.lattice 1 →+ ZMod 2) → Option (restrictionSet (dualHom d) v)) ×
  (Residue D d.lattice 1 × ZMod 2 → Option (restrictionSet (extendedHom d) v)) ×
  ((Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) → Option (restrictionSet (extendedDualHom d) v)) ×
  Option (restrictionSet (D := D) trivialHom v)

abbrev CoreColour (d : LowDatum D) : Type :=
  (Residue D d.lattice 1 → Residue D d.lattice 1 × Residue D d.lattice 1) ×
  ((Residue D d.lattice 1 →+ ZMod 2) →
    (Residue D d.lattice 1 →+ ZMod 2) × (Residue D d.lattice 1 →+ ZMod 2)) ×
  (Residue D d.lattice 1 × ZMod 2 →
    (Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2)) ×
  ((Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) →
    (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) × (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2)) ×
  (ZMod 2 × ZMod 2) × (Residue D d.lattice 2 × Residue D d.lattice 2) × (ZMod 2 × ZMod 2) ×
  ({z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2 // IsOldCocycle d z} →
    Residue D d.lattice 1 × ZMod 2) ×
  ((v : {v : Place D.F // IsOld (enlargedSet D) v}) → LocalColour d v.1) ×
  (Residue D d.lattice 1 × ZMod 2 → Option (UnramifiedCharacters D.L (enlargedSet D)))

abbrev SeparatingColour (fr : CubeFrame D) : Type :=
  (Residue D fr.d.lattice 1 →
    ↥(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) → Residue D fr.d.lattice 1) ×
  (↥(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) → ZMod 2)

def entryColour (fr : CubeFrame D) (p q : PrimeIdeal D.F) :
    CoreColour fr.d × SeparatingColour fr :=
  (((fr.fixedPlaceTable p q).vector, (fr.fixedPlaceTable p q).dual,
    (fr.fixedPlaceTable p q).extended, (fr.fixedPlaceTable p q).extendedDual,
    (fr.fixedPlaceTable p q).scalar, (fr.fixedPlaceTable p q).reference,
    (fr.fixedPlaceTable p q).base, fun z => z.1 (selPhi D.L q),
    fun v => (fun s => restrictionColour (residueHom fr.d) v.1 (sectionV fr.d p s),
      fun l => restrictionColour (dualHom fr.d) v.1 (sectionDual fr.d p l),
      fun m => restrictionColour (extendedHom fr.d) v.1 (sectionExtended fr.d p m),
      fun l => restrictionColour (extendedDualHom fr.d) v.1 (sectionExtendedDual fr.d p l),
      restrictionColour trivialHom v.1 (sectionScalar fr.d p 1)),
    fun m => characterColour ((fr.fixedPlaceTable p q).oldScalar m)),
    ((fr.fixedPlaceTable p q).separatingVector, (fr.fixedPlaceTable p q).separatingScalar))

theorem finite_oldPlaces : Finite {v : Place D.F // IsOld (enlargedSet D) v} := by
  have h : {v : Place D.F | IsOld (enlargedSet D) v} ⊆
      Sum.inl '' (enlargedSet D : Set (PrimeIdeal D.F)) ∪ Set.range Sum.inr := by
    rintro (p | w) hv
    · exact Or.inl ⟨p, hv, rfl⟩
    · exact Or.inr ⟨w, rfl⟩
  exact ((((enlargedSet D).finite_toSet.image _).union (Set.finite_range _)).subset h).to_subtype

theorem finite_coreColour (hbig : Arith.IsEnlargedAll) (htame : Local.TameGeneratorVanishing)
    (d : LowDatum D) : Finite (CoreColour d) := by
  have : Finite (Residue D d.lattice 1) := residue_finite (lowLattice_isStable d)
  have : Finite (Residue D d.lattice 2) := residue_finite_succ (lowLattice_isStable d) 1
  have : Finite (Residue D d.lattice 1 →+ ZMod 2) :=
    Finite.of_injective _ DFunLike.coe_injective
  have : Finite (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) :=
    Finite.of_injective _ DFunLike.coe_injective
  have := finite_oldCocycles hbig htame d
  have := finite_unramifiedCharacters D.L (enlargedSet D)
  have := finite_oldPlaces (D := D)
  have h1 : ∀ v, Finite (restrictionSet (residueHom d) v) := fun v =>
    (restrictionSet_finite d _ (fun g hg x => residueAction_fix hg x) v).to_subtype
  have h2 : ∀ v, Finite (restrictionSet (dualHom d) v) := fun v =>
    (restrictionSet_finite d _ (fun g hg x => dualAction_fix hg x) v).to_subtype
  have h3 : ∀ v, Finite (restrictionSet (extendedHom d) v) := fun v =>
    (restrictionSet_finite d _ (fun g hg x => extendedAction_fix hg x) v).to_subtype
  have h4 : ∀ v, Finite (restrictionSet (extendedDualHom d) v) := fun v =>
    (restrictionSet_finite d _ (fun g hg x => extendedDualAction_fix hg x) v).to_subtype
  have h5 : ∀ v, Finite (restrictionSet (D := D) trivialHom v) := fun v =>
    (restrictionSet_finite d trivialHom (fun _ _ _ => rfl) v).to_subtype
  have hL : ∀ v, Finite (LocalColour d v) := fun v => inferInstance
  have hO : Finite ({z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2 // IsOldCocycle d z} →
      Residue D d.lattice 1 × ZMod 2) := inferInstance
  have hP : Finite ((v : {v : Place D.F // IsOld (enlargedSet D) v}) → LocalColour d v.1) :=
    inferInstance
  infer_instance

end Colours

end B0198.Moment.Means
