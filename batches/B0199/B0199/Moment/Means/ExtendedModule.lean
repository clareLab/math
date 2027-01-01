module

public import B0199.Moment.Means.ExtendedLaws
public import B0199.Moment.Means.ResidueFinite
public import B0199.Moment.Means.RootLevels
public import B0199.Moment.Conditions
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

variable {D : Datum}

theorem mem_fixingSubgroup_residualField (T : Set (SpaceP D.p D.n)) (g : Gal(D.L/D.F))
    (h1 : ∀ x : Residue D T 1, residueAct D T 1 g x = x) (h2 : g (zetaL D : D.L) = zetaL D) :
    g ∈ (residualField D T).fixingSubgroup := by
  let H := Subgroup.closure
    {g : Gal(D.L/D.F) | (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧
      g (zetaL D : D.L) = zetaL D}
  have hle : H ≤ (IntermediateField.fixedField H).fixingSubgroup :=
    (IntermediateField.le_fixedField_iff_le_fixingSubgroup H _).mp le_rfl
  exact hle (Subgroup.subset_closure ⟨h1, h2⟩)

theorem residueAct_eq_of_rho (T : Set (SpaceP D.p D.n)) (g : Gal(D.L/D.F)) (hg : D.ρ g = 1)
    (x : Residue D T 1) : residueAct D T 1 g x = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueAct_mk]
  congr 1
  apply Subtype.ext
  change D.ρ g y = y
  rw [hg]
  rfl

theorem inertia_le_fixingSubgroup (hζ : Main.ZetaSpec) (T : Set (SpaceP D.p D.n))
    (q : PrimeIdeal D.F) (hqS : q ∉ D.S) (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (P : Ideal (𝓞 D.L)) (hP : P.IsPrime) (hl : P.LiesOver q.asIdeal) (g : Gal(D.L/D.F))
    (hg : g ∈ P.inertia Gal(D.L/D.F)) : g ∈ (residualField D T).fixingSubgroup :=
  mem_fixingSubgroup_residualField T g
    (residueAct_eq_of_rho T g (D.unram q hqS P hP hl g hg))
    (inertia_fixes_root q P Fact.out hq g hg _ (zetaL_pow D (hζ D)))

theorem column_fixing (hcol : Main.LowColumnsSpec) (d : LowDatum D) (g : Gal(D.L/D.F))
    (hg : g ∈ (residualField D d.lattice).fixingSubgroup) : d.column g = 0 := by
  have hlow := (hcol D d.lattice d.1.1.2 d.column).mp d.1.2.2
  have e := hlow.2.2 1 g hg
  rw [one_mul] at e
  rw [e]
  exact cocycle_one (residueAct_distrib D d.lattice 1) (column_cocycle d)

theorem extendedAction_eq_self (d : LowDatum D) (g : Gal(D.L/D.F))
    (h1 : ∀ x : Residue D d.lattice 1, residueAct D d.lattice 1 g x = x) (h2 : d.column g = 0)
    (m : Residue D d.lattice 1 × ZMod D.p) : extendedAction d g m = m := by
  unfold extendedAction
  rw [h1, h2, nsmul_zero, sub_zero]

theorem extendedAction_inertia (hζ : Main.ZetaSpec) (hcol : Main.LowColumnsSpec)
    (d : LowDatum D) (q : PrimeIdeal D.F) (hqS : q ∉ D.S) (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (P : Ideal (𝓞 D.L)) (hP : P.IsPrime) (hl : P.LiesOver q.asIdeal) (g : Gal(D.L/D.F))
    (hg : g ∈ P.inertia Gal(D.L/D.F)) (m : Residue D d.lattice 1 × ZMod D.p) :
    extendedAction d g m = m :=
  extendedAction_eq_self d g (residueAct_eq_of_rho _ g (D.unram q hqS P hP hl g hg))
    (column_fixing hcol d g (inertia_le_fixingSubgroup hζ _ q hqS hq P hP hl g hg)) m

theorem column_locallyConstant (d : LowDatum D) : IsLocallyConstant d.column := by
  obtain ⟨χ, τ, hτ, hcol⟩ := d.2
  have e : d.column = fun g => residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) :=
    funext fun g => (hcol g).symm
  rw [e]
  exact hτ.1.comp _

theorem extendedAction_locallyConstant (hlat : Main.LowLatticesSpec) (d : LowDatum D)
    (m : Residue D d.lattice 1 × ZMod D.p) : IsLocallyConstant fun g => extendedAction d g m := by
  have hT := (hlat D).1 d.lattice d.1.1.2
  have h1 := residueAct_locallyConstant D d.lattice hT m.1
  have h2 := column_locallyConstant d
  exact (h1.comp₂ h2 fun a b => (a - m.2.val • b, m.2) : IsLocallyConstant _)

theorem residue_finite_low (hlat : Main.LowLatticesSpec) (d : LowDatum D) :
    Finite (Residue D d.lattice 1) :=
  residue_finite D d.lattice ((hlat D).1 d.lattice d.1.1.2)

abbrev residueModule (d : LowDatum D) : Module (ZMod D.p) (Residue D d.lattice 1) :=
  AddCommGroup.zmodModule (residue_p_smul D d.lattice)

theorem cyclotomicModP_selTau (hζ : Main.ZetaSpec) (hgen : Local.TameGeneratorP)
    (q : PrimeIdeal D.F) (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal) : cyclotomicModP D (selTau D q) = 1 := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  exact cyclotomicModP_inertia D (hζ D) q hq (primeAbove D.L q) (selTau D q)
    (hgen D q hq).1.1

theorem cyclotomicModP_selPhi (hζ : Main.ZetaSpec) (hgen : Local.TameGeneratorP)
    (q : PrimeIdeal D.F) (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) : cyclotomicModP D (selPhi D q) = 1 := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  exact cyclotomicModP_frobenius D (hζ D) q hq hN (primeAbove D.L q) (selPhi D q)
    (hgen D q hq).2.2.1

end B0199.Moment.Means
