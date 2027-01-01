module

public import B0198.RamifiedCharacters.Core.ExtendedFrobenius
public import B0198.RamifiedCharacters.Core.SmallRankDetection
public import B0198.RamifiedCharacters.Core.UnramifiedCocycles
public import B0198.RamifiedCharacters.Arithmetic.TameGeneratorVanishing
import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

theorem isLocallyConstant_quadraticCharacter {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (a : SquareClass F) :
    IsLocallyConstant (quadraticCharacter L a) := by
  classical
  set z := squareRoot L a
  have hopen :
      IsOpen ((MulAction.stabilizer Gal(L/F) z : Subgroup Gal(L/F)) : Set Gal(L/F)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    apply (krullTopology_mem_nhds_one_iff F L _).mpr
    refine ⟨IntermediateField.adjoin F {z},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) z),
      fun g hg => ?_⟩
    have := (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg z
      (IntermediateField.mem_adjoin_simple_self F z)
    exact MulAction.mem_stabilizer_iff.mpr this
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have ev : ∀ᶠ g' in 𝓝 g, g⁻¹ * g' ∈ MulAction.stabilizer Gal(L/F) z :=
    Filter.Tendsto.eventually ((continuous_const.mul continuous_id).tendsto g)
      (hopen.mem_nhds (by simp))
  filter_upwards [ev] with g' hg'
  have e : g' z = g z := by
    have h := MulAction.mem_stabilizer_iff.mp hg'
    rw [mul_smul, inv_smul_eq_iff] at h
    simpa [AlgEquiv.smul_def] using h
  simp [quadraticCharacter, z, e]

variable {D : Datum}

theorem isLocallyConstant_extendedCocycle {d : LowDatum D} (hd : HasReferencePair d)
    {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives d 2 a) : IsLocallyConstant (extendedCocycle d a θ) := by
  have hχ := isLocallyConstant_quadraticCharacter (L := D.L) a
  have hχ₀ := isLocallyConstant_quadraticCharacter (L := D.L) (referenceClass d)
  have hc := (referenceCocycle_spec hd).1.1
  have hdiff : IsLocallyConstant (referenceDifference d a θ) := by
    unfold referenceDifference
    exact hθ.1.comp₂ ((hχ.comp₂ hχ₀ fun u v => ((u * v : ℤˣ) : ℤ)).comp₂ hc fun k x => k • x)
      fun x y => x - y
  have hsign : IsLocallyConstant (referenceSign d a) := by
    unfold referenceSign
    exact hχ.comp₂ hχ₀ fun u v => if u = v then (0 : ZMod 2) else 1
  unfold extendedCocycle
  exact (hdiff.comp (Function.invFun (scaleResidue D d.lattice 1 1))).comp₂ hsign Prod.mk

def oddSupportFinset (D : Datum) (a : SquareClass D.F) : Finset (PrimeIdeal D.F) :=
  (oddSupport_finite (enlargedSet D) a).toFinset

theorem mem_oddSupportFinset {a : SquareClass D.F} {p : PrimeIdeal D.F} :
    p ∈ oddSupportFinset D a ↔ p ∉ enlargedSet D ∧ ¬ Even (ord p (Quotient.out a)) :=
  (oddSupport_finite (enlargedSet D) a).mem_toFinset

def IsUnramifiedCocycle (d : LowDatum D) (z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    Prop :=
  IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + extendedAction d g (z h)) ∧
    ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F),
      z g = 0

def extendedActionHom (d : LowDatum D) (g : Gal(D.L/D.F)) :
    Residue D d.lattice 1 × ZMod 2 →+ Residue D d.lattice 1 × ZMod 2 where
  toFun := extendedAction d g
  map_zero' := (extendedAction_laws d).2.2.1 g
  map_add' := (extendedAction_laws d).2.2.2 g

theorem finite_unramifiedCocycles (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D) :
    {z | IsUnramifiedCocycle d z}.Finite := by
  have hT := lattice_stable d
  have : Finite (Residue D d.lattice 1) := residue_finite hT
  exact finite_unramified_cocycles (extendedActionHom d) (extendedAction_laws d).1
    (extendedAction_laws d).2.1 _ (isOpen_fixingSubgroup_residualField hT)
    (fun g hg x => extendedAction_trivial d hg x) (enlargedSet D)
    (fun p hp g hg x => extendedAction_trivial d (inertia_le_fixingSubgroup hT hS.1 hp hg) x)

def unramifiedComponent (d : LowDatum D) (a : SquareClass D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice 2) (g : Gal(D.L/D.F)) :
    Residue D d.lattice 1 × ZMod 2 :=
  extendedCocycle d a θ g - ∑ p ∈ oddSupportFinset D a,
    sectionExtended d p (extendedCocycle d a θ (selTau D.L p)) g

theorem extendedCocycle_eq_add (d : LowDatum D) (a : SquareClass D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice 2) (g : Gal(D.L/D.F)) :
    extendedCocycle d a θ g = unramifiedComponent d a θ g + ∑ p ∈ oddSupportFinset D a,
      sectionExtended d p (extendedCocycle d a θ (selTau D.L p)) g :=
  (sub_add_cancel _ _).symm

theorem isUnramifiedCocycle_unramifiedComponent (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : Local.SectionFamilies) {d : LowDatum D} (hd : HasReferencePair d)
    {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives d 2 a)
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) :
    IsUnramifiedCocycle d (unramifiedComponent d a θ) := by
  classical
  have hT := lattice_stable d
  have : Finite (Residue D d.lattice 1) := residue_finite hT
  have hR : IsSectionData d (sectionData d) := Classical.epsilon_spec (hsec D d)
  obtain ⟨e1, emul, e0, eadd⟩ := extendedAction_laws d
  have hnot : ∀ p : PrimeIdeal D.F, p ∉ enlargedSet D → (2 : 𝓞 D.F) ∉ p.asIdeal :=
    fun p hp h => hp (hS.1 (D.dyadic p h))
  set P := oddSupportFinset D a
  set z := extendedCocycle d a θ
  have hP : ∀ {p}, p ∈ P → p ∉ enlargedSet D ∧ ¬ Even (ord p (Quotient.out a)) :=
    fun hp => mem_oddSupportFinset.1 hp
  have hRe : ∀ {p}, p ∈ P → IsLocallyConstant (sectionExtended d p (z (selTau D.L p))) ∧
      (∀ g h, sectionExtended d p (z (selTau D.L p)) (g * h) =
        sectionExtended d p (z (selTau D.L p)) g +
          extendedAction d g (sectionExtended d p (z (selTau D.L p)) h)) ∧
      sectionExtended d p (z (selTau D.L p)) (selTau D.L p) = z (selTau D.L p) ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F),
          sectionExtended d p (z (selTau D.L p)) g = 0 :=
    fun {p} hp => hR.2.2.1 p (hnot p (hP hp).1) (hP hp).1 _
      (extendedCocycle_selTau_fixed hS hd hθ hcol (hP hp).1 (hP hp).2)
  have hloc : IsLocallyConstant (unramifiedComponent d a θ) := by
    unfold unramifiedComponent
    exact (isLocallyConstant_extendedCocycle hd hθ).comp₂
      (isLocallyConstant_finset_sum P _ fun p hp => (hRe hp).1) fun x y => x - y
  have hcoc : ∀ g h, unramifiedComponent d a θ (g * h) =
      unramifiedComponent d a θ g + extendedAction d g (unramifiedComponent d a θ h) := by
    intro g h
    unfold unramifiedComponent
    rw [extendedCocycle_mul hd hθ hcol, Finset.sum_congr rfl fun p hp => (hRe hp).2.1 g h,
      Finset.sum_add_distrib]
    have e₁ := map_sub (extendedActionHom d g) (z h)
      (∑ p ∈ P, sectionExtended d p (z (selTau D.L p)) h)
    have e₂ := map_sum (extendedActionHom d g)
      (fun p => sectionExtended d p (z (selTau D.L p)) h) P
    change extendedAction d g _ = extendedAction d g _ - extendedAction d g _ at e₁
    change extendedAction d g _ = ∑ p ∈ P, extendedAction d g _ at e₂
    rw [e₁, e₂]
    abel
  refine ⟨hloc, hcoc, fun q hq g hg => ?_⟩
  by_cases hqP : q ∈ P
  · have odd := hnot q hq
    obtain ⟨hτ, hmove⟩ := selTau_spec_of_odd (L := D.L) q odd
    have hzτ : unramifiedComponent d a θ (selTau D.L q) = 0 := by
      unfold unramifiedComponent
      rw [Finset.sum_eq_single q, (hRe hqP).2.2.1, sub_self]
      · intro p hp hne
        exact (hRe hp).2.2.2 q hq (fun e => hne e.symm) _ hτ
      · intro h
        exact absurd hqP h
    let _ : TopologicalSpace (Residue D d.lattice 1 × ZMod 2) := ⊥
    have : DiscreteTopology (Residue D d.lattice 1 × ZMod 2) := ⟨rfl⟩
    let _ : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod 2) :=
      { smul := extendedAction d, one_smul := e1, mul_smul := emul, smul_zero := e0,
        smul_add := eadd }
    have h2 : IsAddPGroup 2 (Residue D d.lattice 1 × ZMod 2) := fun m => ⟨1, by
      rw [pow_one, ← Nat.cast_smul_eq_nsmul (ZMod 2), show ((2 : ℕ) : ZMod 2) = 0 by decide,
        zero_smul]⟩
    have hcont : ∀ x : Residue D d.lattice 1 × ZMod 2,
        Continuous fun g : Gal(D.L/D.F) => g • x := fun x =>
      ⟨fun U _ => isOpen_of_mul_mem _ (isOpen_fixingSubgroup_residualField hT) _
        fun g hg n hn => by
          show extendedAction d (g * n) x ∈ U
          rw [emul, extendedAction_trivial d hn]
          exact hg⟩
    have hord : ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∃ k : ℕ,
        ∀ x : Residue D d.lattice 1 × ZMod 2, g ^ (2 ^ k) • x = x := fun g hg =>
      ⟨0, fun x => by
        rw [pow_zero, pow_one]
        exact extendedAction_trivial d (inertia_le_fixingSubgroup hT hS.1 hq hg) x⟩
    exact (tame_generator_vanishing D.F D.L q odd _ hτ hmove (Residue D d.lattice 1 × ZMod 2)
      h2 hcont hord _ hloc.continuous hcoc hzτ).1 g hg
  · have even : Even (ord q (Quotient.out a)) := by
      by_contra h
      exact hqP (mem_oddSupportFinset.2 ⟨hq, h⟩)
    unfold unramifiedComponent
    rw [extendedCocycle_inertia hS hd hθ hcol hq even hg, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    exact (hRe hp).2.2.2 q hq (fun e => hqP (e ▸ hp)) g hg

end B0198.Moment
