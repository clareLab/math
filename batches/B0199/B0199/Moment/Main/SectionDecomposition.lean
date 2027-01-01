module

public import B0199.Moment.Main.FrobeniusEquations
public import B0199.Moment.Main.SmallRankDetection

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

theorem supportSet_finite (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (χ : PChar D.p D.F D.L) : (supportSet D.p D.L (enlargedSet D) χ).Finite := by
  obtain ⟨E, C, -, -, hsupp, -, -, -⟩ := hfib D.p D.F D.L (enlargedSet D) (hbig D).2.1
  exact (hsupp χ).1

theorem support_norm (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    {χ : PChar D.p D.F D.L} {q : PrimeIdeal D.F}
    (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] := by
  obtain ⟨E, C, -, -, hsupp, -, -, -⟩ := hfib D.p D.F D.L (enlargedSet D) (hbig D).2.1
  exact ((hsupp χ).2 q hq).2

open scoped Classical in
def supportFinset (D : Datum) (χ : PChar D.p D.F D.L) : Finset (PrimeIdeal D.F) :=
  if h : (supportSet D.p D.L (enlargedSet D) χ).Finite then h.toFinset else ∅

set_option linter.deprecated false in
theorem mem_supportFinset (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    {χ : PChar D.p D.F D.L} {q : PrimeIdeal D.F} :
    q ∈ supportFinset D χ ↔ q ∈ supportSet D.p D.L (enlargedSet D) χ := by
  unfold supportFinset
  rw [dif_pos (supportSet_finite hfib hbig χ), Set.Finite.mem_toFinset]

def extendedActionHom (d : LowDatum D) (g : Gal(D.L/D.F)) :
    Residue D d.lattice 1 × ZMod D.p →+ Residue D d.lattice 1 × ZMod D.p where
  toFun := extendedAction d g
  map_zero' := extendedAction_zero d g
  map_add' := extendedAction_add d g

def IsUnramifiedCocycle (d : LowDatum D) (z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    Prop :=
  IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + extendedAction d g (z h)) ∧
    ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
      ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z h = 0

section Decomposition

variable (d : LowDatum D) (χ : PChar D.p D.F D.L) (θ : Gal(D.L/D.F) → Residue D d.lattice 2)

def sectionSum (g : Gal(D.L/D.F)) : Residue D d.lattice 1 × ZMod D.p :=
  ∑ q ∈ supportFinset D χ, sectionExtended d q (extendedCocycle d χ θ (selTau D q)) g

def unramifiedComponent (g : Gal(D.L/D.F)) : Residue D d.lattice 1 × ZMod D.p :=
  extendedCocycle d χ θ g - sectionSum d χ θ g

theorem extendedCocycle_eq_add (g : Gal(D.L/D.F)) :
    extendedCocycle d χ θ g = unramifiedComponent d χ θ g + sectionSum d χ θ g :=
  (sub_add_cancel _ _).symm

variable {d χ θ}

theorem section_props (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hsec : Local.SectionFamiliesP) (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    IsLocallyConstant (sectionExtended d q (extendedCocycle d χ θ (selTau D q))) ∧
      (∀ g h, sectionExtended d q (extendedCocycle d χ θ (selTau D q)) (g * h) =
        sectionExtended d q (extendedCocycle d χ θ (selTau D q)) g +
          extendedAction d g (sectionExtended d q (extendedCocycle d χ θ (selTau D q)) h)) ∧
      sectionExtended d q (extendedCocycle d χ θ (selTau D q)) (selTau D q) =
        extendedCocycle d χ θ (selTau D q) ∧
      ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → r ≠ q →
        ∀ g ∈ (primeAbove D.L r).inertia Gal(D.L/D.F),
          sectionExtended d q (extendedCocycle d χ θ (selTau D q)) g = 0 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (hsec D d).2.2.1 q hq.1 (support_norm hfib hbig hq) _
    (extendedCocycle_selTau_fixed hfib hbig hθ hcol hq)
  exact ⟨h1, h2, h3, h4⟩

theorem isUnramifiedCocycle_unramifiedComponent (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (hsec : Local.SectionFamiliesP)
    (htg : Local.TameGeneratorP) (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) :
    IsUnramifiedCocycle d (unramifiedComponent d χ θ) := by
  classical
  have hT := lattice_stable d
  have : Finite (Residue D d.lattice 1) := residue_finite hT 1
  have hP : ∀ {q}, q ∈ supportFinset D χ → q ∈ supportSet D.p D.L (enlargedSet D) χ :=
    fun hq => (mem_supportFinset hfib hbig).1 hq
  have hloc : IsLocallyConstant (unramifiedComponent d χ θ) := by
    unfold unramifiedComponent sectionSum
    exact (isLocallyConstant_extendedCocycle hθ).comp₂ (isLocallyConstant_finset_sum _ _
      fun q hq => (section_props hfib hbig hsec hθ hcol (hP hq)).1) fun x y => x - y
  have hcoc : ∀ g h, unramifiedComponent d χ θ (g * h) =
      unramifiedComponent d χ θ g + extendedAction d g (unramifiedComponent d χ θ h) := by
    intro g h
    unfold unramifiedComponent sectionSum
    rw [extendedCocycle_mul hθ hcol, Finset.sum_congr rfl fun q hq =>
      (section_props hfib hbig hsec hθ hcol (hP hq)).2.1 g h, Finset.sum_add_distrib]
    have e₁ := map_sub (extendedActionHom d g) (extendedCocycle d χ θ h)
      (∑ q ∈ supportFinset D χ, sectionExtended d q (extendedCocycle d χ θ (selTau D q)) h)
    have e₂ := map_sum (extendedActionHom d g)
      (fun q => sectionExtended d q (extendedCocycle d χ θ (selTau D q)) h) (supportFinset D χ)
    change extendedAction d g _ = extendedAction d g _ - extendedAction d g _ at e₁
    change extendedAction d g _ = ∑ q ∈ supportFinset D χ, extendedAction d g _ at e₂
    rw [e₁, e₂]
    abel
  refine ⟨hloc, hcoc, fun q hq g hg => ?_⟩
  have hqS := notMem_S_of_enlarged hbig hq
  by_cases hqP : q ∈ supportSet D.p D.L (enlargedSet D) χ
  · have hqF : q ∈ supportFinset D χ := (mem_supportFinset hfib hbig).2 hqP
    have hτ := (selTau_spec D q hqS).1
    have hzτ : unramifiedComponent d χ θ (selTau D q) = 0 := by
      unfold unramifiedComponent sectionSum
      rw [Finset.sum_eq_single q, (section_props hfib hbig hsec hθ hcol hqP).2.2.1, sub_self]
      · intro r hr hne
        exact (section_props hfib hbig hsec hθ hcol (hP hr)).2.2.2 q hq (fun e => hne e.symm) _
          hτ
      · intro h
        exact absurd hqF h
    have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
    let _ : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod D.p) :=
      { smul := fun g x => extendedAction d g x
        one_smul := extendedAction_one d
        mul_smul := extendedAction_mul d
        smul_zero := extendedAction_zero d
        smul_add := extendedAction_add d }
    have hpg : IsAddPGroup D.p (Residue D d.lattice 1 × ZMod D.p) := fun m => ⟨1, by
      rw [pow_one, Prod.smul_def, residue_one_p_smul, Prod.ext_iff]
      exact ⟨rfl, by simp⟩⟩
    have hopen : ∀ x : Residue D d.lattice 1 × ZMod D.p,
        IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)) := fun x =>
      Subgroup.isOpen_mono (fun g hg => MulAction.mem_stabilizer_iff.2
        (extendedAction_fixed d hg x)) (isOpen_fixingSubgroup_residualField hT)
    have hord : ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∃ k : ℕ,
        ∀ x : Residue D d.lattice 1 × ZMod D.p, g ^ (D.p ^ k) • x = x := fun g hg =>
      ⟨0, fun x => by
        rw [pow_zero, pow_one]
        exact extendedAction_fixed d (inertia_le_residualField hT hqS hg) x⟩
    exact ((htg D q (notMem_of_notMem_S hqS)).2.2.2 _ hpg hopen hord _ hloc hcoc hzτ).1 g hg
  · have hun : ¬ ramifiedAt D.p D.L χ q := fun h => hqP ⟨hq, h⟩
    unfold unramifiedComponent sectionSum
    rw [extendedCocycle_inertia_unramified hbig hθ hcol hq hun hg, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun r hr => ?_
    exact (section_props hfib hbig hsec hθ hcol (hP hr)).2.2.2 q hq
      (fun e => hqP (e ▸ hP hr)) g hg

end Decomposition

end B0199.Moment
