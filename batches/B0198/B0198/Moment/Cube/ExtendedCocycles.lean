module

public import B0198.Moment.Cube.RepresentativeTransfer

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

theorem quadraticBit_of_neg {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] {a : SquareClass F} {g : Gal(L/F)}
    (h : quadraticCharacter L a g = -1) : quadraticBit L a g = 1 := by
  unfold quadraticBit
  rw [h]
  decide

theorem extended_identity {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (ρ : M →+ M)
    (y₁ y₂ y₃ c₁ c₂ c₃ : M) (β₁ β₂ β₃ : ZMod 2) (hβ : β₃ = β₁ + β₂) (hc : c₃ = c₁ + ρ c₂) :
    β₁ • ρ c₂ + (y₃ - β₃ • c₃ - (y₁ - β₁ • c₁) - ρ (y₂ - β₂ • c₂)) =
      y₃ - y₁ - (ρ y₂ + β₂ • c₁) := by
  have h2 : ∀ x : M, x + x = 0 := fun x => by
    rw [← one_smul (ZMod 2) x, ← add_smul, show (1 + 1 : ZMod 2) = 0 from rfl, zero_smul]
  subst hβ hc
  rcases zmod_two_cases β₁ with rfl | rfl <;> rcases zmod_two_cases β₂ with rfl | rfl
  · simp only [zero_smul, add_zero, sub_zero, zero_add]
  · simp only [zero_smul, one_smul, zero_add, sub_zero, map_sub]
    abel
  · simp only [zero_smul, one_smul, add_zero, sub_zero]
    abel
  · simp only [show (1 + 1 : ZMod 2) = 0 from rfl, zero_smul, one_smul, sub_zero, map_sub]
    calc _ = y₃ - y₁ - (ρ y₂ + c₁) + (c₁ + c₁) + (ρ c₂ + ρ c₂) := by abel
      _ = y₃ - y₁ - (ρ y₂ + c₁) := by rw [h2, h2, add_zero, add_zero]

variable {D : Datum} {T : Set (Space D.n)}

theorem reduction_doubling (x : Residue D T 1) : reduction 1 (doubling 1 x) = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  show reduction 1 (doubling 1 (toResidue D T 1 y)) = 0
  rw [doubling_mk, reduction_mk]
  unfold toResidue
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact AddSubgroup.mem_map.mpr ⟨y, y.2, by simp⟩

theorem reduction_eq_residueMap (x : Residue D T 2) : reduction 1 x = residueMap D T 2 1 x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  show reduction 1 (toResidue D T 2 y) = residueMap D T 2 1 (toResidue D T 2 y)
  rw [reduction_mk, residueMap_mk (by norm_num)]

theorem two_nsmul_eq_doubling (x : Residue D T 2) :
    (2 : ℕ) • x = doubling 1 (reduction 1 x) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  show (2 : ℕ) • toResidue D T 2 y = doubling 1 (reduction 1 (toResidue D T 2 y))
  rw [reduction_mk, doubling_mk]
  unfold toResidue
  rw [← QuotientAddGroup.mk_nsmul]

def halving (x : Residue D T 2) : Residue D T 1 := Classical.epsilon fun s => doubling 1 s = x

theorem doubling_halving {x : Residue D T 2} (hx : reduction 1 x = 0) :
    doubling 1 (halving x) = x :=
  Classical.epsilon_spec (p := fun s => doubling 1 s = x) (exists_doubling_of_reduction 1 x hx)

theorem halving_doubling (x : Residue D T 1) : halving (doubling 1 x) = x :=
  doubling_injective 1 (doubling_halving (reduction_doubling x))

theorem zero_smul_residue (x : Residue D T 1) : (0 : ZMod 2) • x = 0 := zero_smul (ZMod 2) x

section Action

variable (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T)
include hT

theorem twistedAction_doubling (c : SquareClass D.F) (g : Gal(D.L/D.F)) (x : Residue D T 1) :
    twistedAction D T 2 c g (doubling 1 x) = doubling 1 (residueAction D T 1 g x) := by
  have h := doubling_twistedAction hT 1 c g x
  rw [twistedAction_one] at h
  exact h.symm

theorem twistedAction_add' (c : SquareClass D.F) (g : Gal(D.L/D.F)) (k : ℕ)
    (x y : Residue D T k) :
    twistedAction D T k c g (x + y) = twistedAction D T k c g x + twistedAction D T k c g y := by
  unfold twistedAction
  rw [← residueHom_apply hT k g (x + y), map_add, residueHom_apply, residueHom_apply, zsmul_add]

theorem twistedAction_sub_twistedAction (c c' : SquareClass D.F) (g : Gal(D.L/D.F))
    (w : Residue D T 2) :
    twistedAction D T 2 c g w - twistedAction D T 2 c' g w =
      doubling 1 ((quadraticBit D.L c g - quadraticBit D.L c' g) •
        residueAction D T 1 g (reduction 1 w)) := by
  have hred : reduction 1 (residueAction D T 2 g w) = residueAction D T 1 g (reduction 1 w) :=
    reduction_residueAction hT 1 g w
  rcases Int.units_eq_one_or (quadraticCharacter D.L c g) with h | h <;>
    rcases Int.units_eq_one_or (quadraticCharacter D.L c' g) with h' | h'
  · rw [(quadraticBit_eq_zero_iff c g).mpr h, (quadraticBit_eq_zero_iff c' g).mpr h', sub_self,
      zero_smul_residue, map_zero]
    unfold twistedAction
    rw [h, h', sub_self]
  · rw [(quadraticBit_eq_zero_iff c g).mpr h, quadraticBit_of_neg h',
      show (0 : ZMod 2) - 1 = 1 from rfl, one_smul, ← hred, ← two_nsmul_eq_doubling]
    unfold twistedAction
    rw [h, h', Units.val_one, Units.val_neg, Units.val_one, one_smul, neg_smul, one_smul,
      sub_neg_eq_add, two_nsmul]
  · rw [quadraticBit_of_neg h, (quadraticBit_eq_zero_iff c' g).mpr h',
      show (1 : ZMod 2) - 0 = 1 from rfl, one_smul, ← hred]
    unfold twistedAction
    rw [h, h', Units.val_one, Units.val_neg, Units.val_one, one_smul, neg_smul, one_smul]
    have e : -residueAction D T 2 g w - residueAction D T 2 g w =
        -((2 : ℕ) • residueAction D T 2 g w) := by
      rw [two_nsmul]
      abel
    rw [e, two_nsmul_eq_doubling, ← map_neg, neg_eq_self_one]
  · rw [quadraticBit_of_neg h, quadraticBit_of_neg h', sub_self, zero_smul_residue, map_zero]
    unfold twistedAction
    rw [h, h', sub_self]

end Action

variable (d : LowDatum D)

theorem column_one : d.column 1 = 0 := by
  have e := (column_isLowColumn d).2.1 1 1
  rw [one_mul, residueAction_one (lowLattice_stable d)] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem column_of_split {j : ℕ} {p : PrimeIdeal D.F} (h : IsSplitIn (levelField d j) p)
    {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L (.inl p)) : d.column g = 0 := by
  have hk : g ∈ (residualField D d.lattice).fixingSubgroup := by
    rw [fixingSubgroup_residualField (lowLattice_isStable d)]
    exact fun y hy => scaled_antitone (by omega) (levelKernel_of_split h hg y hy)
  have e := (column_isLowColumn d).2.2 1 g hk
  rw [one_mul, column_one] at e
  exact e

theorem smul_residueAction (g : Gal(D.L/D.F)) (b : ZMod 2) (x : Residue D d.lattice 1) :
    residueAction D d.lattice 1 g (b • x) = b • residueAction D d.lattice 1 g x := by
  rcases zmod_two_cases b with rfl | rfl
  · rw [zero_smul_residue, zero_smul_residue]
    exact map_zero (residueHom (lowLattice_stable d) 1 g)
  · rw [one_smul, one_smul]

theorem extendedAction_one (m : Residue D d.lattice 1 × ZMod 2) : extendedAction d 1 m = m := by
  unfold extendedAction
  rw [residueAction_one (lowLattice_stable d), column_one, smul_zero, add_zero]

theorem extendedAction_mul (g h : Gal(D.L/D.F)) (m : Residue D d.lattice 1 × ZMod 2) :
    extendedAction d (g * h) m = extendedAction d g (extendedAction d h m) := by
  unfold extendedAction
  have hT := lowLattice_stable d
  refine Prod.ext ?_ rfl
  show residueAction D d.lattice 1 (g * h) m.1 + m.2 • d.column (g * h) =
    residueAction D d.lattice 1 g (residueAction D d.lattice 1 h m.1 + m.2 • d.column h) +
      m.2 • d.column g
  rw [residueAction_mul hT, (column_isLowColumn d).2.1, residueAction_add hT,
    smul_residueAction, smul_add]
  abel

theorem extendedAction_zero (g : Gal(D.L/D.F)) : extendedAction d g 0 = 0 := by
  unfold extendedAction
  refine Prod.ext ?_ rfl
  show residueAction D d.lattice 1 g 0 + (0 : ZMod 2) • d.column g = 0
  rw [zero_smul_residue, add_zero]
  exact map_zero (residueHom (lowLattice_stable d) 1 g)

theorem extendedAction_inertia (hS : IsEnlargedSet D (enlargedSet D)) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) (m : Residue D d.lattice 1 × ZMod 2) :
    extendedAction d g m = m := by
  have hT := lowLattice_isStable d
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hr : residueAction D d.lattice 1 g m.1 = m.1 :=
    (mem_residueKernel_iff hT.2 g).mp (fun y _ => by
      rw [D.unram q (fun h => hq (hS.1 h)) _ hP hl g hg, one_apply_eq_self, sub_self]
      exact zero_mem _) m.1
  unfold extendedAction
  rw [hr, column_inertia hS d hq hg, smul_zero, add_zero]

theorem extendedAction_of_split {j : ℕ} {p : PrimeIdeal D.F} (h : IsSplitIn (levelField d j) p)
    {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L (.inl p))
    (m : Residue D d.lattice 1 × ZMod 2) : extendedAction d g m = m := by
  unfold extendedAction
  rw [residueAction_eq_of_split h hg, column_of_split d h hg, smul_zero, add_zero]

theorem extended_two_torsion (m : Residue D d.lattice 1 × ZMod 2) : m + m = 0 :=
  Prod.ext (by rw [Prod.fst_add, Prod.fst_zero]; exact residue_add_self _)
    (by rw [Prod.snd_add, Prod.snd_zero]; exact (by decide : ∀ c : ZMod 2, c + c = 0) _)

theorem extended_fixed (hS : IsEnlargedSet D (enlargedSet D)) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) (Z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (hZ : IsLocallyConstant Z) (hc : ∀ g h, Z (g * h) = Z g + extendedAction d g (Z h)) :
    extendedAction d (selPhi D.L q) (Z (selTau D.L q)) = Z (selTau D.L q) := by
  have : Finite (Residue D d.lattice 1) := residue_finite (lowLattice_isStable d)
  exact crossed_fixed (M := Residue D d.lattice 1 × ZMod 2) q (odd_of_not_mem_enlargedSet hS hq)
    (extended_two_torsion d) (extendedAction d) (extendedAction_one d) (extendedAction_mul d)
    (extendedAction_zero d) (fun g hg m => extendedAction_inertia d hS hq hg m) Z hZ hc

theorem sectionExtended_spec (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData d (sectionData d)) {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D)
    {m : Residue D d.lattice 1 × ZMod 2} (hm : extendedAction d (selPhi D.L p) m = m) :
    IsLocallyConstant (sectionExtended d p m) ∧
      (∀ g h, sectionExtended d p m (g * h) = sectionExtended d p m g +
        extendedAction d g (sectionExtended d p m h)) ∧
      sectionExtended d p m (selTau D.L p) = m ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), sectionExtended d p m g = 0 :=
  hsec.2.2.1 p (odd_of_not_mem_enlargedSet hS hp) hp m hm

def extendedCocycle (c : SquareClass D.F) (θ : Gal(D.L/D.F) → Residue D d.lattice 2) :
    Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2 := fun g =>
  (halving (θ g - referenceCocycle d g) +
      (quadraticBit D.L c g - quadraticBit D.L (referenceClass d) g) • d.column g,
    quadraticBit D.L c g - quadraticBit D.L (referenceClass d) g)

def levelTwoOf (Y : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    Gal(D.L/D.F) → Residue D d.lattice 2 := fun g =>
  referenceCocycle d g + doubling 1 ((Y g).1 - (Y g).2 • d.column g)

variable {d}

theorem reference_spec {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives d 2 a)
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) :
    referenceCocycle d ∈ representatives d 2 (referenceClass d) ∧
      ∀ g, residueMap D d.lattice 2 1 (referenceCocycle d g) = d.column g :=
  Classical.epsilon_spec (p := fun q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2) =>
    q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g)
    ⟨(a, θ), hθ, hcol⟩

theorem levelTwoOf_extendedCocycle (c : SquareClass D.F)
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : ∀ g, reduction 1 (θ g) = d.column g)
    (hr : ∀ g, reduction 1 (referenceCocycle d g) = d.column g) :
    levelTwoOf d (extendedCocycle d c θ) = θ := by
  funext g
  simp only [levelTwoOf, extendedCocycle, add_sub_cancel_right]
  rw [doubling_halving (by rw [map_sub, hθ, hr, sub_self])]
  abel

theorem extendedCocycle_levelTwoOf (c : SquareClass D.F)
    {Y : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2}
    (hY : ∀ g, (Y g).2 = quadraticBit D.L c g - quadraticBit D.L (referenceClass d) g) :
    extendedCocycle d c (levelTwoOf d Y) = Y := by
  funext g
  simp only [extendedCocycle, levelTwoOf, add_sub_cancel_left, halving_doubling, ← hY,
    sub_add_cancel, Prod.mk.eta]

theorem levelTwo_defect (c : SquareClass D.F) {r : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hr : ∀ g h, r (g * h) = r g + twistedAction D d.lattice 2 (referenceClass d) g (r h))
    (hrc : ∀ g, reduction 1 (r g) = d.column g)
    (Y : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (hY : ∀ g, (Y g).2 = quadraticBit D.L c g - quadraticBit D.L (referenceClass d) g)
    (g h : Gal(D.L/D.F)) :
    (r (g * h) + doubling 1 ((Y (g * h)).1 - (Y (g * h)).2 • d.column (g * h))) -
      (r g + doubling 1 ((Y g).1 - (Y g).2 • d.column g)) -
      twistedAction D d.lattice 2 c g (r h + doubling 1 ((Y h).1 - (Y h).2 • d.column h)) =
    doubling 1 ((Y (g * h)).1 - (Y g).1 - (extendedAction d g (Y h)).1) := by
  have hT := lowLattice_stable d
  have hs := twistedAction_sub_twistedAction hT (referenceClass d) c g (r h)
  rw [hrc] at hs
  have hneg : quadraticBit D.L (referenceClass d) g - quadraticBit D.L c g = (Y g).2 := by
    rw [hY g, ← neg_sub, ZMod.neg_eq_self_mod_two]
  rw [hneg] at hs
  have hβ : (Y (g * h)).2 = (Y g).2 + (Y h).2 := by
    rw [hY, hY, hY, quadraticBit_mul, quadraticBit_mul]
    ring
  rw [twistedAction_add' hT, twistedAction_doubling hT, hr g h]
  have e : r g + twistedAction D d.lattice 2 (referenceClass d) g (r h) +
        doubling 1 ((Y (g * h)).1 - (Y (g * h)).2 • d.column (g * h)) -
      (r g + doubling 1 ((Y g).1 - (Y g).2 • d.column g)) -
      (twistedAction D d.lattice 2 c g (r h) +
        doubling 1 (residueAction D d.lattice 1 g ((Y h).1 - (Y h).2 • d.column h))) =
      (twistedAction D d.lattice 2 (referenceClass d) g (r h) -
        twistedAction D d.lattice 2 c g (r h)) +
      doubling 1 ((Y (g * h)).1 - (Y (g * h)).2 • d.column (g * h) -
        ((Y g).1 - (Y g).2 • d.column g) -
        residueAction D d.lattice 1 g ((Y h).1 - (Y h).2 • d.column h)) := by
    simp only [map_sub]
    abel
  rw [e, hs, ← map_add]
  congr 1
  have key := extended_identity (residueHom hT 1 g) (Y g).1 (Y h).1 (Y (g * h)).1 (d.column g)
    (d.column h) (d.column (g * h)) (Y g).2 (Y h).2 (Y (g * h)).2 hβ
    ((column_isLowColumn d).2.1 g h)
  simp only [residueHom_apply] at key
  rw [key]
  rfl

theorem extendedCocycle_crossed {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives d 2 a)
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) (g h : Gal(D.L/D.F)) :
    extendedCocycle d a θ (g * h) =
      extendedCocycle d a θ g + extendedAction d g (extendedCocycle d a θ h) := by
  obtain ⟨hr, hrc⟩ := reference_spec hθ hcol
  have hθ1 : ∀ g, reduction 1 (θ g) = d.column g := fun g => by
    rw [reduction_eq_residueMap, hcol]
  have hr1 : ∀ g, reduction 1 (referenceCocycle d g) = d.column g := fun g => by
    rw [reduction_eq_residueMap, hrc]
  have hdef := levelTwo_defect a hr.2.1 hr1 (extendedCocycle d a θ) (fun _ => rfl) g h
  have hL := congrFun (levelTwoOf_extendedCocycle (d := d) a hθ1 hr1)
  simp only [levelTwoOf] at hL
  rw [hL, hL, hL, hθ.2.1 g h, add_sub_cancel_left, sub_self] at hdef
  have h0 := doubling_injective 1 (hdef.symm.trans (map_zero _).symm)
  rw [sub_sub, sub_eq_zero] at h0
  refine Prod.ext h0 ?_
  show quadraticBit D.L a (g * h) - quadraticBit D.L (referenceClass d) (g * h) =
    (quadraticBit D.L a g - quadraticBit D.L (referenceClass d) g) +
      (quadraticBit D.L a h - quadraticBit D.L (referenceClass d) h)
  rw [quadraticBit_mul, quadraticBit_mul]
  ring

theorem levelTwoOf_crossed (c : SquareClass D.F)
    (hr : ∀ g h, referenceCocycle d (g * h) = referenceCocycle d g +
      twistedAction D d.lattice 2 (referenceClass d) g (referenceCocycle d h))
    (hrc : ∀ g, reduction 1 (referenceCocycle d g) = d.column g)
    {Y : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2}
    (hY : ∀ g, (Y g).2 = quadraticBit D.L c g - quadraticBit D.L (referenceClass d) g)
    (hc : ∀ g h, Y (g * h) = Y g + extendedAction d g (Y h)) (g h : Gal(D.L/D.F)) :
    levelTwoOf d Y (g * h) =
      levelTwoOf d Y g + twistedAction D d.lattice 2 c g (levelTwoOf d Y h) := by
  have hdef := levelTwo_defect c hr hrc Y hY g h
  have hz : (Y (g * h)).1 - (Y g).1 - (extendedAction d g (Y h)).1 = 0 := by
    rw [hc g h, Prod.fst_add]
    abel
  rw [hz, map_zero] at hdef
  rw [← sub_eq_zero, ← sub_sub]
  exact hdef

theorem isLocallyConstant_extendedCocycle (c : SquareClass D.F)
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2} (hθ : IsLocallyConstant θ)
    (hr : IsLocallyConstant (referenceCocycle d)) :
    IsLocallyConstant (extendedCocycle d c θ) := by
  have hb : IsLocallyConstant fun g =>
      quadraticBit D.L c g - quadraticBit D.L (referenceClass d) g :=
    (isLocallyConstant_quadraticBit c).sub (isLocallyConstant_quadraticBit _)
  have hcol := (column_isLowColumn d).1
  have h1 : IsLocallyConstant fun g => halving (θ g - referenceCocycle d g) :=
    (hθ.sub hr).comp halving
  exact (h1.add (hb.comp₂ hcol fun b x => b • x)).comp₂ hb fun x b => (x, b)

theorem isLocallyConstant_levelTwoOf {Y : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2}
    (hY : IsLocallyConstant Y) (hr : IsLocallyConstant (referenceCocycle d)) :
    IsLocallyConstant (levelTwoOf d Y) := by
  have hcol := (column_isLowColumn d).1
  have h1 := hY.comp Prod.fst
  have h2 := hY.comp Prod.snd
  exact hr.add (((h1.sub (h2.comp₂ hcol fun b x => b • x))).comp (doubling 1))

end B0198.Moment.Cube
