module

public import B0198.Moment.Cube.ExtendedCocycles

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

theorem eq_zero_on_decomposition {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (q : PrimeIdeal F) (hq : (2 : 𝓞 F) ∉ q.asIdeal)
    {M : Type} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0)
    (e : decomposition L (.inl q) → M) (hlc : IsLocallyConstant e)
    (hadd : ∀ x y, e (x * y) = e x + e y)
    (hτ : ∀ h : selTau L q ∈ decomposition L (.inl q), e ⟨_, h⟩ = 0)
    (hφ : ∀ h : selPhi L q ∈ decomposition L (.inl q), e ⟨_, h⟩ = 0)
    (g : decomposition L (.inl q)) : e g = 0 := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨hτi, hτm⟩ := selTau_spec (L := L) q hq
  obtain ⟨hφF, hφd⟩ := selPhi_spec (L := L) q
  have hτd : selTau L q ∈ decomposition L (.inl q) := Ideal.inertia_le_stabilizer _ hτi
  have h1 : e 1 = 0 := by
    have e1 := hadd 1 1
    rw [one_mul] at e1
    exact add_eq_left.mp e1.symm
  let ψ : decomposition L (.inl q) →* Multiplicative M :=
    { toFun := fun x => Multiplicative.ofAdd (e x)
      map_one' := by
        show Multiplicative.ofAdd (e 1) = 1
        rw [h1]
        rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (e (x * y)) = _
        rw [hadd]
        rfl }
  have hψlc : IsLocallyConstant ψ := hlc.comp Multiplicative.ofAdd
  have h2' : ∀ z : Multiplicative M, z ^ (2 ^ 1 : ℕ) = 1 := fun z => by
    rw [pow_one, pow_two]
    show Multiplicative.ofAdd (Multiplicative.toAdd z + Multiplicative.toAdd z) = 1
    rw [h2]
    rfl
  obtain ⟨i, j, hij⟩ := (B0198.RamifiedCharacters.decomposition_image F L q (primeAbove L q)
    hq hP hl ⟨_, hτd⟩ ⟨_, hφd⟩ hτi hτm hφF 1 h2' ψ hψlc).2 g
  have hone : ψ g = 1 := by
    refine hij.trans ?_
    show Multiplicative.ofAdd (e ⟨_, hτd⟩) ^ i * Multiplicative.ofAdd (e ⟨_, hφd⟩) ^ j = 1
    rw [hτ hτd, hφ hφd, ofAdd_zero, one_pow, one_pow, mul_one]
  exact Multiplicative.ofAdd.injective (hone.trans ofAdd_zero.symm)

variable {D : Datum}

theorem reference_inertia (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    quadraticCharacter D.L (referenceClass d) g = 1 := by
  refine quadraticCharacter_inertia_of_even _ q (odd_of_not_mem_enlargedSet hS hq) ?_ hg
  by_contra h
  exact hq (hS.2.2 d ⟨fun h' => hq (hS.1 h'), h⟩)

theorem residueAction_two_of_split {d : LowDatum D} {j : ℕ} {p : PrimeIdeal D.F}
    (h : IsSplitIn (levelField d j) p) {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L (.inl p))
    (x : Residue D d.lattice 2) : residueAction D d.lattice 2 g x = x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  show residueAction D d.lattice 2 g (toResidue D d.lattice 2 y) = toResidue D d.lattice 2 y
  rw [residueAction_mk (lowLattice_stable d)]
  exact (toResidue_eq_of_sub_mem _ _
    (scaled_antitone (by omega) (levelKernel_of_split h hg y y.2))).symm

theorem halving_zero {T : Set (Space D.n)} : halving (0 : Residue D T 2) = 0 := by
  have h := halving_doubling (D := D) (T := T) 0
  rwa [map_zero] at h

def extendedHom (d : LowDatum D) (g : Gal(D.L/D.F)) :
    Residue D d.lattice 1 × ZMod 2 →+ Residue D d.lattice 1 × ZMod 2 :=
  AddMonoidHom.mk' (extendedAction d g) fun x y => by
    unfold extendedAction
    refine Prod.ext ?_ rfl
    show residueAction D d.lattice 1 g (x.1 + y.1) + (x.2 + y.2) • d.column g =
      residueAction D d.lattice 1 g x.1 + x.2 • d.column g +
        (residueAction D d.lattice 1 g y.1 + y.2 • d.column g)
    rw [residueAction_add (lowLattice_stable d), add_smul]
    abel

namespace CubeFrame

variable (fr : CubeFrame D)

def oldPartTwo (t : ActiveTuple fr.k D.F) (θ : Gal(D.L/D.F) → Residue D fr.d.lattice 2) :
    Gal(D.L/D.F) → Residue D fr.d.lattice 1 × ZMod 2 := fun g =>
  extendedCocycle fr.d (fr.twistAt t) θ g - ∑ Q, sectionExtended fr.d (fr.primeAt t Q)
    (extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q))) g

def transferExtended (t t' : ActiveTuple fr.k D.F)
    (θ : Gal(D.L/D.F) → Residue D fr.d.lattice 2) :
    Gal(D.L/D.F) → Residue D fr.d.lattice 1 × ZMod 2 := fun g =>
  fr.oldPartTwo t θ g + ∑ Q, sectionExtended fr.d (fr.primeAt t' Q)
    (extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q))) g

def transferTwo (t t' : ActiveTuple fr.k D.F) (θ : Gal(D.L/D.F) → Residue D fr.d.lattice 2) :
    Gal(D.L/D.F) → Residue D fr.d.lattice 2 :=
  levelTwoOf fr.d (fr.transferExtended t t' θ)

variable {fr}

theorem sectionExtended_eq_of_fixedTable {t t' : ActiveTuple fr.k D.F}
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q))
    (P : Position fr) {v : Place D.F}
    (hv : IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p)
    (m : Residue D fr.d.lattice 1 × ZMod 2) (g : decomposition D.L v) :
    sectionExtended fr.d (fr.primeAt t P) m g.1 = sectionExtended fr.d (fr.primeAt t' P) m g.1 := by
  rcases hv with ho | ⟨p, hp, rfl⟩
  · have h := congrFun (congrFun (congrFun
      (congrArg TableEntry.localExtended (htab P (.inr (.inr false)))) v) m) g
    simp only [CubeFrame.fixedPlaceTable, ho, true_or, ↓reduceIte] at h
    exact h
  · have hv : IsOld (enlargedSet D) (.inl p) ∨ ((.inl p : Place D.F) =
        .inl (fr.primeAt t (.inl ⟨p, hp⟩)) ∧ fr.primeAt t (.inl ⟨p, hp⟩) ∈ fr.inactive) :=
      Or.inr ⟨rfl, hp⟩
    have hv' : IsOld (enlargedSet D) (.inl p) ∨ ((.inl p : Place D.F) =
        .inl (fr.primeAt t' (.inl ⟨p, hp⟩)) ∧ fr.primeAt t' (.inl ⟨p, hp⟩) ∈ fr.inactive) :=
      Or.inr ⟨rfl, hp⟩
    have h := congrFun (congrFun (congrFun
      (congrArg TableEntry.localExtended (htab P (.inl ⟨p, hp⟩))) (.inl p)) m) g
    simp only [CubeFrame.fixedPlaceTable, hv, hv', ↓reduceIte] at h
    exact h

theorem isFull_iff_of_values (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    {θ θ' : Gal(D.L/D.F) → Residue D fr.d.lattice 2}
    (hval : ∀ P, θ (selTau D.L (fr.primeAt t P)) = θ' (selTau D.L (fr.primeAt t' P))) :
    IsFull fr.d 2 fr.X (fr.twistAt t) θ ↔ IsFull fr.d 2 fr.X (fr.twistAt t') θ' := by
  have hlab : ∀ P, inertiaLabel fr.d 2 θ (fr.primeAt t P) =
      inertiaLabel fr.d 2 θ' (fr.primeAt t' P) := by
    intro P
    unfold inertiaLabel
    rw [hval P]
  have hlarge : ∀ P, Real.exp (bOf fr.X ^ 8) < primeNorm (fr.primeAt t P) ↔
      Real.exp (bOf fr.X ^ 8) < primeNorm (fr.primeAt t' P) := by
    rintro (p | i | b)
    · exact Iff.rfl
    · exact ⟨fun _ => (ht'.1 i).2.1, fun _ => (ht.1 i).2.1⟩
    · cases b
      · exact ⟨fun _ => ht'.2.1.2.1, fun _ => ht.2.1.2.1⟩
      · exact ⟨fun _ => ht'.2.2.1.2.1, fun _ => ht.2.2.1.2.1⟩
  have hset : {m : Residue D fr.d.lattice 1 × ZMod 2 | ∃ p ∈ largePrimes D fr.X (fr.twistAt t),
      ∃ g : Gal(D.L/D.F), m = (residueAction D fr.d.lattice 1 g (inertiaLabel fr.d 2 θ p) +
        fr.d.column g, 1)} =
      {m : Residue D fr.d.lattice 1 × ZMod 2 | ∃ p ∈ largePrimes D fr.X (fr.twistAt t'),
      ∃ g : Gal(D.L/D.F), m = (residueAction D fr.d.lattice 1 g (inertiaLabel fr.d 2 θ' p) +
        fr.d.column g, 1)} := by
    ext m
    constructor
    · rintro ⟨p, ⟨hpo, hpl⟩, g, rfl⟩
      obtain ⟨P, rfl⟩ := (fr.mem_oddSupport_twistAt hS hsec ht p).mp hpo
      exact ⟨fr.primeAt t' P, ⟨(fr.mem_oddSupport_twistAt hS hsec ht' _).mpr ⟨P, rfl⟩,
        (hlarge P).mp hpl⟩, g, by rw [hlab P]⟩
    · rintro ⟨p, ⟨hpo, hpl⟩, g, rfl⟩
      obtain ⟨P, rfl⟩ := (fr.mem_oddSupport_twistAt hS hsec ht' p).mp hpo
      exact ⟨fr.primeAt t P, ⟨(fr.mem_oddSupport_twistAt hS hsec ht _).mpr ⟨P, rfl⟩,
        (hlarge P).mpr hpl⟩, g, by rw [hlab P]⟩
  unfold IsFull
  rw [hset]

section Facts

variable (hS : IsEnlargedSet D (enlargedSet D)) (hsec : IsSectionData fr.d (sectionData fr.d))
  {t t' : ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
  {θ : Gal(D.L/D.F) → Residue D fr.d.lattice 2}
  (hθ : θ ∈ representatives fr.d 2 (fr.twistAt t))
  (hcol : ∀ g, residueMap D fr.d.lattice 2 1 (θ g) = fr.d.column g)

include hθ hcol in
theorem extended_spec :
    IsLocallyConstant (extendedCocycle fr.d (fr.twistAt t) θ) ∧
      ∀ g h, extendedCocycle fr.d (fr.twistAt t) θ (g * h) =
        extendedCocycle fr.d (fr.twistAt t) θ g +
          extendedAction fr.d g (extendedCocycle fr.d (fr.twistAt t) θ h) :=
  ⟨isLocallyConstant_extendedCocycle _ hθ.1 (reference_spec hθ hcol).1.1,
    extendedCocycle_crossed hθ hcol⟩

include hS ht hθ hcol in
theorem extendedValue_fixed (Q : Position fr) :
    extendedAction fr.d (selPhi D.L (fr.primeAt t Q))
      (extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q))) =
      extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q)) :=
  extended_fixed fr.d hS (fr.primeAt_not_mem ht Q) _ (extended_spec hθ hcol).1
    (extended_spec hθ hcol).2

include hS ht hθ hcol in
theorem extendedValue_fixed'
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r)))
    (Q : Position fr) :
    extendedAction fr.d (selPhi D.L (fr.primeAt t' Q))
      (extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q))) =
      extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q)) := by
  rcases Q with p | r
  · exact extendedValue_fixed hS ht hθ hcol (.inl p)
  · exact extendedAction_of_split fr.d (hsplit' r) (selPhi_spec (L := D.L) _).2 _

include hS hsec ht hθ hcol in
theorem oldPartTwo_spec : IsLocallyConstant (fr.oldPartTwo t θ) ∧ ∀ g h,
    fr.oldPartTwo t θ (g * h) =
      fr.oldPartTwo t θ g + extendedAction fr.d g (fr.oldPartTwo t θ h) := by
  have spec := fun Q => sectionExtended_spec fr.d hS hsec (fr.primeAt_not_mem ht Q)
    (extendedValue_fixed hS ht hθ hcol Q)
  obtain ⟨hlc, hc⟩ := extended_spec hθ hcol
  refine ⟨hlc.sub (isLocallyConstant_finset_sum _ _ fun Q _ => (spec Q).1), fun g h => ?_⟩
  have e : ∀ x, extendedAction fr.d g x = extendedHom fr.d g x := fun x => rfl
  simp only [CubeFrame.oldPartTwo]
  rw [hc g h, Finset.sum_congr rfl fun Q _ => (spec Q).2.1 g h, Finset.sum_add_distrib]
  simp only [e, map_sub, map_sum]
  abel

include hS hsec ht hθ hcol in
theorem oldPartTwo_inertia {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) : fr.oldPartTwo t θ g = 0 := by
  have hT := lowLattice_isStable fr.d
  have spec := fun Q => sectionExtended_spec fr.d hS hsec (fr.primeAt_not_mem ht Q)
    (extendedValue_fixed hS ht hθ hcol Q)
  have hqS : q ∉ D.S := fun h => hq (hS.1 h)
  have hodd := odd_of_not_mem_enlargedSet hS hq
  obtain ⟨hlc, hc⟩ := oldPartTwo_spec hS hsec ht hθ hcol
  by_cases hex : ∃ P, fr.primeAt t P = q
  · obtain ⟨P, rfl⟩ := hex
    have : Finite (Residue D fr.d.lattice 1) := residue_finite hT
    have hin := (selTau_spec (L := D.L) _ hodd).1
    refine eq_zero_on_inertia (M := Residue D fr.d.lattice 1 × ZMod 2) _ hodd
      (extended_two_torsion fr.d) _ hlc
      (fun g h hg _ => by rw [hc, extendedAction_inertia fr.d hS hq hg]) ?_ hg
    simp only [CubeFrame.oldPartTwo]
    rw [Finset.sum_eq_single P (fun Q _ hQ => (spec Q).2.2.2 _ hq
      (fun e => hQ (ht.2.2.2.1 e).symm) _ hin) (fun h => absurd (Finset.mem_univ P) h),
      (spec P).2.2.1, sub_self]
  · simp only [not_exists] at hex
    have hχ : quadraticCharacter D.L (fr.twistAt t) g = 1 :=
      fr.quadraticCharacter_twistAt_inertia hS hsec t ht q hq (fun h => hex (.inl ⟨q, h⟩) rfl)
        (fun i h => hex (.inr (.inl i)) h.symm) (fun h => hex (.inr (.inr false)) h.symm)
        (fun h => hex (.inr (.inr true)) h.symm) hg
    have hχr := reference_inertia hS fr.d hq hg
    have hθg : θ g = 0 := representative_inertia_eq_zero fr.d 2 _ hθ q hqS hg hχ
    have hrg : referenceCocycle fr.d g = 0 :=
      representative_inertia_eq_zero fr.d 2 _ (reference_spec hθ hcol).1 q hqS hg hχr
    have hb1 : quadraticBit D.L (fr.twistAt t) g = 0 := (quadraticBit_eq_zero_iff _ _).mpr hχ
    have hb2 : quadraticBit D.L (referenceClass fr.d) g = 0 :=
      (quadraticBit_eq_zero_iff _ _).mpr hχr
    have hZ : extendedCocycle fr.d (fr.twistAt t) θ g = 0 := by
      simp only [extendedCocycle, hθg, hrg, hb1, hb2, sub_self, column_inertia hS fr.d hq hg,
        smul_zero, add_zero, halving_zero, Prod.mk_zero_zero]
    simp only [CubeFrame.oldPartTwo]
    rw [hZ, Finset.sum_eq_zero fun Q _ => (spec Q).2.2.2 q hq (fun h => hex Q h.symm) g hg,
      sub_self]

include hS hsec ht hθ hcol in
theorem isOldCocycle_oldPartTwo : IsOldCocycle fr.d (fr.oldPartTwo t θ) :=
  ⟨(oldPartTwo_spec hS hsec ht hθ hcol).1, (oldPartTwo_spec hS hsec ht hθ hcol).2,
    fun _ hq _ hg => oldPartTwo_inertia hS hsec ht hθ hcol hq hg⟩

include hS hsec ht ht' hθ hcol in
theorem transferExtended_tau
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r)))
    (P : Position fr) :
    fr.transferExtended t t' θ (selTau D.L (fr.primeAt t' P)) =
      extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t P)) := by
  have hq := fr.primeAt_not_mem ht' P
  have hin := (selTau_spec (L := D.L) _ (odd_of_not_mem_enlargedSet hS hq)).1
  have spec' := fun Q => sectionExtended_spec fr.d hS hsec (fr.primeAt_not_mem ht' Q)
    (extendedValue_fixed' hS ht hθ hcol hsplit' Q)
  simp only [CubeFrame.transferExtended]
  rw [oldPartTwo_inertia hS hsec ht hθ hcol hq hin, zero_add, Finset.sum_eq_single P
    (fun Q _ hQ => (spec' Q).2.2.2 _ hq (fun e => hQ (ht'.2.2.2.1 e).symm) _ hin)
    (fun h => absurd (Finset.mem_univ P) h), (spec' P).2.2.1]

include hS hsec ht hθ hcol in
theorem transferExtended_phi
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q)) (P : Position fr) :
    fr.transferExtended t t' θ (selPhi D.L (fr.primeAt t' P)) =
      extendedCocycle fr.d (fr.twistAt t) θ (selPhi D.L (fr.primeAt t P)) := by
  have hold := congrFun (congrArg TableEntry.old (htab P P)) (fr.oldPartTwo t θ)
  simp only [CubeFrame.fixedPlaceTable, isOldCocycle_oldPartTwo hS hsec ht hθ hcol,
    ↓reduceIte] at hold
  have hext : ∀ Q m, sectionExtended fr.d (fr.primeAt t' Q) m (selPhi D.L (fr.primeAt t' P)) =
      sectionExtended fr.d (fr.primeAt t Q) m (selPhi D.L (fr.primeAt t P)) := fun Q m => by
    have h := congrArg Prod.fst (congrFun (congrArg TableEntry.extended (htab Q P)) m)
    simp only [CubeFrame.fixedPlaceTable] at h
    exact h.symm
  simp only [CubeFrame.transferExtended]
  rw [← hold, Finset.sum_congr rfl fun Q _ => hext Q _]
  simp only [CubeFrame.oldPartTwo, sub_add_cancel]

include hS hsec ht in
theorem extendedValue_snd (Q : Position fr) :
    (extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q))).2 = 1 := by
  have hq := fr.primeAt_not_mem ht Q
  have hin := (selTau_spec (L := D.L) _ (odd_of_not_mem_enlargedSet hS hq)).1
  show quadraticBit D.L (fr.twistAt t) _ - quadraticBit D.L (referenceClass fr.d) _ = 1
  rw [(quadraticBit_eq_zero_iff _ _).mpr (reference_inertia hS fr.d hq hin), sub_zero]
  exact fr.quadraticBit_twistAt_primeAt hS hsec ht Q

include hS hsec ht ht' in
theorem transferExtended_snd
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q)) (g : Gal(D.L/D.F)) :
    (fr.transferExtended t t' θ g).2 =
      quadraticBit D.L (fr.twistAt t') g - quadraticBit D.L (referenceClass fr.d) g := by
  have hsc : ∀ Q (m : Residue D fr.d.lattice 1 × ZMod 2),
      (sectionExtended fr.d (fr.primeAt t' Q) m g).2 -
        (sectionExtended fr.d (fr.primeAt t Q) m g).2 =
        m.2 * (sectionScalar fr.d (fr.primeAt t' Q) 1 g -
          sectionScalar fr.d (fr.primeAt t Q) 1 g) := fun Q m => by
    have h := congrFun (congrFun (congrArg TableEntry.oldScalar (htab Q Q)) m) g
    simp only [CubeFrame.fixedPlaceTable] at h
    linear_combination -h
  have hfst : (fr.transferExtended t t' θ g).2 = (extendedCocycle fr.d (fr.twistAt t) θ g).2 +
      ∑ Q, ((sectionExtended fr.d (fr.primeAt t' Q)
        (extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q))) g).2 -
        (sectionExtended fr.d (fr.primeAt t Q)
          (extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q))) g).2) := by
    simp only [CubeFrame.transferExtended, CubeFrame.oldPartTwo, Prod.snd_add, Prod.snd_sub,
      Prod.snd_sum, Finset.sum_sub_distrib]
    ring
  have hsum : ∑ Q, ((sectionExtended fr.d (fr.primeAt t' Q)
        (extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q))) g).2 -
        (sectionExtended fr.d (fr.primeAt t Q)
          (extendedCocycle fr.d (fr.twistAt t) θ (selTau D.L (fr.primeAt t Q))) g).2) =
      ∑ Q, (sectionScalar fr.d (fr.primeAt t' Q) 1 g - sectionScalar fr.d (fr.primeAt t Q) 1 g) :=
    Finset.sum_congr rfl fun Q _ => by
      rw [hsc Q, extendedValue_snd hS hsec ht (θ := θ) Q, one_mul]
  rw [hfst, hsum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [CubeFrame.primeAt, sub_self, Finset.sum_const_zero, zero_add, extendedCocycle]
  rw [fr.twistAt_spec hS hsec t ht g, fr.twistAt_spec hS hsec t' ht' g, Finset.sum_sub_distrib]
  ring

include hS hsec ht ht' hθ hcol in
theorem transferExtended_spec
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r))) :
    IsLocallyConstant (fr.transferExtended t t' θ) ∧ ∀ g h,
      fr.transferExtended t t' θ (g * h) =
        fr.transferExtended t t' θ g + extendedAction fr.d g (fr.transferExtended t t' θ h) := by
  have spec' := fun Q => sectionExtended_spec fr.d hS hsec (fr.primeAt_not_mem ht' Q)
    (extendedValue_fixed' hS ht hθ hcol hsplit' Q)
  obtain ⟨hlc0, hc0⟩ := oldPartTwo_spec hS hsec ht hθ hcol
  refine ⟨hlc0.add (isLocallyConstant_finset_sum _ _ fun Q _ => (spec' Q).1), fun g h => ?_⟩
  have e : ∀ x, extendedAction fr.d g x = extendedHom fr.d g x := fun x => rfl
  simp only [CubeFrame.transferExtended]
  rw [hc0 g h, Finset.sum_congr rfl fun Q _ => (spec' Q).2.1 g h, Finset.sum_add_distrib]
  simp only [e, map_add, map_sum]
  abel

include hS hsec ht ht' hθ hcol in
theorem transferExtended_inertia
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r)))
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hne : ∀ Q, fr.primeAt t' Q ≠ q)
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    fr.transferExtended t t' θ g = 0 := by
  have spec' := fun Q => sectionExtended_spec fr.d hS hsec (fr.primeAt_not_mem ht' Q)
    (extendedValue_fixed' hS ht hθ hcol hsplit' Q)
  simp only [CubeFrame.transferExtended]
  rw [oldPartTwo_inertia hS hsec ht hθ hcol hq hg, zero_add]
  exact Finset.sum_eq_zero fun Q _ => (spec' Q).2.2.2 q hq (fun h => hne Q h.symm) _ hg

theorem transferExtended_local
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q)) {v : Place D.F}
    (hv : IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) (g : decomposition D.L v) :
    fr.transferExtended t t' θ g.1 = extendedCocycle fr.d (fr.twistAt t) θ g.1 := by
  simp only [CubeFrame.transferExtended, CubeFrame.oldPartTwo]
  rw [Finset.sum_congr rfl fun Q _ => sectionExtended_eq_of_fixedTable htab Q hv _ g]
  abel

include hS hsec ht ht' hθ hcol in
theorem transferTwo_tau
    (hsplit' : ∀ r, IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' (.inr r)))
    (P : Position fr) :
    fr.transferTwo t t' θ (selTau D.L (fr.primeAt t' P)) = θ (selTau D.L (fr.primeAt t P)) := by
  obtain ⟨hr, hrc⟩ := reference_spec hθ hcol
  have hr1 : ∀ g, reduction 1 (referenceCocycle fr.d g) = fr.d.column g := fun g => by
    rw [reduction_eq_residueMap, hrc]
  have hθ1 : ∀ g, reduction 1 (θ g) = fr.d.column g := fun g => by
    rw [reduction_eq_residueMap, hcol]
  have hθL := congrFun (levelTwoOf_extendedCocycle (fr.twistAt t) hθ1 hr1)
    (selTau D.L (fr.primeAt t P))
  have hq := fr.primeAt_not_mem ht P
  have hq' := fr.primeAt_not_mem ht' P
  have hin := (selTau_spec (L := D.L) _ (odd_of_not_mem_enlargedSet hS hq)).1
  have hin' := (selTau_spec (L := D.L) _ (odd_of_not_mem_enlargedSet hS hq')).1
  have hr0 : referenceCocycle fr.d (selTau D.L (fr.primeAt t P)) = 0 :=
    representative_inertia_eq_zero fr.d 2 _ hr _ (fun h => hq (hS.1 h)) hin
      (reference_inertia hS fr.d hq hin)
  have hr0' : referenceCocycle fr.d (selTau D.L (fr.primeAt t' P)) = 0 :=
    representative_inertia_eq_zero fr.d 2 _ hr _ (fun h => hq' (hS.1 h)) hin'
      (reference_inertia hS fr.d hq' hin')
  rw [← hθL]
  simp only [CubeFrame.transferTwo, levelTwoOf]
  rw [transferExtended_tau hS hsec ht ht' hθ hcol hsplit' P, hr0, hr0',
    column_inertia hS fr.d hq hin, column_inertia hS fr.d hq' hin']

include hS hsec ht hθ hcol in
theorem transferTwo_phi
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q)) (P : Position fr)
    (hPs : IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t P))
    (hPs' : IsSplitIn (levelField fr.d (fr.k + 1)) (fr.primeAt t' P)) :
    fr.transferTwo t t' θ (selPhi D.L (fr.primeAt t' P)) = θ (selPhi D.L (fr.primeAt t P)) := by
  obtain ⟨hr, hrc⟩ := reference_spec hθ hcol
  have hr1 : ∀ g, reduction 1 (referenceCocycle fr.d g) = fr.d.column g := fun g => by
    rw [reduction_eq_residueMap, hrc]
  have hθ1 : ∀ g, reduction 1 (θ g) = fr.d.column g := fun g => by
    rw [reduction_eq_residueMap, hcol]
  have hθL := congrFun (levelTwoOf_extendedCocycle (fr.twistAt t) hθ1 hr1)
    (selPhi D.L (fr.primeAt t P))
  have href : referenceCocycle fr.d (selPhi D.L (fr.primeAt t' P)) =
      referenceCocycle fr.d (selPhi D.L (fr.primeAt t P)) := by
    have h := congrArg Prod.fst (congrArg TableEntry.reference (htab P P))
    simp only [CubeFrame.fixedPlaceTable] at h
    exact h.symm
  rw [← hθL]
  simp only [CubeFrame.transferTwo, levelTwoOf]
  rw [transferExtended_phi hS hsec ht hθ hcol htab P, href,
    column_of_split fr.d hPs (selPhi_spec (L := D.L) _).2,
    column_of_split fr.d hPs' (selPhi_spec (L := D.L) _).2]

end Facts

end CubeFrame

end B0198.Moment.Cube
