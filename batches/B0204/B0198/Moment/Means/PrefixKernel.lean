module

public import B0198.Moment.Means.ControlSections
public import B0198.Moment.Means.RowHomomorphism
public import B0198.Moment.Means.Stabilizers
public import B0198.Moment.Local.Conditions

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField

variable {D : Datum} {T : Set (Space D.n)}

theorem betaResidue_zero_left (hT : IsStableLattice D.ρ T) (t : Residue D T 1) :
    betaResidue D T 0 t = 0 := by
  have h := betaResidue_add_left hT 0 0 t
  rw [add_zero] at h
  simpa using h

theorem prefixPairing_zero_left (hT : IsStableLattice D.ρ T) {k : ℕ} (t : PrefixRing D T k) :
    prefixPairing D T 0 t = 0 := by
  unfold prefixPairing
  exact Finset.sum_eq_zero fun e _ => betaResidue_zero_left hT _

theorem prefixQuadratic_zero (hT : IsStableLattice D.ρ T) {k : ℕ} :
    prefixQuadratic D T (0 : PrefixRing D T k) = 0 := by
  unfold prefixQuadratic
  split_ifs
  · exact Finset.sum_eq_zero fun e _ => betaResidue_zero_left hT _
  · rfl

theorem prefixAction_of_trivial {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    {h : Gal(D.L/D.F)} (hη : ∀ i, η i h = 0) (hh : ∀ x, residueAction D T 1 h x = x)
    (t : PrefixRing D T k) : prefixAction D T η h t = t := by
  funext e
  unfold prefixAction
  have he : (e + fun i => η i h) = e := by
    funext i
    simp [hη]
  rw [he, hh]

theorem prefixAction_zero (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (g : Gal(D.L/D.F)) :
    prefixAction D T η g 0 = 0 := by
  funext e
  simp only [prefixAction, Pi.zero_apply]
  exact residueAction_zero hT 1 g

theorem prefixAction_mul_of_trivial (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    {h : Gal(D.L/D.F)} (hηh : ∀ i, η i h = 0) (hh : ∀ x, residueAction D T 1 h x = x)
    (g : Gal(D.L/D.F)) (t : PrefixRing D T k) :
    prefixAction D T η (g * h) t = prefixAction D T η g t := by
  funext e
  unfold prefixAction
  have he : (e + fun i => η i (g * h)) = e + fun i => η i g := by
    funext i
    simp [hη, hηh]
  rw [he, residueAction_mul hT, hh]

theorem extensionAction_of_trivial (d : LowDatum D) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    {h : Gal(D.L/D.F)} (hη : ∀ i, η i h = 0) (hh : h ∈ residueKernel (lowLattice_stable d))
    (hf : f h = 0) (x : B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)) :
    extensionAction d η f h x = x := by
  have hT := lowLattice_isStable d
  have ha := prefixAction_of_trivial (T := d.lattice) η hη
    ((mem_residueKernel_iff (lowLattice_stable d) h).mp hh)
  have h0 : x.2.2 • (0 : PrefixRing D d.lattice k) = 0 :=
    smul_zero (M := B0198.RamifiedCharacters.Binary) (A := PrefixRing D d.lattice k) _
  unfold extensionAction
  rw [hf, ha, prefixPairing_zero_left hT, prefixQuadratic_zero hT, mul_zero, add_zero, add_zero,
    h0]
  exact Prod.ext rfl (Prod.ext (add_zero _) rfl)

theorem homomorphism_one {G : Type*} [Group G] (η : G → ZMod 2)
    (hη : ∀ g h, η (g * h) = η g + η h) : η 1 = 0 := by
  have h := hη 1 1
  rw [one_mul] at h
  simpa using h

theorem prefixCocycle_one (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) : f 1 = 0 := by
  have h := hf 1 1
  rw [one_mul, prefixAction_of_trivial η (fun i => homomorphism_one (η i) (hη i))
    (residueAction_one (lowLattice_stable d) 1)] at h
  simpa using h

theorem extensionAction_mul_of_trivial (d : LowDatum D) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) {h : Gal(D.L/D.F)}
    (hηh : ∀ i, η i h = 0) (hh : h ∈ residueKernel (lowLattice_stable d)) (hfh : f h = 0)
    (g : Gal(D.L/D.F)) (x : B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)) :
    extensionAction d η f (g * h) x = extensionAction d η f g x := by
  have hs := lowLattice_stable d
  have hres := (mem_residueKernel_iff hs h).mp hh
  have hfg : f (g * h) = f g := by
    rw [hf, hfh, prefixAction_zero hs, add_zero]
  unfold extensionAction
  rw [hfg, prefixAction_mul_of_trivial hs η hη hηh hres]

theorem extensionAction_zero (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k) (g : Gal(D.L/D.F)) :
    extensionAction d η f g 0 = 0 := by
  have e := extensionAction_add d η f g 0 0
  rw [add_zero] at e
  simpa using e

theorem section_conj_eq_zero (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h))
    {Y : Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)}
    (hY : ∀ g h, Y (g * h) = Y g + extensionAction d η f g (Y h)) {h : Gal(D.L/D.F)}
    (hηh : ∀ i, η i h = 0) (hh : h ∈ residueKernel (lowLattice_stable d)) (hfh : f h = 0)
    (hYh : Y h = 0) (g : Gal(D.L/D.F)) : Y (g * h * g⁻¹) = 0 := by
  have hY1 : Y 1 = 0 := by
    have e := hY 1 1
    rw [one_mul, extensionAction_of_trivial d η f (fun i => homomorphism_one (η i) (hη i))
      (one_mem _) (prefixCocycle_one d η hη f hf)] at e
    simpa using e
  calc Y (g * h * g⁻¹) = Y (g * h) + extensionAction d η f (g * h) (Y g⁻¹) := hY _ _
    _ = Y g + extensionAction d η f g (Y g⁻¹) := by
        rw [hY g h, hYh, extensionAction_zero, add_zero,
          extensionAction_mul_of_trivial d η hη f hf hηh hh hfh]
    _ = Y (g * g⁻¹) := (hY _ _).symm
    _ = 0 := by rw [mul_inv_cancel, hY1]

def prefixKernel (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) :
    Subgroup Gal(D.L/D.F) where
  carrier := {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ i, η i g = 0) ∧ f g = 0}
  one_mem' := ⟨one_mem _, fun i => homomorphism_one (η i) (hη i), prefixCocycle_one d η hη f hf⟩
  mul_mem' := by
    rintro g h ⟨hg1, hg2, hg3⟩ ⟨hh1, hh2, hh3⟩
    refine ⟨mul_mem hg1 hh1, fun i => by rw [hη, hg2, hh2, add_zero], ?_⟩
    rw [hf, hg3, hh3, prefixAction_zero (lowLattice_stable d), add_zero]
  inv_mem' := by
    rintro g ⟨hg1, hg2, hg3⟩
    have hres : ∀ x, residueAction D d.lattice 1 g x = x := by
      rw [fixingSubgroup_residualField (lowLattice_isStable d)] at hg1
      exact (mem_residueKernel_iff (lowLattice_stable d) g).mp hg1
    refine ⟨inv_mem hg1, fun i => ?_, ?_⟩
    · have e := hη i g g⁻¹
      rw [mul_inv_cancel, homomorphism_one (η i) (hη i), hg2, zero_add] at e
      exact e.symm
    · have e := hf g g⁻¹
      rw [mul_inv_cancel, prefixCocycle_one d η hη f hf, hg3, zero_add,
        prefixAction_of_trivial η hg2 hres] at e
      exact e.symm

theorem isOpen_prefixKernel (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (hηl : ∀ i, IsLocallyConstant (η i))
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) (hfl : IsLocallyConstant f) :
    IsOpen (prefixKernel d η hη f hf : Set Gal(D.L/D.F)) := by
  have hres := fixingSubgroup_residualField (lowLattice_isStable d)
  have e : (prefixKernel d η hη f hf : Set Gal(D.L/D.F)) =
      (residueKernel (lowLattice_isStable d).2 : Set Gal(D.L/D.F)) ∩
        ((⋂ i, {g | η i g = 0}) ∩ {g | f g = 0}) := by
    ext g
    change g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ i, η i g = 0) ∧ f g = 0 ↔ _
    rw [hres]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
  rw [e]
  exact (isOpen_residueKernel (lowLattice_isStable d)).inter
    ((isOpen_iInter_of_finite fun i => (hηl i).isOpen_fiber 0).inter (hfl.isOpen_fiber 0))

theorem fixingSubgroup_prefixField (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (hηl : ∀ i, IsLocallyConstant (η i))
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) (hfl : IsLocallyConstant f) :
    (prefixField d η f).fixingSubgroup = prefixKernel d η hη f hf := by
  have : IsGalois D.F D.L := {}
  have hc : Subgroup.closure {g : Gal(D.L/D.F) | g ∈ (residualField D d.lattice).fixingSubgroup ∧
      (∀ i, η i g = 0) ∧ f g = 0} = prefixKernel d η hη f hf :=
    Subgroup.closure_eq (prefixKernel d η hη f hf)
  unfold prefixField
  rw [hc]
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨prefixKernel d η hη f hf,
    (prefixKernel d η hη f hf).isClosed_of_isOpen (isOpen_prefixKernel d η hη hηl f hf hfl)⟩

theorem extensionAction_of_mem_fixingSubgroup (d : LowDatum D) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hηl : ∀ i, IsLocallyConstant (η i)) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) (hfl : IsLocallyConstant f)
    {g : Gal(D.L/D.F)} (hg : g ∈ (prefixField d η f).fixingSubgroup)
    (x : B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)) :
    extensionAction d η f g x = x := by
  rw [fixingSubgroup_prefixField d η hη hηl f hf hfl] at hg
  have hg' : g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ i, η i g = 0) ∧ f g = 0 := hg
  obtain ⟨h1, h2, h3⟩ := hg'
  rw [fixingSubgroup_residualField (lowLattice_isStable d)] at h1
  exact extensionAction_of_trivial d η f h2 h1 h3 x

theorem mem_fixingSubgroup_of_le {K K' : IntermediateField D.F D.L} (h : K ≤ K')
    {g : Gal(D.L/D.F)} (hg : g ∈ K'.fixingSubgroup) : g ∈ K.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (h hx)

theorem sectionData_isSectionData (hsec : Local.SectionFamilies) (d : LowDatum D) :
    IsSectionData d (sectionData d) :=
  Classical.epsilon_spec (hsec D d)

theorem sectionScalar_mul (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (d : LowDatum D) {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) (g h : Gal(D.L/D.F)) :
    sectionScalar d p 1 (g * h) = sectionScalar d p 1 g + sectionScalar d p 1 h :=
  ((sectionData_isSectionData hsec d).2.2.2.2.1 p (odd_of_not_mem_enlargedSet hbig hp) hp 1
    rfl).2.1 g h

theorem isLocallyConstant_sectionScalar (hsec : Local.SectionFamilies)
    (hbig : Arith.IsEnlargedAll) (d : LowDatum D) {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) :
    IsLocallyConstant (sectionScalar d p 1) :=
  ((sectionData_isSectionData hsec d).2.2.2.2.1 p (odd_of_not_mem_enlargedSet hbig hp) hp 1
    rfl).1

theorem sectionScalar_inertia (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (d : LowDatum D) {p q : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) (hq : q ∉ enlargedSet D)
    (hqp : q ≠ p) {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    sectionScalar d p 1 g = 0 :=
  ((sectionData_isSectionData hsec d).2.2.2.2.1 p (odd_of_not_mem_enlargedSet hbig hp) hp 1
    rfl).2.2.2 q hq hqp g hg

theorem twistDifference_mul (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (d : LowDatum D) {p q : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) (hq : q ∉ enlargedSet D)
    (g h : Gal(D.L/D.F)) :
    twistDifference d p q (g * h) = twistDifference d p q g + twistDifference d p q h := by
  unfold twistDifference
  rw [sectionScalar_mul hsec hbig d hq, sectionScalar_mul hsec hbig d hp]
  ring

theorem isLocallyConstant_twistDifference (hsec : Local.SectionFamilies)
    (hbig : Arith.IsEnlargedAll) (d : LowDatum D) {p q : PrimeIdeal D.F} (hp : p ∉ enlargedSet D)
    (hq : q ∉ enlargedSet D) : IsLocallyConstant (twistDifference d p q) :=
  IsLocallyConstant.comp₂ (isLocallyConstant_sectionScalar hsec hbig d hq)
    (isLocallyConstant_sectionScalar hsec hbig d hp) fun a b => a - b

theorem twistDifference_inertia (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (d : LowDatum D) {p q r : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) (hq : q ∉ enlargedSet D)
    (hr : r ∉ enlargedSet D) (hrp : r ≠ p) (hrq : r ≠ q) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L r).inertia Gal(D.L/D.F)) : twistDifference d p q g = 0 := by
  unfold twistDifference
  rw [sectionScalar_inertia hsec hbig d hq hr hrq hg,
    sectionScalar_inertia hsec hbig d hp hr hrp hg, sub_zero]

theorem endpointSection_inertia (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (fr : CubeFrame D) {s : Residue D fr.d.lattice 1}
    {P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F} {E : Set Gal(D.L/D.F)}
    {f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k}
    (hf : PrefixProblem fr.d E P (fun i => twistDifference fr.d (P i).1 (P i).2) f)
    (hP : ∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D) {e₀ e : PrimeIdeal D.F}
    {Y : Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k)}
    {θ : Gal(D.L/D.F) → ZMod 2}
    (hY : IsEndpointSection fr s P f e₀ e θ Y) {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D)
    (hqP : ∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) (hq0 : q ≠ e₀) (hqe : q ≠ e)
    (Q : Ideal (𝓞 D.L)) (hQ : Q.IsPrime) (hl : Q.LiesOver q.asIdeal) {g : Gal(D.L/D.F)}
    (hg : g ∈ Q.inertia Gal(D.L/D.F)) : Y g = 0 := by
  obtain ⟨k, g', hg', rfl⟩ := inertia_conj_primeAbove (L := D.L) q Q hQ hl g hg
  refine section_conj_eq_zero fr.d _
    (fun i => twistDifference_mul hsec hbig fr.d (hP i).1 (hP i).2) f hf.2.1 hY.2.1
    (fun i => twistDifference_inertia hsec hbig fr.d (hP i).1 (hP i).2 hq (hqP i).1 (hqP i).2 hg')
    (inertia_le_residueKernel fr.d q (fun h => hq ((hbig D).1 h)) g' hg')
    (hf.2.2.2.2.1 q hq hqP g' hg') (hY.2.2.2.1 q hq hqP hq0 hqe g' hg') k

def prefixCompositum (fr : CubeFrame D) {ι : Type*}
    (P : ι → Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
    (f : ι → Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k) : IntermediateField D.F D.L :=
  ⨆ ν, prefixField fr.d (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν)

theorem extensionAction_compositum (hsec : Local.SectionFamilies) (hbig : Arith.IsEnlargedAll)
    (fr : CubeFrame D) {ι : Type*} {P : ι → Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F}
    {E : ι → Set Gal(D.L/D.F)} {f : ι → Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k}
    (hf : ∀ ν, PrefixProblem fr.d (E ν) (P ν)
      (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν))
    (hP : ∀ ν i, (P ν i).1 ∉ enlargedSet D ∧ (P ν i).2 ∉ enlargedSet D) (ν : ι) :
    ∀ g ∈ (prefixCompositum fr P f).fixingSubgroup, ∀ x,
      extensionAction fr.d (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν) g x = x :=
  fun _ hg x => extensionAction_of_mem_fixingSubgroup fr.d _
    (fun i => twistDifference_mul hsec hbig fr.d (hP ν i).1 (hP ν i).2)
    (fun i => isLocallyConstant_twistDifference hsec hbig fr.d (hP ν i).1 (hP ν i).2) (f ν)
    (hf ν).2.1 (hf ν).1
    (mem_fixingSubgroup_of_le (le_iSup (fun ν => prefixField fr.d
      (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν)) ν) hg) x

theorem rowCharacter_compositum_inertia (hsec : Local.SectionFamilies)
    (hbig : Arith.IsEnlargedAll) (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    {P : ι → Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F} {E : ι → Set Gal(D.L/D.F)}
    {f : ι → Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k}
    (hf : ∀ ν, PrefixProblem fr.d (E ν) (P ν)
      (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν))
    (hP : ∀ ν i, (P ν i).1 ∉ enlargedSet D ∧ (P ν i).2 ∉ enlargedSet D)
    {s : Residue D fr.d.lattice 1} {e₀ : ι → PrimeIdeal D.F} {e : PrimeIdeal D.F}
    {Y : ι → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k)}
    {θ : ι → Gal(D.L/D.F) → ZMod 2}
    (hY : ∀ ν, IsEndpointSection fr s (P ν) (f ν) (e₀ ν) e (θ ν) (Y ν))
    (t : Residue D fr.d.lattice 1) {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D)
    (hqP : ∀ ν i, q ≠ (P ν i).1 ∧ q ≠ (P ν i).2) (hq0 : ∀ ν, q ≠ e₀ ν) (hqe : q ≠ e)
    (Q : Ideal (𝓞 D.L)) (hQ : Q.IsPrime) (hl : Q.LiesOver q.asIdeal)
    {g : Gal(D.L/prefixCompositum fr P f)} (hg : g ∈ Q.inertia Gal(D.L/prefixCompositum fr P f)) :
    rowCharacter fr Y
      (fun ν => extensionAction fr.d (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν))
      (fun ν => (hY ν).2.1) (prefixCompositum fr P f)
      (extensionAction_compositum hsec hbig fr hf hP) t g = 1 :=
  rowCharacter_inertia fr Y _ _ _ _ t Q
    (fun _ hg' ν => endpointSection_inertia hsec hbig fr (hf ν) (hP ν) (hY ν) hq (hqP ν) (hq0 ν)
      hqe Q hQ hl hg') hg

theorem continuous_rowCharacter_compositum (hsec : Local.SectionFamilies)
    (hbig : Arith.IsEnlargedAll) (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    {P : ι → Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F} {E : ι → Set Gal(D.L/D.F)}
    {f : ι → Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k}
    (hf : ∀ ν, PrefixProblem fr.d (E ν) (P ν)
      (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν))
    (hP : ∀ ν i, (P ν i).1 ∉ enlargedSet D ∧ (P ν i).2 ∉ enlargedSet D)
    [FiniteDimensional D.F (prefixCompositum fr P f)]
    {s : Residue D fr.d.lattice 1} {e₀ : ι → PrimeIdeal D.F} {e : PrimeIdeal D.F}
    {Y : ι → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k)}
    {θ : ι → Gal(D.L/D.F) → ZMod 2}
    (hY : ∀ ν, IsEndpointSection fr s (P ν) (f ν) (e₀ ν) e (θ ν) (Y ν))
    (t : Residue D fr.d.lattice 1) :
    Continuous (rowCharacter fr Y
      (fun ν => extensionAction fr.d (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν))
      (fun ν => (hY ν).2.1) (prefixCompositum fr P f)
      (extensionAction_compositum hsec hbig fr hf hP) t) :=
  continuous_rowCharacter fr Y _ _ (fun ν => (hY ν).1) _ _ t

end B0198.Moment.Means
