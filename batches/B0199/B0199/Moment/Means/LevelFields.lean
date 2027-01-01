module

public import B0199.Moment.Means.ResidualKernel
public import B0199.Moment.Means.LocalCount
public import B0199.Moment.Means.PairedCup
public import B0199.Moment.Arith.EnlargedConditions
public import B0198.RamifiedCharacters.Core.ReferenceFields

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology Filter

variable {D : Datum}

theorem fixedField_open_normal (N : Subgroup Gal(D.L/D.F)) (ho : IsOpen (N : Set Gal(D.L/D.F)))
    (hn : N.Normal) :
    (IntermediateField.fixedField N).fixingSubgroup = N ∧
      FiniteDimensional D.F (IntermediateField.fixedField N) ∧
      IsGalois D.F (IntermediateField.fixedField N) := by
  have : IsGalois D.F D.L := {}
  have he : (IntermediateField.fixedField N).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, N.isClosed_of_isOpen ho⟩
  refine ⟨he, (InfiniteGalois.isOpen_iff_finite _).mp (by rw [he]; exact ho), ?_⟩
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  rw [he]
  exact hn

theorem fixes_root (hζ : Main.ZetaSpec) {g : Gal(D.L/D.F)} (hg : g (zetaL D : D.L) = zetaL D)
    {x : D.L} (hx : x ^ D.p = 1) : g x = x := by
  obtain ⟨i, -, rfl⟩ := (IsPrimitiveRoot.coe_units_iff.mpr (hζ D)).eq_pow_of_pow_eq_one hx
  rw [map_pow, hg]

theorem residualKernel_normal (hζ : Main.ZetaSpec) (T : Set (SpaceP D.p D.n)) :
    (residualKernel T).Normal := by
  constructor
  rintro n ⟨h1, h2⟩ g
  refine ⟨fun x => ?_, ?_⟩
  · rw [residueAct_mul, residueAct_mul, h1, ← residueAct_mul, mul_inv_cancel, residueAct_one]
  · have hz : (g⁻¹ (zetaL D : D.L)) ^ D.p = 1 := by rw [← map_pow, zetaL_pow D (hζ D), map_one]
    show g (n (g⁻¹ (zetaL D : D.L))) = zetaL D
    rw [fixes_root hζ h2 hz, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem residualField_eq (T : Set (SpaceP D.p D.n)) :
    residualField D T = IntermediateField.fixedField (residualKernel T) := by
  show IntermediateField.fixedField (Subgroup.closure (residualKernel T : Set Gal(D.L/D.F))) = _
  rw [Subgroup.closure_eq]

theorem residualField_spec (hlat : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    {T : Set (SpaceP D.p D.n)} (hT : T ∈ lowLattices D) :
    (residualField D T).fixingSubgroup = residualKernel T ∧
      FiniteDimensional D.F (residualField D T) ∧ IsGalois D.F (residualField D T) := by
  rw [residualField_eq]
  exact fixedField_open_normal _ (residualKernel_isOpen hlat T hT) (residualKernel_normal hζ T)

theorem roots_mem_residualField (hζ : Main.ZetaSpec) (T : Set (SpaceP D.p D.n)) {x : D.L}
    (hx : x ^ D.p = 1) : x ∈ residualField D T := by
  rw [residualField_eq]
  exact (IntermediateField.mem_fixedField_iff _ x).2 fun g hg => fixes_root hζ hg.2 hx

theorem inertia_le_residualField (hζ : Main.ZetaSpec) (hbig : Arith.EnlargedSetSpec)
    (T : Set (SpaceP D.p D.n)) {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) :
    (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ (residualField D T).fixingSubgroup := by
  intro g hg
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  exact inertia_le_fixingSubgroup hζ T q (fun h => hq ((hbig D).1 h))
    (fun h => hq ((hbig D).2.1 q h)) _ hP hl g hg

theorem eventually_residueAct_fixed {T : Set (SpaceP D.p D.n)}
    (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) :
    ∀ᶠ g in 𝓝 (1 : Gal(D.L/D.F)), ∀ x : Residue D T k, residueAct D T k g x = x := by
  have := residue_finite_of D T hT k
  have ho : IsOpen (⋂ x : Residue D T k, {g : Gal(D.L/D.F) | residueAct D T k g x = x}) :=
    isOpen_iInter_of_finite fun x => (residueAct_locallyConstant_of D T hT k x).isOpen_fiber x
  filter_upwards [ho.mem_nhds (Set.mem_iInter.2 fun x => residueAct_one D T k x)] with g hg
  exact Set.mem_iInter.1 hg

theorem exists_fixing_unit_roots_p (K : IntermediateField D.F D.L)
    [FiniteDimensional D.F K] (S' : Finset (PrimeIdeal D.F))
    (hμ : ∀ x : D.L, x ^ D.p = 1 → x ∈ K) :
    ∃ E : IntermediateField D.F D.L, FiniteDimensional D.F E ∧ K ≤ E ∧
      ∀ g ∈ E.fixingSubgroup, ∀ y : D.L, y ^ D.p ∈ K → IsSUnitOver S' (y ^ D.p) → g y = y := by
  have : NumberField K := NumberField.of_module_finite D.F K
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have hp := (Fact.out : D.p.Prime).pos
  let T := (B0198.Moment.primesAbove_finite K S').toFinset
  have : Finite (B0198.RamifiedCharacters.powerClasses K D.p T) :=
    (B0198.RamifiedCharacters.power_class_bound K D.p hp T T le_rfl).1
  choose x hx using fun c : B0198.RamifiedCharacters.powerClasses K D.p T => c.2
  choose r hr using fun c : B0198.RamifiedCharacters.powerClasses K D.p T =>
    IsAlgClosed.exists_pow_nat_eq (((x c : Kˣ) : K) : D.L) hp
  have : Finite (Set.range r) := (Set.finite_range r).to_subtype
  have : FiniteDimensional D.F (IntermediateField.adjoin D.F (Set.range r)) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  refine ⟨K ⊔ IntermediateField.adjoin D.F (Set.range r), inferInstance, le_sup_left, ?_⟩
  intro g hg y hy hU
  have hfix : ∀ z ∈ K ⊔ IntermediateField.adjoin D.F (Set.range r), g z = z := fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg z hz
  have hy0 : (⟨y ^ D.p, hy⟩ : K) ≠ 0 := fun h => hU.1 (congrArg Subtype.val h)
  let u : Kˣ := Units.mk0 ⟨y ^ D.p, hy⟩ hy0
  have hord : ∀ P : PrimeIdeal K, P ∉ T → (D.p : ℤ) ∣ ord P u := by
    intro P hP
    rw [B0198.Moment.ord_eq_zero_of_isSUnitOver K S' u hU P
      (fun h => hP ((B0198.Moment.primesAbove_finite K S').mem_toFinset.2 h))]
    exact dvd_zero _
  let c : B0198.RamifiedCharacters.powerClasses K D.p T := ⟨QuotientGroup.mk u, u, rfl, hord⟩
  obtain ⟨t, ht⟩ := QuotientGroup.eq.1 (hx c).1
  have hval : (u : K) = (x c : K) * ((t : Kˣ) : K) ^ D.p := by
    have h := congrArg (fun w : Kˣ => (w : K)) ht
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul] at h
    rw [h, ← mul_assoc, Units.mul_inv, one_mul]
  have hyp : y ^ D.p = (r c * (((t : Kˣ) : K) : D.L)) ^ D.p := by
    have h := congrArg (fun w : K => (w : D.L)) hval
    simp only [IntermediateField.coe_mul, IntermediateField.coe_pow] at h
    rw [mul_pow, hr c]
    exact h
  have hgr : g (r c) = r c :=
    hfix _ (le_sup_right (a := K) (IntermediateField.subset_adjoin D.F _ ⟨c, rfl⟩))
  have hgt : g (((t : Kˣ) : K) : D.L) = ((t : Kˣ) : K) := hfix _ (le_sup_left (b :=
    IntermediateField.adjoin D.F (Set.range r)) (t : K).2)
  have hb0 : r c * (((t : Kˣ) : K) : D.L) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne'] at hyp
    exact hU.1 hyp
  set ω := y / (r c * (((t : Kˣ) : K) : D.L))
  have hω : ω ^ D.p = 1 := by rw [div_pow, hyp, div_self (pow_ne_zero _ hb0)]
  have hgω : g ω = ω := hfix _ (le_sup_left (b := IntermediateField.adjoin D.F (Set.range r))
    (hμ ω hω))
  have hy' : y = ω * (r c * (((t : Kˣ) : K) : D.L)) := by
    rw [div_mul_cancel₀ _ hb0]
  rw [hy', map_mul, map_mul, hgω, hgr, hgt]

theorem fixingSubgroup_anti {K E : IntermediateField D.F D.L} (h : K ≤ E) :
    E.fixingSubgroup ≤ K.fixingSubgroup := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ g).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg x (h hx)

theorem isOpen_fixingSubgroup_of_finite (E : IntermediateField D.F D.L)
    [FiniteDimensional D.F E] : IsOpen (E.fixingSubgroup : Set Gal(D.L/D.F)) := by
  have : IsGalois D.F D.L := {}
  exact (InfiniteGalois.isOpen_iff_finite E).2 inferInstance

theorem isSIntegral_map (S' : Finset (PrimeIdeal D.F)) (σ : Gal(D.L/D.F)) {x : D.L}
    (hx : IsSIntegral S' x) : IsSIntegral S' (σ x) := by
  obtain ⟨s, hs0, hsS, hint⟩ := hx
  refine ⟨s, hs0, hsS, ?_⟩
  have h := hint.map (σ.toAlgHom.restrictScalars ℤ)
  simp only [AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom, map_mul, AlgEquiv.commutes] at h
  exact h

theorem isSUnitOver_map (S' : Finset (PrimeIdeal D.F)) (σ : Gal(D.L/D.F)) {x : D.L}
    (hx : IsSUnitOver S' x) : IsSUnitOver S' (σ x) := by
  obtain ⟨h0, h1, h2⟩ := hx
  refine ⟨(map_ne_zero σ).2 h0, isSIntegral_map S' σ h1, ?_⟩
  rw [← map_inv₀]
  exact isSIntegral_map S' σ h2

theorem galois_map_mem {K : IntermediateField D.F D.L} (hK : IsGalois D.F K) (σ : Gal(D.L/D.F))
    {x : D.L} (hx : x ∈ K) : σ x ∈ K := by
  have : IsGalois D.F D.L := {}
  have hn : K.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois K).mpr hK
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  refine (IntermediateField.mem_fixedField_iff _ _).2 fun h hh => ?_
  have h1 : σ⁻¹ * h * σ ∈ K.fixingSubgroup := by
    have := hn.conj_mem h hh σ⁻¹
    rwa [inv_inv] at this
  have h2 : (σ⁻¹ * h * σ) x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 x hx
  calc h (σ x) = σ ((σ⁻¹ * h * σ) x) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ, mul_inv_cancel,
          AlgEquiv.one_apply]
    _ = σ x := by rw [h2]

theorem twistedAct_one_apply (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    (x : Residue D T k) : twistedAct D T k χ 1 x = x := by
  rw [twistedAct_eq, map_one, toAdd_one, ZMod.val_zero, pow_zero, one_apply_eq_self,
    residueAct_one]

theorem twistedAct_trivial (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    {g : Gal(D.L/D.F)} (hχ : χ.1 g = 1) (hρ : ∀ x : Residue D T k, residueAct D T k g x = x)
    (x : Residue D T k) : twistedAct D T k χ g x = x := by
  rw [twistedAct_eq, hχ, toAdd_one, ZMod.val_zero, pow_zero, one_apply_eq_self, hρ]

theorem refCocycle_mem (d : LowDatum D) :
    refCocycle d ∈ representatives D d.lattice 2 (refChar d) :=
  (Classical.choose_spec (Classical.choose_spec d.2)).1

theorem refCocycle_one (d : LowDatum D) : refCocycle d 1 = 0 := by
  have h := (refCocycle_mem d).2.1 1 1
  rw [mul_one, twistedAct_one_apply] at h
  exact left_eq_add.1 h

section Reference

variable (d : LowDatum D)

def referenceKernel : Subgroup Gal(D.L/D.F) where
  carrier := {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧
    (∀ x : Residue D d.lattice 2, residueAct D d.lattice 2 g x = x) ∧
    (refChar d).1 g = 1 ∧ refCocycle d g = 0 ∧
    ∀ y : D.L, y ^ D.p ∈ residualField D d.lattice →
      IsSUnitOver (enlargedSet D) (y ^ D.p) → g y = y}
  one_mem' := ⟨one_mem _, fun x => residueAct_one _ _ 2 x, map_one _, refCocycle_one d,
    fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4, ha5⟩ ⟨hb1, hb2, hb3, hb4, hb5⟩
    refine ⟨mul_mem ha1 hb1, fun x => by rw [residueAct_mul, hb2, ha2], by
      rw [map_mul, ha3, hb3, one_mul], by rw [(refCocycle_mem d).2.1, ha4, hb4, map_zero,
      add_zero], fun y hy hU => ?_⟩
    show a (b y) = y
    rw [hb5 y hy hU, ha5 y hy hU]
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3, ha4, ha5⟩
    have hc := (refCocycle_mem d).2.1
    refine ⟨inv_mem ha1, fun x => ?_, by rw [map_inv, ha3, inv_one], ?_, fun y hy hU => ?_⟩
    · rw [← ha2 (residueAct D d.lattice 2 a⁻¹ x), ← residueAct_mul, mul_inv_cancel,
        residueAct_one]
    · have h := hc a a⁻¹
      rw [mul_inv_cancel, refCocycle_one, ha4, zero_add,
        twistedAct_trivial _ _ _ ha3 ha2] at h
      exact h.symm
    · calc a⁻¹ y = a⁻¹ (a y) := by rw [ha5 y hy hU]
        _ = y := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem K1_eq : K1 d = IntermediateField.fixedField (referenceKernel d) := by
  show IntermediateField.fixedField (Subgroup.closure (referenceKernel d : Set Gal(D.L/D.F))) = _
  rw [Subgroup.closure_eq]

theorem referenceKernel_normal (hlat : Main.LowLatticesSpec) (hζ : Main.ZetaSpec) :
    (referenceKernel d).Normal := by
  obtain ⟨-, -, hgal⟩ := residualField_spec hlat hζ d.1.1.2
  have : IsGalois D.F D.L := {}
  have hn : (residualField D d.lattice).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois _).mpr hgal
  have hc := (refCocycle_mem d).2.1
  constructor
  rintro n ⟨h1, h2, h3, h4, h5⟩ g
  have hn0 : ∀ x : Residue D d.lattice 2, twistedAct D d.lattice 2 (refChar d) n x = x :=
    twistedAct_trivial _ _ _ h3 h2
  refine ⟨hn.conj_mem n h1 g, fun x => ?_, ?_, ?_, fun y hy hU => ?_⟩
  · rw [residueAct_mul, residueAct_mul, h2, ← residueAct_mul, mul_inv_cancel, residueAct_one]
  · rw [map_mul, map_mul, h3, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · show refCocycle d (g * n * g⁻¹) = 0
    rw [mul_assoc, hc, hc, h4, zero_add, hn0, ← hc, mul_inv_cancel, refCocycle_one]
  · have hy' : (g⁻¹ y) ^ D.p ∈ residualField D d.lattice := by
      rw [← map_pow]
      exact galois_map_mem hgal g⁻¹ hy
    have hU' : IsSUnitOver (enlargedSet D) ((g⁻¹ y) ^ D.p) := by
      rw [← map_pow]
      exact isSUnitOver_map _ g⁻¹ hU
    show g (n (g⁻¹ y)) = y
    rw [h5 _ hy' hU', ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem isOpen_referenceKernel (hlat : Main.LowLatticesSpec) (hζ : Main.ZetaSpec) :
    IsOpen (referenceKernel d : Set Gal(D.L/D.F)) := by
  have hT := (hlat D).1 d.lattice d.1.1.2
  obtain ⟨-, hfd, -⟩ := residualField_spec hlat hζ d.1.1.2
  obtain ⟨E, hEfd, hKE, hE⟩ := exists_fixing_unit_roots_p (residualField D d.lattice)
    (enlargedSet D) (fun x hx => roots_mem_residualField hζ d.lattice hx)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hχ : IsOpen {g : Gal(D.L/D.F) | (refChar d).1 g = 1} := (refChar d).2.isOpen_fiber 1
  have hτ : IsOpen {g : Gal(D.L/D.F) | refCocycle d g = 0} :=
    (refCocycle_mem d).1.isOpen_fiber 0
  filter_upwards [(isOpen_fixingSubgroup_of_finite E).mem_nhds (one_mem _),
    eventually_residueAct_fixed hT 2, hχ.mem_nhds (map_one _),
    hτ.mem_nhds (refCocycle_one d)] with g hg h2 h3 h4
  exact ⟨fixingSubgroup_anti hKE hg, h2, h3, h4, hE g hg⟩

theorem K1_spec (hlat : Main.LowLatticesSpec) (hζ : Main.ZetaSpec) :
    (K1 d).fixingSubgroup = referenceKernel d ∧
    FiniteDimensional D.F (K1 d) ∧ IsGalois D.F (K1 d) := by
  rw [K1_eq]
  exact fixedField_open_normal _ (isOpen_referenceKernel d hlat hζ)
    (referenceKernel_normal d hlat hζ)

theorem residualField_le_K1 : residualField D d.lattice ≤ K1 d := by
  intro x hx
  rw [K1_eq]
  exact (IntermediateField.mem_fixedField_iff _ x).2 fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg.1 x hx

end Reference

section Level

variable (d : LowDatum D) (m : ℕ)

theorem extended_cocycle_one {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p}
    (hz : ∀ g h, z (g * h) = z g + extendedAction d g (z h)) : z 1 = 0 := by
  have h := hz 1 1
  rw [mul_one, (extendedAction_distrib d).1] at h
  exact left_eq_add.1 h

def levelKernel : Subgroup Gal(D.L/D.F) where
  carrier := {g | g ∈ (K1 d).fixingSubgroup ∧
      (∀ x : Residue D d.lattice (m + 3), residueAct D d.lattice (m + 3) g x = x) ∧
      ∀ z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p, IsLocallyConstant z →
        (∀ g h, z (g * h) = z g + extendedAction d g (z h)) →
        (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
          ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z h = 0) → z g = 0}
  one_mem' := ⟨one_mem _, fun x => residueAct_one _ _ _ x,
    fun z _ hz _ => extended_cocycle_one d hz⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    refine ⟨mul_mem ha1 hb1, fun x => by rw [residueAct_mul, hb2, ha2], fun z hl hz hi => ?_⟩
    rw [hz, ha3 z hl hz hi, hb3 z hl hz hi, act_zero (extendedAction_distrib d), add_zero]
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    refine ⟨inv_mem ha1, fun x => ?_, fun z hl hz hi => ?_⟩
    · rw [← ha2 (residueAct D d.lattice (m + 3) a⁻¹ x), ← residueAct_mul, mul_inv_cancel,
        residueAct_one]
    · have h := hz a⁻¹ a
      rw [inv_mul_cancel, extended_cocycle_one d hz, ha3 z hl hz hi,
        act_zero (extendedAction_distrib d), add_zero] at h
      exact h.symm

theorem Kprime_eq : Kprime d m = IntermediateField.fixedField (levelKernel d m) := by
  show IntermediateField.fixedField
    (Subgroup.closure (levelKernel d m : Set Gal(D.L/D.F))) = _
  rw [Subgroup.closure_eq]

theorem levelKernel_normal (hlat : Main.LowLatticesSpec) (hcol : Main.LowColumnsSpec)
    (hζ : Main.ZetaSpec) : (levelKernel d m).Normal := by
  obtain ⟨-, -, hgal⟩ := K1_spec d hlat hζ
  have : IsGalois D.F D.L := {}
  have hn : (K1 d).fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).mpr hgal
  constructor
  rintro n ⟨h1, h2, h3⟩ g
  have hres : n ∈ (residualField D d.lattice).fixingSubgroup :=
    fixingSubgroup_anti (residualField_le_K1 d) h1
  refine ⟨hn.conj_mem n h1 g, fun x => ?_, fun z hl hz hi => ?_⟩
  · rw [residueAct_mul, residueAct_mul, h2, ← residueAct_mul, mul_inv_cancel, residueAct_one]
  · rw [mul_assoc, hz, hz, h3 z hl hz hi, zero_add,
      extendedAction_of_mem_fixing hlat hcol d n hres, ← hz, mul_inv_cancel,
      extended_cocycle_one d hz]

theorem extendedCocycles_finite (hlat : Main.LowLatticesSpec) (hcol : Main.LowColumnsSpec)
    (hζ : Main.ZetaSpec) (hcount : Arith.CocycleCountP) (hbig : Arith.EnlargedSetSpec) :
    {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p | IsLocallyConstant z ∧
      (∀ g h, z (g * h) = z g + extendedAction d g (z h)) ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
        ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z h = 0}.Finite := by
  obtain ⟨-, hfd, hgal⟩ := residualField_spec hlat hζ d.1.1.2
  have : Finite (Residue D d.lattice 1) := residue_finite_low hlat d
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  let : Module (ZMod D.p) (Residue D d.lattice 1 × ZMod D.p) :=
    AddCommGroup.zmodModule fun x => by
      rw [Prod.smul_def, residue_p_smul, Prod.ext_iff]
      exact ⟨rfl, by simp⟩
  let : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod D.p) :=
    distribMulActionOf (extendedAction_distrib d)
  obtain ⟨C, hC⟩ := hcount D.p D.F D.L (enlargedSet D) (residualField D d.lattice) hfd hgal
    (fun x hx => roots_mem_residualField hζ d.lattice hx)
    (fun q hq => inertia_le_residualField hζ hbig d.lattice hq)
    (Residue D d.lattice 1 × ZMod D.p)
    (fun g hg x => extendedAction_of_mem_fixing hlat hcol d g hg x)
  refine (Set.finite_of_encard_le_coe (hC ∅)).subset ?_
  rintro z ⟨hl, hz, hi⟩
  exact ⟨hl, hz, fun q hq _ => hi q hq⟩

theorem isOpen_levelKernel (hlat : Main.LowLatticesSpec) (hcol : Main.LowColumnsSpec)
    (hζ : Main.ZetaSpec) (hcount : Arith.CocycleCountP) (hbig : Arith.EnlargedSetSpec) :
    IsOpen (levelKernel d m : Set Gal(D.L/D.F)) := by
  have hT := (hlat D).1 d.lattice d.1.1.2
  obtain ⟨-, hfd1, -⟩ := K1_spec d hlat hζ
  have hZ := extendedCocycles_finite d hlat hcol hζ hcount hbig
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hint : IsOpen (⋂ z ∈ {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p |
      IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + extendedAction d g (z h)) ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
        ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z h = 0}, {g | z g = 0}) :=
    hZ.isOpen_biInter fun z hz => hz.1.isOpen_fiber 0
  have hmem : (1 : Gal(D.L/D.F)) ∈ ⋂ z ∈ {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p |
      IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + extendedAction d g (z h)) ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
        ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z h = 0}, {g | z g = 0} :=
    Set.mem_iInter₂.2 fun z hz => extended_cocycle_one d hz.2.1
  filter_upwards [(isOpen_fixingSubgroup_of_finite (K1 d)).mem_nhds (one_mem _),
    eventually_residueAct_fixed hT (m + 3), hint.mem_nhds hmem] with g hg h2 h3
  exact ⟨hg, h2, fun z hl hz hi => Set.mem_iInter₂.1 h3 z ⟨hl, hz, hi⟩⟩

theorem Kprime_spec (hlat : Main.LowLatticesSpec) (hcol : Main.LowColumnsSpec)
    (hζ : Main.ZetaSpec) (hcount : Arith.CocycleCountP) (hbig : Arith.EnlargedSetSpec) :
    FiniteDimensional D.F (Kprime d m) ∧ IsGalois D.F (Kprime d m) ∧
      ∀ x : D.L, x ^ D.p = 1 → x ∈ Kprime d m := by
  have h := fixedField_open_normal _ (isOpen_levelKernel d m hlat hcol hζ hcount hbig)
    (levelKernel_normal d m hlat hcol hζ)
  rw [← Kprime_eq] at h
  refine ⟨h.2.1, h.2.2, fun x hx => ?_⟩
  rw [Kprime_eq d m]
  exact (IntermediateField.mem_fixedField_iff _ x).2 fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg.1 x
      (residualField_le_K1 d (roots_mem_residualField hζ d.lattice hx))

end Level

theorem levelFields_spec (hlat : Main.LowLatticesSpec) (hcol : Main.LowColumnsSpec)
    (hζ : Main.ZetaSpec) (hcount : Arith.CocycleCountP) (hbig : Arith.EnlargedSetSpec)
    (D : Datum) (m : ℕ) : ∀ K ∈ levelFields D m,
      FiniteDimensional D.F K ∧ IsGalois D.F K ∧ ∀ x : D.L, x ^ D.p = 1 → x ∈ K := by
  intro K hK
  classical
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hK
  exact Kprime_spec d m hlat hcol hζ hcount hbig

end B0199.Moment.Means
