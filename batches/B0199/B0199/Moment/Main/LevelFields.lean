module

public import B0199.Moment.Main.RepresentativeFiniteness
public import B0198.RamifiedCharacters.Core.ReferenceFields
public import B0199.Moment.Arith.EnlargedConditions

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

theorem exists_fixing_unit_roots_p (K : IntermediateField D.F D.L) [FiniteDimensional D.F K]
    (S' : Finset (PrimeIdeal D.F)) (hμ : ∀ x : D.L, x ^ D.p = 1 → x ∈ K) :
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
  have := isGalois_closure D
  exact (InfiniteGalois.isOpen_iff_finite E).2 inferInstance

theorem galois_map_mem {K : IntermediateField D.F D.L} (hK : IsGalois D.F K) (σ : Gal(D.L/D.F))
    {x : D.L} (hx : x ∈ K) : σ x ∈ K := by
  have := isGalois_closure D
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

set_option linter.deprecated false in
theorem isSIntegral_map (S' : Finset (PrimeIdeal D.F)) (σ : Gal(D.L/D.F)) {x : D.L}
    (hx : IsSIntegral S' x) : IsSIntegral S' (σ x) := by
  obtain ⟨s, hs0, hsS, hint⟩ := hx
  refine ⟨s, hs0, hsS, ?_⟩
  have h := hint.map (σ.toAlgHom.restrictScalars ℤ)
  simp only [AlgHom.coe_restrictScalars', AlgEquiv.coe_algHom, map_mul, AlgEquiv.commutes] at h
  exact h

theorem isSUnitOver_map (S' : Finset (PrimeIdeal D.F)) (σ : Gal(D.L/D.F)) {x : D.L}
    (hx : IsSUnitOver S' x) : IsSUnitOver S' (σ x) := by
  obtain ⟨h0, h1, h2⟩ := hx
  refine ⟨(map_ne_zero σ).2 h0, isSIntegral_map S' σ h1, ?_⟩
  rw [← map_inv₀]
  exact isSIntegral_map S' σ h2

theorem twistedAct_toResidue_one (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L) :
    twistedAct D T k χ 1 = 1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  rw [twistedAct_toResidue]
  exact congrArg (toResidue T k) (Subtype.ext (twist_one D χ y))

theorem twistedAct_mul (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    (g h : Gal(D.L/D.F)) (x : Residue D T k) :
    twistedAct D T k χ (g * h) x = twistedAct D T k χ g (twistedAct D T k χ h x) := by
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  rw [twistedAct_toResidue, twistedAct_toResidue, twistedAct_toResidue]
  exact congrArg (toResidue T k) (Subtype.ext (twist_mul D χ g h y))

set_option linter.deprecated false in
theorem cocycle_one {T : Set (SpaceP D.p D.n)} {k : ℕ} {χ : PChar D.p D.F D.L}
    {c : Gal(D.L/D.F) → Residue D T k} (hc : ∀ g h, c (g * h) = c g + twistedAct D T k χ g (c h)) :
    c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, twistedAct_toResidue_one, Module.End.one_apply] at h
  exact left_eq_add.1 h

theorem cocycle_inv_eq_zero {T : Set (SpaceP D.p D.n)} {k : ℕ} {χ : PChar D.p D.F D.L}
    {c : Gal(D.L/D.F) → Residue D T k} (hc : ∀ g h, c (g * h) = c g + twistedAct D T k χ g (c h))
    {g : Gal(D.L/D.F)} (hg : c g = 0) : c g⁻¹ = 0 := by
  have h := hc g⁻¹ g
  rw [inv_mul_cancel, cocycle_one hc, hg, map_zero, add_zero] at h
  exact h.symm

theorem twistedAct_eq_self {T : Set (SpaceP D.p D.n)} {k : ℕ} {χ : PChar D.p D.F D.L}
    {g : Gal(D.L/D.F)} (hχ : χ.1 g = 1) (hρ : ∀ x : Residue D T k, residueAct D T k g x = x)
    (x : Residue D T k) : twistedAct D T k χ g x = x := by
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  have h := hρ (toResidue T k y)
  rw [residueAct_toResidue] at h
  rw [twistedAct_toResidue, ← h]
  refine congrArg (toResidue T k) (Subtype.ext ?_)
  simp [twistP, hχ]

theorem refCocycle_mem (d : LowDatum D) :
    refCocycle d ∈ representatives D d.lattice 2 (refChar d) :=
  (Classical.choose_spec (Classical.choose_spec d.2)).1

section Reference

variable (d : LowDatum D)

def referenceKernel : Subgroup Gal(D.L/D.F) where
  carrier := {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧
    (∀ x : Residue D d.lattice 2, residueAct D d.lattice 2 g x = x) ∧
    (refChar d).1 g = 1 ∧ refCocycle d g = 0 ∧
    ∀ y : D.L, y ^ D.p ∈ residualField D d.lattice →
      IsSUnitOver (enlargedSet D) (y ^ D.p) → g y = y}
  one_mem' := ⟨one_mem _, fun x => residueAct_one _ 2 x, map_one _,
    cocycle_one (refCocycle_mem d).2.1, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4, ha5⟩ ⟨hb1, hb2, hb3, hb4, hb5⟩
    refine ⟨mul_mem ha1 hb1, fun x => by rw [residueAct_mul, hb2, ha2], by
      rw [map_mul, ha3, hb3, one_mul], by rw [(refCocycle_mem d).2.1, ha4, hb4, map_zero,
      add_zero], fun y hy hU => ?_⟩
    show a (b y) = y
    rw [hb5 y hy hU, ha5 y hy hU]
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3, ha4, ha5⟩
    refine ⟨inv_mem ha1, fun x => ?_, by rw [map_inv, ha3, inv_one],
      cocycle_inv_eq_zero (refCocycle_mem d).2.1 ha4, fun y hy hU => ?_⟩
    · rw [← ha2 (residueAct D d.lattice 2 a⁻¹ x), ← residueAct_mul, mul_inv_cancel,
        residueAct_one]
    · calc a⁻¹ y = a⁻¹ (a y) := by rw [ha5 y hy hU]
        _ = y := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem K1_eq : K1 d = IntermediateField.fixedField (referenceKernel d) := by
  show IntermediateField.fixedField (Subgroup.closure (referenceKernel d : Set Gal(D.L/D.F))) = _
  rw [Subgroup.closure_eq]

theorem referenceKernel_normal : (referenceKernel d).Normal := by
  have hT := lattice_stable d
  obtain ⟨-, -, hgal⟩ := residualField_spec hT
  have := isGalois_closure D
  have hn : (residualField D d.lattice).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois _).mpr hgal
  have hc := (refCocycle_mem d).2.1
  constructor
  rintro n ⟨h1, h2, h3, h4, h5⟩ g
  have hn0 : ∀ x : Residue D d.lattice 2, twistedAct D d.lattice 2 (refChar d) n x = x :=
    twistedAct_eq_self h3 h2
  refine ⟨hn.conj_mem n h1 g, fun x => ?_, ?_, ?_, fun y hy hU => ?_⟩
  · rw [residueAct_mul, residueAct_mul, h2, ← residueAct_mul, mul_inv_cancel, residueAct_one]
  · rw [map_mul, map_mul, h3, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · show refCocycle d (g * n * g⁻¹) = 0
    rw [hc, hc, h4, map_zero, add_zero, twistedAct_mul, hn0, ← hc, mul_inv_cancel,
      cocycle_one hc]
  · have hy' : (g⁻¹ y) ^ D.p ∈ residualField D d.lattice := by
      rw [← map_pow]
      exact galois_map_mem hgal g⁻¹ hy
    have hU' : IsSUnitOver (enlargedSet D) ((g⁻¹ y) ^ D.p) := by
      rw [← map_pow]
      exact isSUnitOver_map _ g⁻¹ hU
    show g (n (g⁻¹ y)) = y
    rw [h5 _ hy' hU', ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem isOpen_referenceKernel : IsOpen (referenceKernel d : Set Gal(D.L/D.F)) := by
  have hT := lattice_stable d
  obtain ⟨hfix, hfd, -⟩ := residualField_spec hT
  obtain ⟨E, hEfd, hKE, hE⟩ := exists_fixing_unit_roots_p (residualField D d.lattice)
    (enlargedSet D) (fun x hx => roots_mem_residualField d.lattice hx)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hχ : IsOpen {g : Gal(D.L/D.F) | (refChar d).1 g = 1} := (refChar d).2.isOpen_fiber 1
  have hτ : IsOpen {g : Gal(D.L/D.F) | refCocycle d g = 0} :=
    (refCocycle_mem d).1.isOpen_fiber 0
  filter_upwards [(isOpen_fixingSubgroup_of_finite E).mem_nhds (one_mem _),
    eventually_residueAct_eq hT 2, hχ.mem_nhds (map_one _),
    hτ.mem_nhds (cocycle_one (refCocycle_mem d).2.1)] with g hg h2 h3 h4
  exact ⟨fixingSubgroup_anti hKE hg, h2, h3, h4, hE g hg⟩

theorem K1_spec : (K1 d).fixingSubgroup = referenceKernel d ∧
    FiniteDimensional D.F (K1 d) ∧ IsGalois D.F (K1 d) := by
  rw [K1_eq]
  exact fixedField_open_normal _ (isOpen_referenceKernel d) (referenceKernel_normal d)

theorem residualField_le_K1 : residualField D d.lattice ≤ K1 d := by
  intro x hx
  rw [K1_eq]
  exact (IntermediateField.mem_fixedField_iff _ x).2 fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg.1 x hx

theorem roots_mem_K1 {x : D.L} (hx : x ^ D.p = 1) : x ∈ K1 d :=
  residualField_le_K1 d (roots_mem_residualField d.lattice hx)

end Reference
section Level

variable (d : LowDatum D)

theorem column_one : d.column 1 = 0 := by
  have h := (column_isLowColumn d).2.1 1 1
  rw [mul_one, residueAct_one] at h
  exact left_eq_add.1 h

theorem column_fixed {g : Gal(D.L/D.F)} (hg : g ∈ (residualField D d.lattice).fixingSubgroup) :
    d.column g = 0 := by
  have h := (column_isLowColumn d).2.2 1 g hg
  rw [one_mul] at h
  rw [h, column_one]

theorem residue_one_p_smul (T : Set (SpaceP D.p D.n)) (x : Residue D T 1) : D.p • x = 0 := by
  obtain ⟨y, rfl⟩ := exists_toResidue T 1 x
  have e : D.p • toResidue T 1 y = toResidue T 1 (D.p • y) :=
    (map_nsmul ((lamLat D T 1).mkQ) D.p y).symm
  rw [e, toResidue_eq_zero_iff, Submodule.coe_smul_of_tower]
  exact p_smul_mem_latPow_succ T 0 ⟨y, y.2, by simp⟩

theorem nsmul_mod_p (T : Set (SpaceP D.p D.n)) (n : ℕ) (x : Residue D T 1) :
    (n % D.p) • x = n • x := by
  conv_rhs => rw [← Nat.mod_add_div n D.p, add_nsmul, mul_nsmul', residue_one_p_smul,
    add_zero]

theorem extendedAction_one (m : Residue D d.lattice 1 × ZMod D.p) :
    extendedAction d 1 m = m := by
  simp [extendedAction, residueAct_one, column_one]

theorem extendedAction_zero (g : Gal(D.L/D.F)) : extendedAction d g 0 = 0 := by
  simp [extendedAction]

theorem extendedAction_add (g : Gal(D.L/D.F)) (m m' : Residue D d.lattice 1 × ZMod D.p) :
    extendedAction d g (m + m') = extendedAction d g m + extendedAction d g m' := by
  simp only [extendedAction, Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
  congr 1
  rw [ZMod.val_add, nsmul_mod_p, add_nsmul]
  abel

theorem extendedAction_mul (g h : Gal(D.L/D.F)) (m : Residue D d.lattice 1 × ZMod D.p) :
    extendedAction d (g * h) m = extendedAction d g (extendedAction d h m) := by
  simp only [extendedAction, residueAct_mul, map_sub, map_nsmul,
    (column_isLowColumn d).2.1 g h, smul_add]
  congr 1
  abel

theorem extendedAction_fixed {g : Gal(D.L/D.F)}
    (hg : g ∈ (residualField D d.lattice).fixingSubgroup) (m : Residue D d.lattice 1 × ZMod D.p) :
    extendedAction d g m = m := by
  have hT := lattice_stable d
  have hk : g ∈ residualKernel d.lattice := by rw [← (residualField_spec hT).1]; exact hg
  simp [extendedAction, hk.1, column_fixed d hg]

theorem extended_cocycle_one {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p}
    (hz : ∀ g h, z (g * h) = z g + extendedAction d g (z h)) : z 1 = 0 := by
  have h := hz 1 1
  rw [mul_one, extendedAction_one] at h
  exact left_eq_add.1 h

variable (m : ℕ)

def levelKernel : Subgroup Gal(D.L/D.F) where
  carrier := {g | g ∈ (K1 d).fixingSubgroup ∧
      (∀ x : Residue D d.lattice (m + 3), residueAct D d.lattice (m + 3) g x = x) ∧
      ∀ z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p, IsLocallyConstant z →
        (∀ g h, z (g * h) = z g + extendedAction d g (z h)) →
        (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
          ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z h = 0) → z g = 0}
  one_mem' := ⟨one_mem _, fun x => residueAct_one _ _ x, fun z _ hz _ => extended_cocycle_one d hz⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    refine ⟨mul_mem ha1 hb1, fun x => by rw [residueAct_mul, hb2, ha2], fun z hl hz hi => ?_⟩
    rw [hz, ha3 z hl hz hi, hb3 z hl hz hi, extendedAction_zero, add_zero]
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    refine ⟨inv_mem ha1, fun x => ?_, fun z hl hz hi => ?_⟩
    · rw [← ha2 (residueAct D d.lattice (m + 3) a⁻¹ x), ← residueAct_mul, mul_inv_cancel,
        residueAct_one]
    · have h := hz a⁻¹ a
      rw [inv_mul_cancel, extended_cocycle_one d hz, ha3 z hl hz hi, extendedAction_zero,
        add_zero] at h
      exact h.symm

theorem Kprime_eq : Kprime d m = IntermediateField.fixedField (levelKernel d m) := by
  show IntermediateField.fixedField (Subgroup.closure (levelKernel d m : Set Gal(D.L/D.F))) = _
  rw [Subgroup.closure_eq]

theorem K1_le_residualField_fixing :
    (K1 d).fixingSubgroup ≤ (residualField D d.lattice).fixingSubgroup :=
  fixingSubgroup_anti (residualField_le_K1 d)

theorem levelKernel_normal : (levelKernel d m).Normal := by
  obtain ⟨-, -, hgal⟩ := K1_spec d
  have := isGalois_closure D
  have hn : (K1 d).fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).mpr hgal
  constructor
  rintro n ⟨h1, h2, h3⟩ g
  refine ⟨hn.conj_mem n h1 g, fun x => ?_, fun z hl hz hi => ?_⟩
  · rw [residueAct_mul, residueAct_mul, h2, ← residueAct_mul, mul_inv_cancel, residueAct_one]
  · rw [hz, hz, h3 z hl hz hi, extendedAction_zero, add_zero, extendedAction_mul,
      extendedAction_fixed d (K1_le_residualField_fixing d h1), ← hz, mul_inv_cancel,
      extended_cocycle_one d hz]

theorem extendedCocycles_finite (hcount : Arith.CocycleCountP) (hbig : Arith.EnlargedSetSpec) :
    {z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p | IsLocallyConstant z ∧
      (∀ g h, z (g * h) = z g + extendedAction d g (z h)) ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
        ∀ h ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z h = 0}.Finite := by
  have hT := lattice_stable d
  obtain ⟨hfix, hfd, hgal⟩ := residualField_spec hT
  have : Finite (Residue D d.lattice 1) := residue_finite hT 1
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  let : Module (ZMod D.p) (Residue D d.lattice 1 × ZMod D.p) :=
    AddCommGroup.zmodModule fun x => by
      rw [Prod.smul_def, residue_one_p_smul, Prod.ext_iff]
      exact ⟨rfl, by simp⟩
  let : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod D.p) :=
    { smul := fun g x => extendedAction d g x
      one_smul := extendedAction_one d
      mul_smul := extendedAction_mul d
      smul_zero := extendedAction_zero d
      smul_add := extendedAction_add d }
  obtain ⟨C, hC⟩ := hcount D.p D.F D.L (enlargedSet D) (residualField D d.lattice) hfd hgal
    (fun x hx => roots_mem_residualField d.lattice hx)
    (fun q hq => inertia_le_residualField hT (fun h => hq ((hbig D).1 h)))
    (Residue D d.lattice 1 × ZMod D.p) (fun g hg x => extendedAction_fixed d hg x)
  refine (Set.finite_of_encard_le_coe (hC ∅)).subset ?_
  rintro z ⟨hl, hz, hi⟩
  exact ⟨hl, hz, fun q hq _ => hi q hq⟩

theorem isOpen_levelKernel (hcount : Arith.CocycleCountP) (hbig : Arith.EnlargedSetSpec) :
    IsOpen (levelKernel d m : Set Gal(D.L/D.F)) := by
  have hT := lattice_stable d
  obtain ⟨-, hfd1, -⟩ := K1_spec d
  have hZ := extendedCocycles_finite d hcount hbig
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
    eventually_residueAct_eq hT (m + 3), hint.mem_nhds hmem] with g hg h2 h3
  exact ⟨hg, h2, fun z hl hz hi => Set.mem_iInter₂.1 h3 z ⟨hl, hz, hi⟩⟩

theorem Kprime_spec (hcount : Arith.CocycleCountP) (hbig : Arith.EnlargedSetSpec) :
    FiniteDimensional D.F (Kprime d m) ∧ IsGalois D.F (Kprime d m) ∧
      ∀ x : D.L, x ^ D.p = 1 → x ∈ Kprime d m := by
  have h := fixedField_open_normal _ (isOpen_levelKernel d m hcount hbig)
    (levelKernel_normal d m)
  rw [← Kprime_eq] at h
  refine ⟨h.2.1, h.2.2, fun x hx => ?_⟩
  rw [Kprime_eq]
  exact (IntermediateField.mem_fixedField_iff _ x).2 fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg.1 x (roots_mem_K1 d hx)

end Level

end B0199.Moment
