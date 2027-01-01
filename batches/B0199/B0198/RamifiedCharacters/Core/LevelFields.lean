module

public import B0198.RamifiedCharacters.Core.ReferenceFields
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

noncomputable def unitSquareRoot {L : Type} [Field L] [IsAlgClosed L] (u : Lˣ) : Lˣ :=
  Units.mk0 (Classical.choose (IsAlgClosed.exists_pow_nat_eq (u : L) two_pos)) (by
    intro h
    have e := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (u : L) two_pos)
    rw [h, zero_pow two_ne_zero] at e
    exact u.ne_zero e.symm)

theorem unitSquareRoot_sq {L : Type} [Field L] [IsAlgClosed L] (u : Lˣ) :
    unitSquareRoot u ^ 2 = u :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val]
    exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (u : L) two_pos))

noncomputable def twoPowerRoots (L : Type) [Field L] [IsAlgClosed L] : ℕ → Lˣ
  | 0 => 1
  | 1 => -1
  | k + 2 => unitSquareRoot (twoPowerRoots L (k + 1))

theorem twoPowerRoots_succ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (k : ℕ) :
    IsPrimitiveRoot (twoPowerRoots L (k + 1)) (2 ^ (k + 1)) := by
  induction k with
  | zero =>
    rw [← IsPrimitiveRoot.coe_units_iff]
    change IsPrimitiveRoot ((-1 : Lˣ) : L) 2
    rw [Units.val_neg, Units.val_one]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  | succ k ih =>
    have sq : twoPowerRoots L (k + 2) ^ 2 = twoPowerRoots L (k + 1) := unitSquareRoot_sq _
    have hnot : ¬ twoPowerRoots L (k + 2) ^ 2 ^ (k + 1) = 1 := by
      rw [pow_succ, mul_comm, pow_mul, sq]
      exact ih.pow_ne_one_of_pos_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two
        (Nat.lt_succ_self k))
    have hfin : twoPowerRoots L (k + 2) ^ 2 ^ (k + 1 + 1) = 1 := by
      rw [pow_succ 2 (k + 1), mul_comm, pow_mul, sq]
      exact ih.pow_eq_one
    have o := orderOf_eq_prime_pow hnot hfin
    rw [← o]
    exact IsPrimitiveRoot.orderOf _

theorem rootSystem_isPrimitiveRoot (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (k : ℕ) :
    IsPrimitiveRoot (rootSystem L k) (2 ^ k) := by
  have ex : ∃ ζ : ℕ → Lˣ, ∀ k, IsPrimitiveRoot (ζ k) (2 ^ k) ∧ ζ (k + 1) ^ 2 = ζ k := by
    refine ⟨twoPowerRoots L, fun k => ⟨?_, ?_⟩⟩
    · cases k with
      | zero => exact IsPrimitiveRoot.one
      | succ k => exact twoPowerRoots_succ L k
    · cases k with
      | zero =>
        change (-1 : Lˣ) ^ 2 = 1
        rw [neg_one_sq]
      | succ k => exact unitSquareRoot_sq _
  exact (Classical.epsilon_spec ex k).1

theorem closure_normal_of_conj {G : Type} [Group G] {S : Set G}
    (hS : ∀ g ∈ S, ∀ h : G, h * g * h⁻¹ ∈ S) : (Subgroup.closure S).Normal := by
  refine ⟨fun n hn h => ?_⟩
  induction hn using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure (hS x hx h)
  | one => simp
  | mul x y _ _ hx hy =>
    have e : h * (x * y) * h⁻¹ = (h * x * h⁻¹) * (h * y * h⁻¹) := by group
    rw [e]
    exact mul_mem hx hy
  | inv x _ hx =>
    have e : h * x⁻¹ * h⁻¹ = (h * x * h⁻¹)⁻¹ := by group
    rw [e]
    exact inv_mem hx

variable {D : Datum}

theorem finiteDimensional_of_mem_nhds {S : Set Gal(D.L/D.F)} (hS : S ∈ 𝓝 1) :
    FiniteDimensional D.F (IntermediateField.fixedField (Subgroup.closure S)) := by
  have : IsGalois D.F D.L := {}
  let H := Subgroup.closure S
  have hopen : IsOpen (H : Set Gal(D.L/D.F)) :=
    Subgroup.isOpen_of_mem_nhds H (Filter.mem_of_superset hS Subgroup.subset_closure)
  have h2 : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen H hopen⟩
  apply (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).1
  show IsOpen ((IntermediateField.fixedField H).fixingSubgroup : Set Gal(D.L/D.F))
  rw [h2]
  exact hopen

theorem isGalois_of_mem_nhds {S : Set Gal(D.L/D.F)} (hS : S ∈ 𝓝 1)
    (hc : ∀ g ∈ S, ∀ h : Gal(D.L/D.F), h * g * h⁻¹ ∈ S) :
    IsGalois D.F (IntermediateField.fixedField (Subgroup.closure S)) := by
  have : IsGalois D.F D.L := {}
  let H := Subgroup.closure S
  have hopen : IsOpen (H : Set Gal(D.L/D.F)) :=
    Subgroup.isOpen_of_mem_nhds H (Filter.mem_of_superset hS Subgroup.subset_closure)
  have h2 : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen H hopen⟩
  apply (InfiniteGalois.normal_iff_isGalois (IntermediateField.fixedField H)).1
  rw [h2]
  exact closure_normal_of_conj hc

theorem reductionKernel_conj {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ)
    {g : Gal(D.L/D.F)} (hg : g ∈ reductionKernel hT k) (h : Gal(D.L/D.F)) :
    h * g * h⁻¹ ∈ reductionKernel hT k := by
  rw [mem_reductionKernel] at hg ⊢
  intro y hy
  have hy' : D.ρ h⁻¹ y ∈ Lat D T := lat_stable hT h⁻¹ hy
  have hy2 : D.ρ h (D.ρ h⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have e : D.ρ (h * g * h⁻¹) y - y = D.ρ h (D.ρ g (D.ρ h⁻¹ y) - D.ρ h⁻¹ y) := by
    rw [map_sub, hy2, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  rw [e]
  exact scaled_stable hT k h (hg _ hy')

theorem mem_fixingSubgroup_residualField_iff {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (g : Gal(D.L/D.F)) :
    g ∈ (residualField D T).fixingSubgroup ↔ ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1 :=
  ⟨reduction_of_mem_fixingSubgroup hT, mem_fixingSubgroup_of_reduction T⟩

theorem twistedAction_eq_self {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) {k : ℕ}
    {a : SquareClass D.F} {g : Gal(D.L/D.F)} (hg : g ∈ reductionKernel hT k)
    (ha : quadraticCharacter D.L a g = 1) (x : Residue D T k) :
    twistedAction D T k a g x = x := by
  obtain ⟨y, rfl⟩ := exists_toResidue k x
  rw [twistedAction_toResidue hT, toResidue_eq_iff]
  have e : B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y = D.ρ g y := by
    show (((quadraticCharacter D.L a g : ℤˣ) : ℤ) : ℚ_[2]) • D.ρ g y = D.ρ g y
    rw [ha]
    simp
  show (y : Space D.n) - B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y ∈ scaled D T k
  rw [e, ← neg_sub]
  exact neg_mem ((mem_reductionKernel hT k g).1 hg y y.2)

theorem map_mem_residualField {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) {z : D.L}
    (hz : z ∈ residualField D T) (σ : Gal(D.L/D.F)) : σ z ∈ residualField D T := by
  have : IsGalois D.F D.L := {}
  have hK := InfiniteGalois.fixedField_fixingSubgroup (residualField D T)
  rw [← hK] at hz ⊢
  rw [IntermediateField.mem_fixedField_iff] at hz ⊢
  intro g hg
  have hc : σ⁻¹ * g * σ ∈ (residualField D T).fixingSubgroup := by
    rw [mem_fixingSubgroup_residualField_iff hT] at hg ⊢
    have h := reductionKernel_conj hT 1 ((mem_reductionKernel hT 1 g).2 hg) σ⁻¹
    rw [inv_inv] at h
    exact (mem_reductionKernel hT 1 _).1 h
  have h := hz _ hc
  calc g (σ z) = σ ((σ⁻¹ * g * σ) z) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ σ⁻¹, mul_inv_cancel,
          AlgEquiv.one_apply]
    _ = σ z := by rw [h]

theorem isSIntegral_map {S' : Finset (PrimeIdeal D.F)} {x : D.L} (h : IsSIntegral S' x)
    (σ : Gal(D.L/D.F)) : IsSIntegral S' (σ x) := by
  obtain ⟨s, hs0, hsS, hint⟩ := h
  refine ⟨s, hs0, hsS, ?_⟩
  have h2 := hint.map σ.toAlgHom.toRingHom.toIntAlgHom
  have e : σ.toAlgHom.toRingHom.toIntAlgHom
      (algebraMap D.F D.L (algebraMap (𝓞 D.F) D.F s) * x) =
        algebraMap D.F D.L (algebraMap (𝓞 D.F) D.F s) * σ x := by
    show σ (algebraMap D.F D.L _ * x) = _
    rw [map_mul, AlgEquiv.commutes]
  rwa [e] at h2

theorem isSUnitOver_map {S' : Finset (PrimeIdeal D.F)} {x : D.L} (h : IsSUnitOver S' x)
    (σ : Gal(D.L/D.F)) : IsSUnitOver S' (σ x) :=
  ⟨(map_ne_zero σ).2 h.1, isSIntegral_map h.2.1 σ,
    by rw [← map_inv₀]; exact isSIntegral_map h.2.2 σ⟩

theorem referenceCocycle_one (d : LowDatum D)
    (hd : ∃ q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2),
      q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g) :
    referenceCocycle d 1 = 0 := by
  have spec := Classical.epsilon_spec hd
  have h : referenceCocycle d 1 = referenceCocycle d 1 + referenceCocycle d 1 := by
    have h' := spec.1.2.1 1 1
    rwa [mul_one, twistedAction_one] at h'
  calc referenceCocycle d 1 = (referenceCocycle d 1 + referenceCocycle d 1) -
        referenceCocycle d 1 := by abel
    _ = referenceCocycle d 1 - referenceCocycle d 1 := by rw [← h]
    _ = 0 := sub_self _

theorem referenceKernel_conj (d : LowDatum D)
    (hd : ∃ q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2),
      q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g)
    {g : Gal(D.L/D.F)} (hg : g ∈ referenceKernel d) (h : Gal(D.L/D.F)) :
    h * g * h⁻¹ ∈ referenceKernel d := by
  have hT := lattice_stable d
  have spec := Classical.epsilon_spec hd
  have cr : ∀ g h, referenceCocycle d (g * h) = referenceCocycle d g +
      twistedAction D d.lattice 2 (referenceClass d) g (referenceCocycle d h) := spec.1.2.1
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have hk : g ∈ reductionKernel hT 2 := (mem_reductionKernel hT 2 g).2 h1
  refine ⟨(mem_reductionKernel hT 2 _).1 (reductionKernel_conj hT 2 hk h), ?_, ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, h2, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · rw [mul_assoc, cr, cr, h3, twistedAction_eq_self hT hk h2, zero_add, ← cr, mul_inv_cancel,
      referenceCocycle_one d hd]
  · rw [mem_fixingSubgroup_residualField_iff hT] at h4 ⊢
    exact (mem_reductionKernel hT 1 _).1
      (reductionKernel_conj hT 1 ((mem_reductionKernel hT 1 g).2 h4) h)
  · intro y hy hu
    have hy' : (h⁻¹ y) ^ 2 ∈ residualField D d.lattice := by
      rw [← map_pow]
      exact map_mem_residualField hT hy h⁻¹
    have hu' : IsSUnitOver (enlargedSet D) ((h⁻¹ y) ^ 2) := by
      rw [← map_pow]
      exact isSUnitOver_map hu h⁻¹
    have hfix := h5 (h⁻¹ y) hy' hu'
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hfix, ← AlgEquiv.mul_apply, mul_inv_cancel,
      AlgEquiv.one_apply]

theorem isGalois_referenceField (d : LowDatum D)
    (hd : ∃ q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2),
      q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g) :
    IsGalois D.F (referenceField d) :=
  isGalois_of_mem_nhds (referenceKernel_mem_nhds d hd) fun _ hg h => referenceKernel_conj d hd hg h

theorem levelSet_mem_nhds (d : LowDatum D)
    (hd : ∃ q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2),
      q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g)
    (j : ℕ) : {g : Gal(D.L/D.F) | g ∈ referenceKernel d ∧
      (∀ y ∈ Lat D d.lattice, D.ρ g y - y ∈ scaled D d.lattice (j + 5)) ∧
      g (rootSystem D.L (j + 5) : D.L) = rootSystem D.L (j + 5)} ∈ 𝓝 1 := by
  have hT := lattice_stable d
  have hroot : FiniteDimensional D.F
      (IntermediateField.adjoin D.F {((rootSystem D.L (j + 5) : D.Lˣ) : D.L)}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have B1 := (isOpen_reductionKernel hT (j + 5)).mem_nhds (Subgroup.one_mem _)
  have B2 := (IntermediateField.fixingSubgroup_isOpen
    (IntermediateField.adjoin D.F {((rootSystem D.L (j + 5) : D.Lˣ) : D.L)})).mem_nhds
      (Subgroup.one_mem _)
  refine Filter.mem_of_superset (inter_mem (inter_mem (referenceKernel_mem_nhds d hd) B1) B2) ?_
  rintro g ⟨⟨h1, h2⟩, h3⟩
  exact ⟨h1, (mem_reductionKernel hT _ g).1 h2, (IntermediateField.mem_fixingSubgroup_iff _ g).1
    h3 _ (IntermediateField.mem_adjoin_simple_self _ _)⟩

theorem finiteDimensional_levelField (d : LowDatum D)
    (hd : ∃ q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2),
      q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g)
    (j : ℕ) : FiniteDimensional D.F (levelField d j) :=
  finiteDimensional_of_mem_nhds (levelSet_mem_nhds d hd j)

theorem isGalois_levelField (d : LowDatum D)
    (hd : ∃ q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2),
      q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g)
    (j : ℕ) : IsGalois D.F (levelField d j) := by
  have hT := lattice_stable d
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have hprim := (IsPrimitiveRoot.coe_units_iff.2 (rootSystem_isPrimitiveRoot D.L (j + 5)))
  refine isGalois_of_mem_nhds (levelSet_mem_nhds d hd j) ?_
  rintro g ⟨h1, h2, h3⟩ h
  refine ⟨referenceKernel_conj d hd h1 h, (mem_reductionKernel hT _ _).1
    (reductionKernel_conj hT _ ((mem_reductionKernel hT _ g).2 h2) h), ?_⟩
  set ζ : D.L := (rootSystem D.L (j + 5) : D.L)
  have hpow : (h⁻¹ ζ) ^ (2 ^ (j + 5)) = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨m, -, hm⟩ := hprim.eq_pow_of_pow_eq_one hpow
  have hg : g (h⁻¹ ζ) = h⁻¹ ζ := by
    rw [← hm, map_pow, h3]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg, ← AlgEquiv.mul_apply, mul_inv_cancel,
    AlgEquiv.one_apply]

end B0198.Moment
