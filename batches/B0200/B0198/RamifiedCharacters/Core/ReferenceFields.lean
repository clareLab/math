module

public import B0198.RamifiedCharacters.Core.GeneratingLift
import B0198.Arithmetic.Valuations
import B0198.RamifiedCharacters.Arithmetic.PowerClassBound
import Mathlib.FieldTheory.Galois.Infinite

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

section Units

variable {F : Type} [Field F] [NumberField F]

def primesAbove (K : Type) [Field K] [NumberField K] [Algebra F K]
    (S' : Finset (PrimeIdeal F)) : Set (PrimeIdeal K) :=
  {P | ∃ q ∈ S', P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) = q.asIdeal}

omit [NumberField F] in
theorem algebraMap_integers {K : Type} [Field K] [NumberField K] [Algebra F K] (x : 𝓞 F) :
    algebraMap F K (algebraMap (𝓞 F) F x) =
      algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) x) :=
  (IsScalarTower.algebraMap_apply (𝓞 F) F K x).symm.trans
    (IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K x)

theorem primesAbove_finite (K : Type) [Field K] [NumberField K] [Algebra F K]
    (S' : Finset (PrimeIdeal F)) : (primesAbove K S').Finite := by
  have hq : ∀ q : PrimeIdeal F, ∃ x : 𝓞 F, x ∈ q.asIdeal ∧ x ≠ 0 :=
    fun q => Submodule.exists_mem_ne_zero_of_ne_bot q.ne_bot
  choose x hx hx0 using hq
  have hne : ∀ q, algebraMap F K (algebraMap (𝓞 F) F (x q)) ≠ 0 := fun q =>
    (map_ne_zero _).2 fun h => hx0 q ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).1 h)
  refine (Set.Finite.biUnion (s := (S' : Set (PrimeIdeal F))) S'.finite_toSet
    fun q _ => finite_valuation_support (K := K) _ (hne q)).subset ?_
  rintro P ⟨q, hq, hP⟩
  refine Set.mem_biUnion hq ?_
  show P.valuation K (algebraMap F K (algebraMap (𝓞 F) F (x q))) ≠ 1
  have hmem : algebraMap (𝓞 F) (𝓞 K) (x q) ∈ P.asIdeal := by
    rw [← Ideal.mem_comap, hP]
    exact hx q
  rw [algebraMap_integers, Ne, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact not_not.2 hmem

variable {L : Type} [Field L] [Algebra F L]

theorem valuation_le_one_of_isSIntegral (K : IntermediateField F L) [NumberField K]
    (S' : Finset (PrimeIdeal F)) (P : PrimeIdeal K) (hP : P ∉ primesAbove K S') (z : K)
    (hz : IsSIntegral S' (z : L)) : P.valuation K z ≤ 1 := by
  obtain ⟨s, hs0, hsS, hint⟩ := hz
  have hw : IsIntegral ℤ (algebraMap F K (algebraMap (𝓞 F) F s) * z) := by
    refine (isIntegral_algHom_iff ((K.val : K →+* L).toIntAlgHom)
      (fun _ _ h => Subtype.ext h)).1 ?_
    convert hint using 1
    show ((algebraMap F K (algebraMap (𝓞 F) F s) * z : K) : L) = _
    rw [IntermediateField.coe_mul, IntermediateField.coe_algebraMap_apply]
  have hone : P.valuation K (algebraMap F K (algebraMap (𝓞 F) F s)) = 1 := by
    rw [algebraMap_integers, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hmem
    have hc : s ∈ P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) := Ideal.mem_comap.2 hmem
    let q : PrimeIdeal F := ⟨P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)), Ideal.comap_isPrime _ _,
      fun h => hs0 ((Submodule.eq_bot_iff _).1 h s hc)⟩
    exact hP ⟨q, hsS q hc, rfl⟩
  have h := IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := K) P
    (⟨_, hw⟩ : 𝓞 K)
  change P.valuation K (algebraMap F K (algebraMap (𝓞 F) F s) * z) ≤ 1 at h
  rwa [map_mul, hone, one_mul] at h

theorem ord_eq_zero_of_isSUnitOver (K : IntermediateField F L) [NumberField K]
    (S' : Finset (PrimeIdeal F)) (u : Kˣ) (hu : IsSUnitOver S' ((u : K) : L))
    (P : PrimeIdeal K) (hP : P ∉ primesAbove K S') : ord P u = 0 := by
  have h1 := valuation_le_one_of_isSIntegral K S' P hP u hu.2.1
  have e : (((u⁻¹ : Kˣ) : K) : L) = (((u : Kˣ) : K) : L)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, IntermediateField.coe_inv]
  have h2 := valuation_le_one_of_isSIntegral K S' P hP ((u⁻¹ : Kˣ) : K) (by rw [e]; exact hu.2.2)
  have h3 : P.valuation K (u : K) * P.valuation K ((u⁻¹ : Kˣ) : K) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h4 : P.valuation K (u : K) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : _) = P.valuation K (u : K) * P.valuation K ((u⁻¹ : Kˣ) : K) := h3.symm
      _ ≤ P.valuation K (u : K) * 1 := mul_le_mul' le_rfl h2
      _ = P.valuation K (u : K) := mul_one _
  rw [ord_valuation, WithZero.exp_eq_one, neg_eq_zero] at h4
  exact h4

theorem exists_fixing_unit_roots [IsAlgClosure F L] (K : IntermediateField F L)
    [FiniteDimensional F K] (S' : Finset (PrimeIdeal F)) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧ K ≤ E ∧
      ∀ g ∈ E.fixingSubgroup, ∀ y : L, y ^ 2 ∈ K → IsSUnitOver S' (y ^ 2) → g y = y := by
  have : NumberField K := NumberField.of_module_finite F K
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let T := (primesAbove_finite K S').toFinset
  have : Finite (powerClasses K 2 T) := (power_class_bound K 2 two_pos T T le_rfl).1
  choose x hx using fun c : powerClasses K 2 T => c.2
  choose r hr using fun c : powerClasses K 2 T =>
    IsAlgClosed.exists_pow_nat_eq (((x c : Kˣ) : K) : L) two_pos
  have : Finite (Set.range r) := (Set.finite_range r).to_subtype
  have : FiniteDimensional F (IntermediateField.adjoin F (Set.range r)) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  refine ⟨K ⊔ IntermediateField.adjoin F (Set.range r), inferInstance, le_sup_left, ?_⟩
  intro g hg y hy hU
  have hfix : ∀ z ∈ K ⊔ IntermediateField.adjoin F (Set.range r), g z = z := fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg z hz
  have hy0 : (⟨y ^ 2, hy⟩ : K) ≠ 0 := fun h => hU.1 (congrArg Subtype.val h)
  let u : Kˣ := Units.mk0 ⟨y ^ 2, hy⟩ hy0
  have hord : ∀ P : PrimeIdeal K, P ∉ T → (2 : ℤ) ∣ ord P u := by
    intro P hP
    rw [ord_eq_zero_of_isSUnitOver K S' u hU P
      (fun h => hP ((primesAbove_finite K S').mem_toFinset.2 h))]
    exact dvd_zero _
  let c : powerClasses K 2 T := ⟨QuotientGroup.mk u, u, rfl, hord⟩
  obtain ⟨t, ht⟩ := QuotientGroup.eq.1 (hx c).1
  have hval : (u : K) = (x c : K) * ((t : Kˣ) : K) ^ 2 := by
    have h := congrArg (fun w : Kˣ => (w : K)) ht
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul] at h
    rw [h, ← mul_assoc, Units.mul_inv, one_mul]
  have hy2 : y ^ 2 = (r c * (((t : Kˣ) : K) : L)) ^ 2 := by
    have h := congrArg (fun w : K => (w : L)) hval
    simp only [IntermediateField.coe_mul, IntermediateField.coe_pow] at h
    rw [mul_pow, hr c]
    exact h
  have hgr : g (r c) = r c :=
    hfix _ (le_sup_right (a := K) (IntermediateField.subset_adjoin F _ ⟨c, rfl⟩))
  have hgt : g (((t : Kˣ) : K) : L) = ((t : Kˣ) : K) := hfix _ (le_sup_left (b :=
    IntermediateField.adjoin F (Set.range r)) (t : K).2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy2 with h | h
  · rw [h, map_mul, hgr, hgt]
  · rw [h, map_neg, map_mul, hgr, hgt]

end Units

variable {D : Datum}

theorem finiteDimensional_residualField {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    FiniteDimensional D.F (residualField D T) := by
  have : IsGalois D.F D.L := {}
  exact (InfiniteGalois.isOpen_iff_finite (residualField D T)).1
    (isOpen_fixingSubgroup_residualField hT)

theorem referenceKernel_mem_nhds (d : LowDatum D)
    (hd : ∃ q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2),
      q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g) :
    referenceKernel d ∈ 𝓝 (1 : Gal(D.L/D.F)) := by
  have hT := lattice_stable d
  have spec := Classical.epsilon_spec hd
  have : FiniteDimensional D.F (residualField D d.lattice) := finiteDimensional_residualField hT
  obtain ⟨E, hE, -, hfix⟩ := exists_fixing_unit_roots (residualField D d.lattice) (enlargedSet D)
  have hroot : FiniteDimensional D.F
      (IntermediateField.adjoin D.F {squareRoot D.L (referenceClass d)}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hc1 : referenceCocycle d 1 = 0 := by
    have h : referenceCocycle d 1 = referenceCocycle d 1 + referenceCocycle d 1 := by
      have h' := spec.1.2.1 1 1
      rwa [mul_one, twistedAction_one] at h'
    calc referenceCocycle d 1 = (referenceCocycle d 1 + referenceCocycle d 1) -
          referenceCocycle d 1 := by abel
      _ = referenceCocycle d 1 - referenceCocycle d 1 := by rw [← h]
      _ = 0 := sub_self _
  have A1 : (reductionKernel hT 2 : Set Gal(D.L/D.F)) ∈ 𝓝 1 :=
    (isOpen_reductionKernel hT 2).mem_nhds (Subgroup.one_mem _)
  have A2 : ((IntermediateField.adjoin D.F {squareRoot D.L (referenceClass d)}).fixingSubgroup :
      Set Gal(D.L/D.F)) ∈ 𝓝 1 :=
    (IntermediateField.fixingSubgroup_isOpen _).mem_nhds (Subgroup.one_mem _)
  have A3 : {g : Gal(D.L/D.F) | referenceCocycle d g = 0} ∈ 𝓝 1 :=
    (spec.1.1.isOpen_fiber 0).mem_nhds hc1
  have A4 : ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F)) ∈ 𝓝 1 :=
    (isOpen_fixingSubgroup_residualField hT).mem_nhds (Subgroup.one_mem _)
  have A5 : (E.fixingSubgroup : Set Gal(D.L/D.F)) ∈ 𝓝 1 :=
    (IntermediateField.fixingSubgroup_isOpen E).mem_nhds (Subgroup.one_mem _)
  refine Filter.mem_of_superset (inter_mem (inter_mem (inter_mem (inter_mem A1 A2) A3) A4) A5) ?_
  rintro g ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨(mem_reductionKernel hT 2 g).1 h1, ?_, h3, h4, hfix g h5⟩
  have hg : g (squareRoot D.L (referenceClass d)) = squareRoot D.L (referenceClass d) :=
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 h2 _
      (IntermediateField.mem_adjoin_simple_self _ _)
  simp [quadraticCharacter, hg]

theorem finiteDimensional_referenceField (d : LowDatum D)
    (hd : ∃ q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2),
      q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g) :
    FiniteDimensional D.F (referenceField d) := by
  have : IsGalois D.F D.L := {}
  let H := Subgroup.closure (referenceKernel d)
  have hH : (H : Set Gal(D.L/D.F)) ∈ 𝓝 1 :=
    Filter.mem_of_superset (referenceKernel_mem_nhds d hd) Subgroup.subset_closure
  have hopen : IsOpen (H : Set Gal(D.L/D.F)) := Subgroup.isOpen_of_mem_nhds H hH
  have hclosed : IsClosed (H : Set Gal(D.L/D.F)) := Subgroup.isClosed_of_isOpen H hopen
  have h2 : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩
  apply (InfiniteGalois.isOpen_iff_finite (referenceField d)).1
  show IsOpen ((IntermediateField.fixedField H).fixingSubgroup : Set Gal(D.L/D.F))
  rw [h2]
  exact hopen

theorem zero_isLowColumn {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    IsLowColumn D T 0 := by
  refine ⟨IsLocallyConstant.const 0, fun g h => ?_, fun g h _ => rfl⟩
  show (0 : Residue D T 1) = 0 + residueAction D T 1 g 0
  rw [residueAction_zero_of_stable hT, add_zero]

noncomputable def zeroDatum (T : lowLattices D) : LowDatum D :=
  ⟨T, ⟨0, (lowColumns_spec ((lowLattices_spec D).1 T.1 T.2) 0).2
    (zero_isLowColumn ((lowLattices_spec D).1 T.1 T.2))⟩⟩

theorem zeroDatum_reference (T : lowLattices D) :
    ∃ q : SquareClass D.F × (Gal(D.L/D.F) → Residue D (zeroDatum T).lattice 2),
      q.2 ∈ representatives (zeroDatum T) 2 q.1 ∧
        ∀ g, residueMap D (zeroDatum T).lattice 2 1 (q.2 g) = (zeroDatum T).column g := by
  have hu : ∀ g, (0 : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L 1))).1 g ∈
      Lat D (zeroDatum T).lattice := fun _ => zero_mem _
  have sel : Submodule.Quotient.mk (0 : cocycles (B0198.Twists.twist D.ρ
      (quadraticCharacter D.L 1))) ∈ selmer D.L D.ρ D.S D.C 1 := by
    rw [Submodule.Quotient.mk_zero]
    exact zero_mem _
  refine ⟨(1, fun g => toResidue D (zeroDatum T).lattice 2 ⟨_, hu g⟩),
    reduction_mem_representatives (zeroDatum T) 2 sel hu, fun g => ?_⟩
  rw [residueMap_toResidue (by norm_num)]
  exact (toResidue_eq_zero_iff 1 _).2 (zero_mem _)

theorem lowLattices_nonempty (D : Datum) : ∃ T, T ∈ lowLattices D := by
  obtain ⟨T, hT, -⟩ := D.iso
  obtain ⟨T₀, h₀, -⟩ := (lowLattices_spec D).2 T hT
  exact ⟨T₀, h₀⟩

theorem liftableGenerating_of_lowGood (hS : D.S ⊆ enlargedSet D) {X : ℕ} (hX : 3 ≤ X)
    {a : SquareClass D.F} (ha : a ∈ LowGood D X) (hgen : IsGenerating D.L D.ρ D.S D.C a) :
    ∃ d : LowDatum D, liftableGenerating d X a := by
  obtain ⟨T₀, h₀⟩ := lowLattices_nonempty D
  have : FiniteDimensional D.F (referenceField (zeroDatum ⟨T₀, h₀⟩)) :=
    finiteDimensional_referenceField _ (zeroDatum_reference ⟨T₀, h₀⟩)
  exact exists_liftableGenerating hS ha hgen (largePrimes_nonempty hX ha (zeroDatum ⟨T₀, h₀⟩))

end B0198.Moment
