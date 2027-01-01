module

public import B0198.Moment.Means.ExtensionComposition
public import B0198.Moment.Means.RowModulus
public import B0198.RamifiedCharacters.Arithmetic.SplitPrimeTransfer
public import B0198.RamifiedCharacters.Arithmetic.AbsolutePrimeConjugacy
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField
open scoped Pointwise

abbrev trivialAction (G : Type*) [Monoid G] : DistribMulAction G (ZMod 2) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem homomorphism_inertia_eq_zero (htame : Local.TameGeneratorVanishing) (F L : Type)
    [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L] (p : PrimeIdeal F)
    (hp : (2 : 𝓞 F) ∉ p.asIdeal) {τ : Gal(L/F)} (hτ : τ ∈ (primeAbove L p).inertia Gal(L/F))
    (hmove : ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ y ≠ y) (z : Gal(L/F) → ZMod 2)
    (hz : IsLocallyConstant z) (hadd : ∀ g h, z (g * h) = z g + z h) (h0 : z τ = 0) :
    ∀ g ∈ (primeAbove L p).inertia Gal(L/F), z g = 0 := by
  let _ := trivialAction Gal(L/F)
  refine (htame F L p hp τ hτ hmove (ZMod 2) (ZModModule.isAddPGroup 2 (ZMod 2)) (fun x => ?_)
    (fun g _ => ⟨0, fun x => rfl⟩) z hz hadd h0).1
  have e : (MulAction.stabilizer Gal(L/F) x : Set Gal(L/F)) = Set.univ :=
    Set.eq_univ_of_forall fun g => MulAction.mem_stabilizer_iff.mpr rfl
  rw [e]
  exact isOpen_univ

variable {D : Datum}

abbrev extensionDistribAction (d : LowDatum D) {k : ℕ} (hk : 0 < k)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) :
    DistribMulAction Gal(D.L/D.F)
      (B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)) where
  smul g x := extensionAction d η f g x
  one_smul x := extensionAction_one d η hη f hf x
  mul_smul g h x := extensionAction_mul d hk η hη f hf g h x
  smul_zero g := extensionAction_zero d η f g
  smul_add g x y := extensionAction_add d η f g x y

theorem finiteDimensional_prefixField (d : LowDatum D) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hηl : ∀ i, IsLocallyConstant (η i)) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) (hfl : IsLocallyConstant f) :
    FiniteDimensional D.F (prefixField d η f) := by
  have : IsGalois D.F D.L := {}
  refine (InfiniteGalois.isOpen_iff_finite _).mp ?_
  rw [fixingSubgroup_prefixField d η hη hηl f hf hfl]
  exact isOpen_prefixKernel d η hη hηl f hf hfl

theorem isGalois_prefixField (d : LowDatum D) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hηl : ∀ i, IsLocallyConstant (η i)) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) (hfl : IsLocallyConstant f) :
    IsGalois D.F (prefixField d η f) := by
  have : IsGalois D.F D.L := {}
  refine (InfiniteGalois.normal_iff_isGalois _).mp ?_
  rw [fixingSubgroup_prefixField d η hη hηl f hf hfl]
  exact ⟨fun τ hτ σ => conj_mem_prefixKernel d η hη f hf hτ σ⟩

def primeBelow (K : IntermediateField D.F D.L) [NumberField K] (e : PrimeIdeal D.F) :
    PrimeIdeal K :=
  haveI := (B0198.RamifiedCharacters.primeAbove_spec (L := D.L) e).1
  haveI := (B0198.RamifiedCharacters.primeAbove_spec (L := D.L) e).2
  ⟨(primeAbove D.L e).under (𝓞 K), inferInstance,
    Ideal.IsIntegral.under_ne_bot _ (Ideal.ne_bot_of_liesOver_of_ne_bot e.ne_bot _)⟩

theorem liesOver_primeBelow (K : IntermediateField D.F D.L) [NumberField K]
    (e : PrimeIdeal D.F) : (primeAbove D.L e).LiesOver (primeBelow K e).asIdeal := ⟨rfl⟩

theorem primeBelow_liesOver (K : IntermediateField D.F D.L) [NumberField K]
    (e : PrimeIdeal D.F) : (primeBelow K e).asIdeal.LiesOver e.asIdeal := by
  have := (B0198.RamifiedCharacters.primeAbove_spec (L := D.L) e).2
  have := liesOver_primeBelow K e
  exact Ideal.LiesOver.tower_bot (primeAbove D.L e) _ e.asIdeal

theorem two_not_mem_primeBelow (K : IntermediateField D.F D.L) [NumberField K]
    {e : PrimeIdeal D.F} (he : (2 : 𝓞 D.F) ∉ e.asIdeal) :
    (2 : 𝓞 K) ∉ (primeBelow K e).asIdeal := by
  have := primeBelow_liesOver K e
  rwa [Ideal.mem_of_liesOver (primeBelow K e).asIdeal e.asIdeal, map_ofNat] at he

theorem smul_ideal_restriction (K : IntermediateField D.F D.L) (τ : Gal(D.L/K))
    (I : Ideal (𝓞 D.L)) : (K.fixingSubgroupEquiv.symm τ).1 • I = τ • I := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : ((K.fixingSubgroupEquiv.symm τ).1)⁻¹ • x = τ⁻¹ • x := by
    rw [← Subgroup.coe_inv, ← map_inv]
    exact RingOfIntegers.ext rfl
  rw [e]

theorem stabilizer_trivial_of_split (K : IntermediateField D.F D.L) [NumberField K]
    [IsGalois D.F K] {e : PrimeIdeal D.F} (hsplit : IsSplitIn K e) (σ : Gal(K/D.F))
    (hσ : σ • (primeBelow K e).asIdeal = (primeBelow K e).asIdeal) : σ = 1 := by
  have := isAlgClosure_intermediateField K
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) e
  obtain ⟨σ', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := D.F) (K₁ := K) (E := D.L) σ
  have key : ∀ x : 𝓞 K, x ∈ (primeBelow K e).asIdeal ↔
      (AlgEquiv.restrictNormalHom K σ')⁻¹ • x ∈ (primeBelow K e).asIdeal := by
    intro x
    conv_lhs => rw [← hσ]
    exact Ideal.mem_pointwise_smul_iff_inv_smul_mem
  have hl' : (σ' • primeAbove D.L e).LiesOver (primeBelow K e).asIdeal := by
    constructor
    ext x
    rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have ex : algebraMap (𝓞 K) (𝓞 D.L) (AlgEquiv.restrictNormalHom K σ'⁻¹ • x) =
        σ'⁻¹ • algebraMap (𝓞 K) (𝓞 D.L) x :=
      RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply K σ'⁻¹ x.val)
    rw [← ex, key x, map_inv]
    rfl
  obtain ⟨τ, hτ⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy K D.L (primeBelow K e)
    (σ' • primeAbove D.L e) (primeAbove D.L e) (hP.smul σ') hl' hP (liesOver_primeBelow K e)
  have hτ' : (K.fixingSubgroupEquiv.symm τ).1 ∈ K.fixingSubgroup :=
    (K.fixingSubgroupEquiv.symm τ).2
  have hstab : (K.fixingSubgroupEquiv.symm τ).1 * σ' ∈ decomposition D.L (.inl e) := by
    change _ ∈ MulAction.stabilizer Gal(D.L/D.F) (primeAbove D.L e)
    rw [MulAction.mem_stabilizer_iff, mul_smul, smul_ideal_restriction, hτ]
  have hσK : σ' ∈ K.fixingSubgroup := by
    have h := K.fixingSubgroup.mul_mem (inv_mem hτ') (hsplit _ hstab)
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at h
  rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]
  exact hσK

theorem smul_eq_restriction (K : IntermediateField D.F D.L) {g : Gal(D.L/D.F)}
    (hg : g ∈ K.fixingSubgroup) (x : 𝓞 D.L) :
    (K.fixingSubgroupEquiv ⟨g, hg⟩) • x = g • x := RingOfIntegers.ext rfl

theorem character_selTau_ne_zero (htame : Local.TameGeneratorVanishing)
    (K : IntermediateField D.F D.L) [NumberField K]
    {e : PrimeIdeal D.F} (he : (2 : 𝓞 D.F) ∉ e.asIdeal) (χ : Gal(D.L/K) → ZMod 2)
    (hχl : IsLocallyConstant χ) (hχa : ∀ g h, χ (g * h) = χ g + χ h)
    (hχ : ∀ P : Ideal (𝓞 D.L), P.IsPrime → P.LiesOver (primeBelow K e).asIdeal →
      ∃ g ∈ P.inertia Gal(D.L/K), χ g ≠ 0)
    (h : selTau D.L e ∈ K.fixingSubgroup) :
    χ (K.fixingSubgroupEquiv ⟨selTau D.L e, h⟩) ≠ 0 := by
  have := isAlgClosure_intermediateField K
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) e
  have hl' := liesOver_primeBelow K e
  obtain ⟨hQ, hlQ⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) (primeBelow K e)
  obtain ⟨hsI, a, y, hy, hmove⟩ := selTau_spec (L := D.L) e he
  have hsI' : K.fixingSubgroupEquiv ⟨selTau D.L e, h⟩ ∈
      (primeAbove D.L e).inertia Gal(D.L/K) := by
    rw [Ideal.mem_inertia] at hsI ⊢
    intro x
    rw [smul_eq_restriction K h x]
    exact hsI x
  obtain ⟨σ, hσ⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy K D.L (primeBelow K e)
    (primeAbove D.L e) (primeAbove D.L (primeBelow K e)) hP hl' hQ hlQ
  have hτ : σ * K.fixingSubgroupEquiv ⟨selTau D.L e, h⟩ * σ⁻¹ ∈
      (primeAbove D.L (primeBelow K e)).inertia Gal(D.L/K) := by
    rw [← hσ, Ideal.inertia_smul]
    exact ⟨_, hsI', rfl⟩
  have hmv : ∃ a : K, ∃ y : D.L, y ^ 2 = algebraMap K D.L a ∧
      (σ * K.fixingSubgroupEquiv ⟨selTau D.L e, h⟩ * σ⁻¹) y ≠ y := by
    refine ⟨algebraMap D.F K a, σ y, ?_, ?_⟩
    · calc (σ y) ^ 2 = σ (y ^ 2) := (map_pow σ y 2).symm
        _ = σ (algebraMap D.F D.L a) := by rw [hy]
        _ = σ (algebraMap K D.L (algebraMap D.F K a)) := by
          rw [← IsScalarTower.algebraMap_apply]
        _ = algebraMap K D.L (algebraMap D.F K a) := σ.commutes _
    · intro h'
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
        at h'
      exact hmove (σ.injective h')
  intro h0
  have hz := homomorphism_inertia_eq_zero htame K D.L (primeBelow K e)
    (two_not_mem_primeBelow K he) hτ hmv χ hχl hχa (by
      rw [hχa, hχa, h0, add_zero, ← hχa, mul_inv_cancel]
      exact homomorphism_one χ hχa)
  obtain ⟨g, hg, hne⟩ := hχ _ hQ hlQ
  exact hne (hz g hg)

end B0198.Moment.Means
