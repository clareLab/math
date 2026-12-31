module

public import B0198.Moment.Means.CharacterCount
public import B0198.Moment.Means.SplitSections
public import B0198.Moment.Means.DecompositionColours
public import B0198.RamifiedCharacters.Descent.RestrictionBound
public import B0198.RamifiedCharacters.Descent.SeparatingEvaluations
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteRestriction

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField
open B0198.RamifiedCharacters (Binary binaryCocycles binaryCharacters conjugates absoluteInertia)

variable {D : Datum}

theorem residueAction_neg (d : LowDatum D) (g : Gal(D.L/D.F)) (x : Residue D d.lattice 1) :
    residueAction D d.lattice 1 g (-x) = -residueAction D d.lattice 1 g x := by
  rw [eq_neg_iff_add_eq_zero, ← residueAction_add (lowLattice_stable d), neg_add_cancel,
    residueAction_zero (lowLattice_stable d)]

def tameCocycles (d : LowDatum D) (Z : Set (PrimeIdeal D.F)) :
    AddSubgroup (Gal(D.L/D.F) → Residue D d.lattice 1) where
  carrier := {z | IsLocallyConstant z ∧
    (∀ g h, z (g * h) = z g + residueAction D d.lattice 1 g (z h)) ∧
    ∀ g ∈ tameGenerators D Z, z g = 0}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun g h => by
    simp [residueAction_zero (lowLattice_stable d)], fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha, ca, ta⟩ ⟨hb, cb, tb⟩
    refine ⟨IsLocallyConstant.comp₂ ha hb (· + ·), fun g h => ?_, fun g hg => ?_⟩
    · simp only [Pi.add_apply, ca, cb, residueAction_add (lowLattice_stable d)]
      abel
    · simp [ta g hg, tb g hg]
  neg_mem' := by
    rintro a ⟨ha, ca, ta⟩
    refine ⟨ha.comp Neg.neg, fun g h => ?_, fun g hg => ?_⟩
    · simp only [Pi.neg_apply, ca, residueAction_neg]
      abel
    · simp [ta g hg]

def tameCharacters (Z : Set (PrimeIdeal D.F)) : AddSubgroup (Gal(D.L/D.F) → ZMod 2) where
  carrier := {z | IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + z h) ∧
    ∀ g ∈ tameGenerators D Z, z g = 0}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun g h => by simp, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha, ca, ta⟩ ⟨hb, cb, tb⟩
    refine ⟨IsLocallyConstant.comp₂ ha hb (· + ·), fun g h => ?_, fun g hg => ?_⟩
    · simp only [Pi.add_apply, ca, cb]
      abel
    · simp [ta g hg, tb g hg]
  neg_mem' := by
    rintro a ⟨ha, ca, ta⟩
    refine ⟨ha.comp Neg.neg, fun g h => ?_, fun g hg => ?_⟩
    · simp only [Pi.neg_apply, ca]
      abel
    · simp [ta g hg]

abbrev residueDistribAction (d : LowDatum D) :
    DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1) where
  smul g x := residueAction D d.lattice 1 g x
  one_smul x := residueAction_one (lowLattice_stable d) 1 x
  mul_smul g h x := residueAction_mul (lowLattice_stable d) 1 g h x
  smul_zero g := residueAction_zero (lowLattice_stable d) 1 g
  smul_add g x y := residueAction_add (lowLattice_stable d) 1 g x y

theorem finiteDimensional_residualField (d : LowDatum D) :
    FiniteDimensional D.F (residualField D d.lattice) := by
  have : IsGalois D.F D.L := {}
  refine (InfiniteGalois.isOpen_iff_finite _).mp ?_
  rw [fixingSubgroup_residualField (lowLattice_isStable d)]
  exact isOpen_residueKernel (lowLattice_isStable d)

theorem tameCocycle_conj (hbig : Arith.IsEnlargedAll) (htame : Local.TameGeneratorVanishing)
    (d : LowDatum D) {z : Gal(D.L/D.F) → Residue D d.lattice 1} (hz : z ∈ tameCocycles d ∅)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (k g : Gal(D.L/D.F))
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) : z (k * g * k⁻¹) = 0 := by
  let _ := residueDistribAction d
  have : Finite (Residue D d.lattice 1) := residue_finite (lowLattice_isStable d)
  have hodd := odd_of_not_mem_enlargedSet hbig hq
  have hS : q ∉ D.S := fun h => hq ((hbig D).1 h)
  have htriv : ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∀ x : Residue D d.lattice 1,
      g • x = x := fun g hg x =>
    (mem_residueKernel_iff (lowLattice_stable d) g).mp
      (inertia_le_residueKernel d q hS g hg) x
  have hopen : ∀ x : Residue D d.lattice 1,
      IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)) := fun x =>
    Subgroup.isOpen_mono (H₁ := residueKernel (lowLattice_stable d))
      (fun g hg => MulAction.mem_stabilizer_iff.mpr
        ((mem_residueKernel_iff (lowLattice_stable d) g).mp hg x))
      (isOpen_residueKernel (lowLattice_isStable d))
  obtain ⟨hzl, hzc, hzt⟩ := hz
  have hτ := selTau_spec (L := D.L) q hodd
  exact (htame D.F D.L q hodd (selTau D.L q) hτ.1 hτ.2 (Residue D d.lattice 1)
    (ZModModule.isAddPGroup 2 _) hopen (fun g hg => ⟨0, fun x => by
      rw [pow_zero, pow_one]
      exact htriv g hg x⟩) z hzl hzc
    (hzt _ ⟨q, hq, Set.notMem_empty q, hodd, rfl⟩)).2 htriv k g hg

theorem finite_tameCocycles_empty (hbig : Arith.IsEnlargedAll)
    (htame : Local.TameGeneratorVanishing) (d : LowDatum D) : Finite (tameCocycles d ∅) := by
  classical
  let _ : TopologicalSpace Binary := ⊥
  have _ : DiscreteTopology Binary := ⟨rfl⟩
  let _ : TopologicalSpace (Residue D d.lattice 1) := ⊥
  have _ : DiscreteTopology (Residue D d.lattice 1) := ⟨rfl⟩
  have : Finite (Residue D d.lattice 1) := residue_finite (lowLattice_isStable d)
  have : IsGalois D.F D.L := {}
  set K₀ := residualField D d.lattice
  have : FiniteDimensional D.F K₀ := finiteDimensional_residualField d
  have : NumberField K₀ := numberField_intermediateField K₀
  let ρ : Gal(D.L/D.F) → Residue D d.lattice 1 →+ Residue D d.lattice 1 := fun g =>
    { toFun := residueAction D d.lattice 1 g
      map_zero' := residueAction_zero (lowLattice_stable d) 1 g
      map_add' := residueAction_add (lowLattice_stable d) 1 g }
  let T : Set Gal(D.L/D.F) := conjugates (absoluteInertia (enlargedSet D) (primeAbove D.L))
  have hopen : IsOpen (K₀.fixingSubgroup : Set Gal(D.L/D.F)) := by
    rw [fixingSubgroup_residualField (lowLattice_isStable d)]
    exact isOpen_residueKernel (lowLattice_isStable d)
  have : Finite (Gal(D.L/D.F) ⧸ K₀.fixingSubgroup) := Subgroup.quotient_finite_of_isOpen _ hopen
  have : Fintype (Gal(D.L/D.F) ⧸ K₀.fixingSubgroup) := Fintype.ofFinite _
  let S : Finset Gal(D.L/D.F) :=
    Finset.univ.image fun q : Gal(D.L/D.F) ⧸ K₀.fixingSubgroup => q.out
  have hS : ∀ g, ∃ r ∈ S, ∃ k : K₀.fixingSubgroup, g = r * k.val := by
    intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K₀.fixingSubgroup g
    refine ⟨(QuotientGroup.mk g : Gal(D.L/D.F) ⧸ K₀.fixingSubgroup).out,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), h⁻¹, ?_⟩
    rw [hh, Subgroup.coe_inv, mul_inv_cancel_right]
  have hk : ∀ k : K₀.fixingSubgroup, ∀ v, ρ k v = v := by
    intro k v
    have hk' : (k : Gal(D.L/D.F)) ∈ residueKernel (lowLattice_stable d) := by
      rw [← fixingSubgroup_residualField (lowLattice_isStable d)]
      exact k.2
    exact (mem_residueKernel_iff (lowLattice_stable d) k).mp hk' v
  let HK := binaryCocycles (fun _ : K₀.fixingSubgroup => AddMonoidHom.id (Residue D d.lattice 1))
    (Subtype.val ⁻¹' T)
  have hR := (B0198.RamifiedCharacters.absolute_restriction D.F D.L K₀ (enlargedSet D)
    (primeAbove D.L) ∅ (primesAbove K₀ (enlargedSet D)) (Finset.empty_subset _)
    (fun p => B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p)
    (fun p hp q hq => mem_primesAbove.mpr ⟨p, hp, hq⟩)).1
  have : Finite (Residue D d.lattice 1 →+ ZMod 2) := Finite.of_injective _ DFunLike.coe_injective
  have hHK : Finite HK := by
    let ι : HK → (Residue D d.lattice 1 →+ ZMod 2) → binaryCharacters
        (Subtype.val ⁻¹' conjugates (absoluteInertia (enlargedSet D) (primeAbove D.L)) :
          Set K₀.fixingSubgroup) := fun z l =>
      ⟨fun k => l (z.1 k), continuous_of_discreteTopology.comp z.2.1, fun g h => by
        dsimp only
        rw [z.2.2.1 g h, AddMonoidHom.id_apply, map_add], fun g hg => by
        dsimp only
        rw [z.2.2.2.2 g hg, map_zero]⟩
    refine Finite.of_injective ι fun z z' h => ?_
    apply Subtype.ext
    funext k
    refine eq_of_forall_character fun l => ?_
    have := congrArg Subtype.val (congrFun h l)
    exact congrFun this k
  have hfin := (B0198.RamifiedCharacters.cocycle_restriction_bound ρ T K₀.fixingSubgroup S hk hS
    hHK).1
  refine Finite.of_injective (fun z : tameCocycles d ∅ =>
    (⟨z.1, ?_⟩ : binaryCocycles ρ T)) fun z z' h => by
      have e := congrArg Subtype.val h
      exact Subtype.ext e
  obtain ⟨hzl, hzc, hzt⟩ := z.2
  refine ⟨hzl.continuous, hzc, fun g => ?_, ?_⟩
  · rw [two_smul]
    exact residue_add_self _
  · rintro u ⟨k, t, ⟨q, hq, ht⟩, rfl⟩
    exact tameCocycle_conj hbig htame d z.2 hq k t ht

theorem card_tameCocycles_le (hbig : Arith.IsEnlargedAll) (htame : Local.TameGeneratorVanishing)
    (d : LowDatum D) (Z : Finset (PrimeIdeal D.F)) :
    Finite (tameCocycles d (Z : Set (PrimeIdeal D.F))) ∧
      Nat.card (tameCocycles d (Z : Set (PrimeIdeal D.F))) ≤
        Nat.card (Residue D d.lattice 1) ^ Z.card * Nat.card (tameCocycles d ∅) := by
  classical
  have : Finite (tameCocycles d ∅) := finite_tameCocycles_empty hbig htame d
  have : Finite (Residue D d.lattice 1) := residue_finite (lowLattice_isStable d)
  let H := tameCocycles d (Z : Set (PrimeIdeal D.F))
  let φ : H → ({q // q ∈ Z} → Residue D d.lattice 1) := fun z q => z.1 (selTau D.L q.1)
  let s : ({q // q ∈ Z} → Residue D d.lattice 1) → H := fun v =>
    if h : ∃ z, φ z = v then h.choose else 0
  have hs : ∀ z, φ (s (φ z)) = φ z := fun z => by
    have h : ∃ z', φ z' = φ z := ⟨z, rfl⟩
    simp only [s, dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  have hmem : ∀ z : H, z.1 - (s (φ z)).1 ∈ tameCocycles d ∅ := by
    intro z
    obtain ⟨h1, h2, -⟩ := H.sub_mem z.2 (s (φ z)).2
    refine ⟨h1, h2, ?_⟩
    rintro g ⟨q, hq, -, hodd, rfl⟩
    by_cases hqZ : q ∈ Z
    · have e := congrFun (hs z) ⟨q, hqZ⟩
      rw [Pi.sub_apply]
      exact sub_eq_zero.mpr e.symm
    · have h3 := z.2.2.2 _ ⟨q, hq, hqZ, hodd, rfl⟩
      have h4 := (s (φ z)).2.2.2 _ ⟨q, hq, hqZ, hodd, rfl⟩
      simp only [Pi.sub_apply, h3, h4, sub_self]
  let ψ : H → ({q // q ∈ Z} → Residue D d.lattice 1) × tameCocycles d ∅ := fun z =>
    (φ z, ⟨z.1 - (s (φ z)).1, hmem z⟩)
  have hψ : Function.Injective ψ := by
    intro z z' h
    simp only [ψ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' := congrArg Subtype.val h2
    simp only at h2'
    rw [h1] at h2'
    exact Subtype.ext (sub_left_injective h2')
  have hfin : Finite H := Finite.of_injective ψ hψ
  refine ⟨hfin, ?_⟩
  calc Nat.card H ≤ Nat.card (({q // q ∈ Z} → Residue D d.lattice 1) × tameCocycles d ∅) :=
        Nat.card_le_card_of_injective ψ hψ
    _ = _ := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := {q // q ∈ Z}),
          Fintype.card_coe]

theorem card_tameCharacters_le (hbig : Arith.IsEnlargedAll) (htame : Local.TameGeneratorVanishing)
    (Z : Finset (PrimeIdeal D.F)) :
    Finite (tameCharacters (D := D) (Z : Set (PrimeIdeal D.F))) ∧
      Nat.card (tameCharacters (D := D) (Z : Set (PrimeIdeal D.F))) ≤
        2 ^ Z.card * Nat.card (B0198.RamifiedCharacters.powerClasses D.F 2 (enlargedSet D)) := by
  classical
  let _ : TopologicalSpace Binary := ⊥
  have _ : DiscreteTopology Binary := ⟨rfl⟩
  have hb := B0198.RamifiedCharacters.absolute_character_bound D.F D.L (enlargedSet D)
    (enlargedSet D ∪ Z) (primeAbove D.L) Finset.subset_union_left
    fun p => B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  have : Finite (binaryCharacters (absoluteInertia (enlargedSet D ∪ Z) (primeAbove D.L))) := hb.1
  let ι : tameCharacters (D := D) (Z : Set (PrimeIdeal D.F)) →
      binaryCharacters (absoluteInertia (enlargedSet D ∪ Z) (primeAbove D.L)) := fun z =>
    ⟨z.1, z.2.1.continuous, z.2.2.1, by
      rintro g ⟨q, hq, hg⟩
      rw [Finset.mem_union, not_or] at hq
      have hodd := odd_of_not_mem_enlargedSet hbig hq.1
      have hτ := selTau_spec (L := D.L) q hodd
      exact homomorphism_inertia_eq_zero htame D.F D.L q hodd hτ.1 hτ.2 z.1 z.2.1 z.2.2.1
        (z.2.2.2 _ ⟨q, hq.1, hq.2, hodd, rfl⟩) g hg⟩
  have hι : Function.Injective ι := fun z z' h => by
    have e := congrArg Subtype.val h
    exact Subtype.ext e
  refine ⟨Finite.of_injective ι hι, ?_⟩
  calc Nat.card (tameCharacters (D := D) (Z : Set (PrimeIdeal D.F)))
      ≤ Nat.card (binaryCharacters (absoluteInertia (enlargedSet D ∪ Z) (primeAbove D.L))) :=
        Nat.card_le_card_of_injective ι hι
    _ ≤ _ := hb.2
    _ ≤ _ := by
        refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [Finset.union_sdiff_left]
        exact Finset.card_le_card Finset.sdiff_subset

theorem two_pow_card_separatingSet_le (hbig : Arith.IsEnlargedAll)
    (htame : Local.TameGeneratorVanishing) (d : LowDatum D) (Z : Finset (PrimeIdeal D.F)) :
    2 ^ (separatingSet d (Z : Set (PrimeIdeal D.F))).card ≤
      Nat.card (tameCocycles d (Z : Set (PrimeIdeal D.F))) *
        Nat.card (tameCharacters (D := D) (Z : Set (PrimeIdeal D.F))) := by
  classical
  obtain ⟨h1f, -⟩ := card_tameCocycles_le hbig htame d Z
  obtain ⟨h2f, -⟩ := card_tameCharacters_le (D := D) hbig htame Z
  obtain ⟨E₁, hE₁, hs₁⟩ := B0198.RamifiedCharacters.separating_evaluations
    (tameCocycles d (Z : Set (PrimeIdeal D.F))) h1f
  obtain ⟨E₂, hE₂, hs₂⟩ := B0198.RamifiedCharacters.separating_evaluations
    (tameCharacters (D := D) (Z : Set (PrimeIdeal D.F))) h2f
  have hsep : IsSeparating d (Z : Set (PrimeIdeal D.F)) ↑(E₁ ∪ E₂) := by
    refine ⟨fun z hzl hzc hzt hzE => ?_, fun z hzl hzc hzt hzE => ?_⟩
    · exact hs₁ z ⟨hzl, hzc, hzt⟩ fun g hg => hzE g (Finset.mem_union_left _ hg)
    · exact hs₂ z ⟨hzl, hzc, hzt⟩ fun g hg => hzE g (Finset.mem_union_right _ hg)
  have hex : ∃ n, ∃ E : Finset Gal(D.L/D.F), IsSeparating d (Z : Set (PrimeIdeal D.F)) ↑E ∧
      E.card = n := ⟨_, _, hsep, rfl⟩
  obtain ⟨E', hE', hcard⟩ := Nat.find_spec hex
  have hmin : ∃ E : Finset Gal(D.L/D.F), IsSeparating d (Z : Set (PrimeIdeal D.F)) ↑E ∧
      ∀ E'' : Finset Gal(D.L/D.F), IsSeparating d (Z : Set (PrimeIdeal D.F)) ↑E'' →
        E.card ≤ E''.card :=
    ⟨E', hE', fun E'' h => hcard ▸ Nat.find_min' hex ⟨E'', h, rfl⟩⟩
  have hspec := Classical.epsilon_spec hmin
  have hle : (separatingSet d (Z : Set (PrimeIdeal D.F))).card ≤ (E₁ ∪ E₂).card :=
    hspec.2 _ hsep
  calc 2 ^ (separatingSet d (Z : Set (PrimeIdeal D.F))).card ≤ 2 ^ (E₁ ∪ E₂).card :=
        Nat.pow_le_pow_right (by norm_num) hle
    _ ≤ 2 ^ (E₁.card + E₂.card) :=
        Nat.pow_le_pow_right (by norm_num) (Finset.card_union_le _ _)
    _ = 2 ^ E₁.card * 2 ^ E₂.card := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul hE₁ hE₂

end B0198.Moment.Means
