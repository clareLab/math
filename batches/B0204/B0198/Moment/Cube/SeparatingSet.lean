module

public import B0198.Moment.Cube.ResidueKernel
public import B0198.Moment.Cube.QuadraticBits
public import B0198.Moment.Local.Conditions
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCohomologyBound
public import B0198.RamifiedCharacters.Arithmetic.GaloisCompletion
public import B0198.RamifiedCharacters.Descent.RestrictionBound
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField Topology
open scoped Pointwise

theorem two_nsmul_eq_zero_of_module {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    2 • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_smul]

variable {D : Datum}

open scoped Classical in
theorem vanish_conjugates (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hS : IsEnlargedSet D (enlargedSet D)) (Z : Finset (PrimeIdeal D.F)) {M : Type}
    [AddCommGroup M] [Finite M] [DistribMulAction Gal(D.L/D.F) M] (h2 : IsAddPGroup 2 M)
    (hopen : ∀ x : M, IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)))
    (htriv : ∀ q : PrimeIdeal D.F, q ∉ D.S →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∀ x : M, g • x = x)
    (z : Gal(D.L/D.F) → M) (hz : IsLocallyConstant z)
    (hc : ∀ g h, z (g * h) = z g + g • z h) (ht : ∀ g ∈ tameGenerators D ↑Z, z g = 0) :
    ∀ u ∈ B0198.RamifiedCharacters.conjugates (B0198.RamifiedCharacters.absoluteInertia
      (enlargedSet D ∪ Z) (fun p => primeAbove D.L p)), z u = 0 := by
  rintro u ⟨k, τ, ⟨q, hq, hτ⟩, rfl⟩
  rw [Finset.mem_union, not_or] at hq
  have hq2 := odd_of_not_mem_enlargedSet hS hq.1
  have hqS : q ∉ D.S := fun h => hq.1 (hS.1 h)
  obtain ⟨hin, hmove⟩ := selTau_spec (L := D.L) q hq2
  have h0 : z (selTau D.L q) = 0 :=
    ht _ ⟨q, hq.1, fun h => hq.2 (Finset.mem_coe.mp h), hq2, rfl⟩
  exact (hTame D.F D.L q hq2 _ hin hmove M h2 hopen
    (fun g hg => ⟨0, fun x => by simpa using htriv q hqS g hg x⟩) z hz hc h0).2
    (htriv q hqS) k τ hτ

open scoped Classical in
theorem finite_crossed (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hS : IsEnlargedSet D (enlargedSet D)) (Z : Finset (PrimeIdeal D.F)) {M : Type}
    [AddCommGroup M] [Module (ZMod 2) M] [Finite M] [DistribMulAction Gal(D.L/D.F) M]
    (hK : ∃ E : IntermediateField D.F D.L, FiniteDimensional D.F E ∧
      ∀ k ∈ E.fixingSubgroup, ∀ x : M, k • x = x)
    (htriv : ∀ q : PrimeIdeal D.F, q ∉ D.S →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∀ x : M, g • x = x) :
    {z : Gal(D.L/D.F) → M | IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + g • z h) ∧
      ∀ g ∈ tameGenerators D ↑Z, z g = 0}.Finite := by
  obtain ⟨E, hE, hEtriv⟩ := hK
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have : IsTopologicalAddGroup M :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  let _ : TopologicalSpace B0198.RamifiedCharacters.Binary := ⊥
  have : DiscreteTopology B0198.RamifiedCharacters.Binary := ⟨rfl⟩
  have : NumberField E := NumberField.of_module_finite D.F E
  have : Finite (Gal(D.L/D.F) ⧸ E.fixingSubgroup) := by
    apply E.fixingSubgroup.index_ne_zero_iff_finite.mp
    rw [← E.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have h2 : IsAddPGroup 2 M := fun x => ⟨1, by rw [pow_one]; exact two_nsmul_eq_zero_of_module x⟩
  have hopen : ∀ x : M, IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)) :=
    fun x => Subgroup.isOpen_mono (fun k hk => MulAction.mem_stabilizer_iff.mpr (hEtriv k hk x))
      E.fixingSubgroup_isOpen
  obtain ⟨S, -, reps⟩ := B0198.RamifiedCharacters.finite_transversal E.fixingSubgroup
  let A := enlargedSet D ∪ Z
  let P : PrimeIdeal D.F → Ideal (𝓞 D.L) := fun p => primeAbove D.L p
  have over : ∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal := fun p =>
    B0198.RamifiedCharacters.primeAbove_spec p
  let Tq := (B0198.RamifiedCharacters.finite_primes_above (E := E) A).toFinset
  obtain ⟨Hfin, -⟩ := B0198.RamifiedCharacters.absolute_restriction D.F D.L E A P Tq Tq
    subset_rfl over (fun p hp q hq =>
      (B0198.RamifiedCharacters.finite_primes_above (E := E) A).mem_toFinset.mpr ⟨p, hp, hq⟩)
  let T₀ : Set E.fixingSubgroup := Subtype.val ⁻¹' B0198.RamifiedCharacters.conjugates
    (B0198.RamifiedCharacters.absoluteInertia A P)
  let f : B0198.RamifiedCharacters.binaryCocycles (fun _ : E.fixingSubgroup =>
      AddMonoidHom.id M) T₀ →
      (Module.Dual (ZMod 2) M → B0198.RamifiedCharacters.binaryCharacters T₀) := fun z l =>
    ⟨fun k => l (z.1 k), (continuous_of_discreteTopology (f := fun x : M => l x)).comp
      z.property.1, fun g h => by
        change l (z.1 (g * h)) = l (z.1 g) + l (z.1 h)
        rw [z.property.2.1 g h, AddMonoidHom.id_apply, map_add],
      fun g hg => by
        change l (z.1 g) = 0
        rw [z.property.2.2.2 g hg, map_zero]⟩
  have hinj : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    funext k
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) (z.1 k - w.1 k)).mp
    intro l
    have e : l (z.1 k) = l (w.1 k) := congrArg (fun c => c.1 k) (congrFun h l)
    rw [map_sub, e, sub_self]
  have : Finite (Module.Dual (ZMod 2) M) :=
    Finite.of_injective (fun l : Module.Dual (ZMod 2) M => (l : M → ZMod 2))
      DFunLike.coe_injective
  have hH := Finite.of_injective f hinj
  let ρ : Gal(D.L/D.F) → M →+ M := fun g =>
    { toFun := fun x => g • x, map_zero' := smul_zero g, map_add' := smul_add g }
  obtain ⟨cfin, -⟩ := B0198.RamifiedCharacters.cocycle_restriction_bound ρ
    (B0198.RamifiedCharacters.conjugates (B0198.RamifiedCharacters.absoluteInertia A P))
    E.fixingSubgroup S (fun k v => hEtriv k.1 k.2 v) reps hH
  refine ((Set.finite_coe_iff (s := (B0198.RamifiedCharacters.binaryCocycles ρ
    (B0198.RamifiedCharacters.conjugates (B0198.RamifiedCharacters.absoluteInertia A P)) :
      Set (Gal(D.L/D.F) → M)))).mp cfin).subset ?_
  rintro z ⟨hz, hc, ht⟩
  exact ⟨hz.continuous, hc, fun g => two_nsmul_eq_zero_of_module (z g),
    vanish_conjugates hTame hS Z h2 hopen htriv z hz hc ht⟩

theorem exists_finset_separating {W : Type} [Zero W] (V : Set (Gal(D.L/D.F) → W))
    (hV : V.Finite) : ∃ E : Finset Gal(D.L/D.F), ∀ z ∈ V, (∀ g ∈ E, z g = 0) → z = 0 := by
  classical
  have key : ∀ z : Gal(D.L/D.F) → W, ∃ g : Gal(D.L/D.F), z ≠ 0 → z g ≠ 0 := by
    intro z
    by_cases h : z = 0
    · exact ⟨1, fun h' => absurd h h'⟩
    · obtain ⟨g, hg⟩ := Function.ne_iff.mp h
      exact ⟨g, fun _ => hg⟩
  choose w hw using key
  refine ⟨hV.toFinset.image w, fun z hz hE => ?_⟩
  by_contra h
  exact hw z h (hE _ (Finset.mem_image_of_mem w (hV.mem_toFinset.mpr hz)))

open scoped Classical in
theorem exists_isSeparating (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D) (Z : Finset (PrimeIdeal D.F)) :
    ∃ E : Finset Gal(D.L/D.F), IsSeparating d ↑Z ↑E := by
  have hT := lowLattice_isStable d
  have hfin : Finite (Residue D d.lattice 1) := residue_finite hT
  let act : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice 1) :=
    { smul := residueAction D d.lattice 1
      one_smul := residueAction_one hT.2 1
      mul_smul := residueAction_mul hT.2 1
      smul_zero := fun g => map_zero (residueHom hT.2 1 g)
      smul_add := residueAction_add hT.2 1 }
  have hK1 : ∃ E : IntermediateField D.F D.L, FiniteDimensional D.F E ∧
      ∀ k ∈ E.fixingSubgroup, ∀ x : Residue D d.lattice 1, k • x = x := by
    have nhd : (residueKernel hT.2 : Set Gal(D.L/D.F)) ∈ 𝓝 1 :=
      (isOpen_residueKernel hT).mem_nhds (residueKernel hT.2).one_mem
    obtain ⟨E, fin, hE⟩ := (krullTopology_mem_nhds_one_iff D.F D.L _).mp nhd
    exact ⟨E, fin, fun k hk x => (mem_residueKernel_iff hT.2 k).mp (hE hk) x⟩
  have htriv1 : ∀ q : PrimeIdeal D.F, q ∉ D.S →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), ∀ x : Residue D d.lattice 1, g • x = x := by
    intro q hq g hg x
    obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
    refine (mem_residueKernel_iff hT.2 g).mp (fun y _ => ?_) x
    rw [D.unram q hq _ hP hl g hg, one_apply_eq_self, sub_self]
    exact zero_mem _
  obtain ⟨E1, hE1⟩ := exists_finset_separating _ (finite_crossed hTame hS Z hK1 htriv1)
  let triv : DistribMulAction Gal(D.L/D.F) (ZMod 2) :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  have hK2 : ∃ E : IntermediateField D.F D.L, FiniteDimensional D.F E ∧
      ∀ k ∈ E.fixingSubgroup, ∀ x : ZMod 2, k • x = x :=
    ⟨⊥, inferInstance, fun _ _ _ => rfl⟩
  obtain ⟨E2, hE2⟩ := exists_finset_separating _
    (finite_crossed (M := ZMod 2) hTame hS Z hK2 (fun _ _ _ _ _ => rfl))
  refine ⟨E1 ∪ E2, fun z hz hc ht hE => hE1 z ⟨hz, hc, ht⟩ fun g hg =>
    hE g (Finset.mem_coe.mpr (Finset.mem_union_left _ hg)), fun z hz hc ht hE =>
    hE2 z ⟨hz, hc, ht⟩ fun g hg => hE g (Finset.mem_coe.mpr (Finset.mem_union_right _ hg))⟩

theorem isSeparating_separatingSet (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D) (Z : Finset (PrimeIdeal D.F)) :
    IsSeparating d ↑Z ↑(separatingSet d ↑Z) := by
  classical
  have hex : ∃ n, ∃ E : Finset Gal(D.L/D.F), IsSeparating d ↑Z ↑E ∧ E.card = n := by
    obtain ⟨E, hE⟩ := exists_isSeparating hTame hS d Z
    exact ⟨_, E, hE, rfl⟩
  obtain ⟨E₀, hE₀, hc⟩ := Nat.find_spec hex
  exact (Classical.epsilon_spec (p := fun E : Finset Gal(D.L/D.F) => IsSeparating d ↑Z ↑E ∧
    ∀ E' : Finset Gal(D.L/D.F), IsSeparating d ↑Z ↑E' → E.card ≤ E'.card)
    ⟨E₀, hE₀, fun E' hE' => by rw [hc]; exact Nat.find_min' hex ⟨E', hE', rfl⟩⟩).1

end B0198.Moment.Cube
