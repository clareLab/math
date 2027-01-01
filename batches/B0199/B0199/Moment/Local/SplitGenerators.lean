module

public import B0199.Moment.Local.UnitLagrangian
public import B0199.Moment.Local.SectionAssembly

@[expose] public section

noncomputable section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open IsDedekindDomain
open scoped Pointwise

variable {D : Datum}

theorem zeta_mem_decompositionField (d : LowDatum D) {q : PrimeIdeal D.F}
    (hp : (D.p : 𝓞 D.F) ∉ q.asIdeal) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p]) :
    (zetaL D : D.L) ∈ decompositionField d q := by
  have hζ := zeta_fixed d hp hN
  rw [fixingSubgroup_decompositionField] at hζ
  exact (IntermediateField.mem_fixedField_iff _ _).mpr hζ

theorem root_mem_K1 (d : LowDatum D) (q : PrimeIdeal D.F)
    {u : (decompositionField d q)ˣ}
    (hu : ∀ r : PrimeIdeal (decompositionField d q),
      r ∉ B0198.Moment.Local.primesOverSet (decompositionField d q) (enlargedSet D) → ord r u = 0)
    {y : D.L} (hy : y ^ D.p = algebraMap (decompositionField d q) D.L u.val) : y ∈ K1 d := by
  have hu1 := B0198.Moment.Local.isSIntegral_of_ord (decompositionField d q) (enlargedSet D) u hu
  have hu2 := B0198.Moment.Local.isSIntegral_of_ord (decompositionField d q) (enlargedSet D) u⁻¹
    fun r hr => by
      have h := ord_mul_eq r u u⁻¹
      rw [mul_inv_cancel, hu r hr, zero_add] at h
      rw [← h]
      simp [ord]
  have e : (((u⁻¹ : (decompositionField d q)ˣ) : decompositionField d q) : D.L) =
      (((u : (decompositionField d q)ˣ) : decompositionField d q) : D.L)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, IntermediateField.coe_inv]
  have hU : IsSUnitOver (enlargedSet D) (y ^ D.p) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hy]
      exact (map_ne_zero _).mpr u.ne_zero
    · rw [hy]
      exact hu1
    · rw [hy]
      change IsSIntegral (enlargedSet D) (((u : (decompositionField d q)ˣ) :
        decompositionField d q) : D.L)⁻¹
      rw [← e]
      exact hu2
  have hres : y ^ D.p ∈ residualField D d.lattice := by
    rw [hy]
    exact decompositionField_le d q (u : decompositionField d q).2
  rw [K1, IntermediateField.mem_fixedField_iff]
  intro f hf
  have hle : Subgroup.closure {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧
      (∀ x : Residue D d.lattice 2, residueAct D d.lattice 2 g x = x) ∧
      (refChar d).1 g = 1 ∧ refCocycle d g = 0 ∧
      ∀ y : D.L, y ^ D.p ∈ residualField D d.lattice →
        IsSUnitOver (enlargedSet D) (y ^ D.p) → g y = y} ≤ MulAction.stabilizer Gal(D.L/D.F) y := by
    rw [Subgroup.closure_le]
    intro g hg
    exact hg.2.2.2.2 y hres hU
  exact hle hf

theorem splitGenerator (hS : IsEnlargedSet D (enlargedSet D)) : SplitGeneratorP D := by
  classical
  intro d q out hN hsplitK1
  have hp : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => out (hS.2.1 q h)
  have : IsAlgClosure (decompositionField d q) D.L :=
    ⟨IsAlgClosure.isAlgClosed D.F, Algebra.IsAlgebraic.tower_top (K := D.F) _⟩
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  let ζK : decompositionField d q := ⟨(zetaL D : D.L), zeta_mem_decompositionField d hp hN⟩
  have hζK : IsPrimitiveRoot ζK D.p :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (decompositionField d q) D.L)
      (zeta_primitive D) (algebraMap (decompositionField d q) D.L).injective
  have hμ : RootsFixed D.p (decompositionField d q) D.L := rootsFixed_of_primitive hζK
  obtain ⟨inv, h1, h2, ⟨c, hc⟩, h4⟩ := D.inputs (decompositionField d q) D.L
  have h4l := fun w => (h4 w ⟨ζK, hζK⟩).1
  have h4c := fun w => (h4 w ⟨ζK, hζK⟩).2.2
  set S := B0198.Moment.Local.primesOverSet (decompositionField d q) (enlargedSet D) with hSdef
  have hpS : ∀ r : PrimeIdeal (decompositionField d q),
      (D.p : 𝓞 (decompositionField d q)) ∈ r.asIdeal → r ∈ S := fun r hr =>
    B0198.Moment.Local.mem_primesOverSet.mpr ⟨HeightOneSpectrum.under (𝓞 D.F) r, hS.2.1 _ (by
      change algebraMap (𝓞 D.F) (𝓞 (decompositionField d q)) (D.p : 𝓞 D.F) ∈ r.asIdeal
      rwa [map_natCast]), rfl⟩
  have hclK := hS.2.2.2 _ (decompositionField_mem_classFields d q)
  have hcl : outsidePrincipal S :=
    B0198.Moment.Local.outsidePrincipal_primesOverSet (decompositionField d q) (enlargedSet D) hclK
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hP : (primeAbove D.L q).IsPrime := over.1
  have hli : (primeAbove D.L q).LiesOver q.asIdeal := over.2
  let qK : PrimeIdeal (decompositionField d q) := ⟨(primeAbove D.L q).under _, inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _⟩
  have hq : (primeAbove D.L q).LiesOver qK.asIdeal := ⟨rfl⟩
  have qp : qK.asIdeal.LiesOver q.asIdeal :=
    Ideal.LiesOver.tower_bot (primeAbove D.L q) qK.asIdeal _
  have h𝔓 : qK ∉ S := B0198.Moment.Local.not_mem_primesOverSet.mpr
    (B0198.Moment.Local.under_ne_of_liesOver _ qK q qp out)
  obtain ⟨x0, hx0'⟩ := B0198.Moment.Local.exists_outside_generator (decompositionField d q)
    (enlargedSet D) hclK qK
  have hx0 : ∀ r : PrimeIdeal (decompositionField d q), r ∉ S →
      ord r x0 = if r = qK then 1 else 0 := by
    intro r hr
    rw [hx0' r (B0198.Moment.Local.not_mem_primesOverSet.mp hr)]
    by_cases h : r = qK
    · subst h
      simp
    · have h' : r.asIdeal ≠ qK.asIdeal := fun e => h (HeightOneSpectrum.ext e)
      simp [h, h']
  have hsplit : ∀ u ∈ sUnits S, ∀ σ ∈ decomposition D.L (.inl qK),
      kummerCocycle D.p (decompositionField d q) D.L u.val σ = 0 := by
    intro u hu σ hσ
    have overK := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) qK
    obtain ⟨h, hh⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy
      (decompositionField d q) D.L qK (primeAbove D.L q) (primeAbove D.L qK) over.1 hq overK.1
      overK.2
    have hσP : σ • primeAbove D.L qK = primeAbove D.L qK := MulAction.mem_stabilizer_iff.mp hσ
    have hσ' : (h⁻¹ * σ * h) • primeAbove D.L q = primeAbove D.L q := by
      rw [mul_smul, mul_smul, hh, hσP, inv_smul_eq_iff.mpr hh.symm]
    let σF : Gal(D.L/D.F) :=
      ((decompositionField d q).fixingSubgroupEquiv.symm (h⁻¹ * σ * h)).val
    have hσF : σF ∈ decomposition D.L (.inl q) := hσ'
    have hfixK1 := hsplitK1 σF hσF
    obtain ⟨y, hy⟩ := exists_root (p := D.p) (L := D.L) u.val
    have hyK1 : y ∈ K1 d := root_mem_K1 d q (fun r hr => (mem_sUnits S u).mp hu r hr) hy
    have hfy : (h⁻¹ * σ * h) y = y :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfixK1 y hyK1
    have h0 : kummerCocycle D.p (decompositionField d q) D.L u.val (h⁻¹ * σ * h) = 0 :=
      (kummerCocycle_eq_zero_iff hμ u.ne_zero _ hy).mpr hfy
    have e : σ = h * (h⁻¹ * σ * h) * h⁻¹ := by group
    rw [e, kummerCocycle_conj hμ u.ne_zero, h0]
  obtain ⟨u0, hu0S, hmatch⟩ := exists_unit_matching hμ (zetaL_spec D) inv hζK D.odd h1 h2
    (c : ZMod D.p) hc S hpS c.ne_zero hcl h4l h4c h𝔓 hx0 hsplit
  have hka : ∀ w' ∈ S, ∀ σ ∈ decomposition D.L (.inl w'),
      kummerCocycle D.p (decompositionField d q) D.L (x0 * u0⁻¹).val σ = 0 := by
    intro w' hw' σ hσ
    rw [Units.val_mul, kummerCocycle_mul_left hμ x0.ne_zero (u0⁻¹).ne_zero, hmatch w' hw' σ hσ,
      ← kummerCocycle_mul_left hμ u0.ne_zero (u0⁻¹).ne_zero, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, kummerCocycle_one hμ]
  refine ⟨x0 * u0⁻¹, ?_, ?_⟩
  · intro r hr
    have hrS : r ∉ S := B0198.Moment.Local.not_mem_primesOverSet.mpr hr
    rw [ord_mul_eq, (mem_sUnits S _).mp ((sUnits S).inv_mem hu0S) r hrS, add_zero,
      hx0' r hr]
  · intro _ w hw v hv u hu g hmem
    rcases v with s | v
    · have hs : s ∈ enlargedSet D := hv
      have ovs := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) s
      have hWp : (g⁻¹ • primeAbove D.L s).IsPrime := ovs.1.smul _
      have hWs : (g⁻¹ • primeAbove D.L s).LiesOver s.asIdeal := liesOver_smul g⁻¹ _ s ovs.2
      let w' : PrimeIdeal (decompositionField d q) := ⟨(g⁻¹ • primeAbove D.L s).under _,
        inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot s.ne_bot _⟩
      have hWw : (g⁻¹ • primeAbove D.L s).LiesOver w'.asIdeal := ⟨rfl⟩
      have hws : w'.asIdeal.LiesOver s.asIdeal :=
        Ideal.LiesOver.tower_bot (g⁻¹ • primeAbove D.L s) w'.asIdeal _
      have hw'S : w' ∈ S := B0198.Moment.Local.mem_primesOverSet.mpr ⟨s, hs, hws.over.symm⟩
      let σK : Gal(D.L/decompositionField d q) :=
        (decompositionField d q).fixingSubgroupEquiv ⟨g⁻¹ * u * g, hmem⟩
      have hσW : σK • (g⁻¹ • primeAbove D.L s) = g⁻¹ • primeAbove D.L s := by
        change (g⁻¹ * u * g) • (g⁻¹ • primeAbove D.L s) = g⁻¹ • primeAbove D.L s
        rw [mul_smul, mul_smul, smul_inv_smul, MulAction.mem_stabilizer_iff.mp hu]
      have ovw := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) w'
      obtain ⟨h, hh⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy
        (decompositionField d q) D.L w' (primeAbove D.L w') (g⁻¹ • primeAbove D.L s) ovw.1
        ovw.2 hWp hWw
      have hstab : h⁻¹ * σK * h ∈ decomposition D.L (.inl w') := by
        change (h⁻¹ * σK * h) • primeAbove D.L w' = primeAbove D.L w'
        rw [mul_smul, mul_smul, hh, hσW, inv_smul_eq_iff.mpr hh.symm]
      have h0 := hka w' hw'S _ hstab
      have ec := kummerCocycle_conj hμ (x0 * u0⁻¹).ne_zero h⁻¹ σK
      rw [inv_inv] at ec
      rw [ec] at h0
      exact (kummerCocycle_eq_zero_iff hμ (x0 * u0⁻¹).ne_zero σK hw).mp h0
    · obtain ⟨ι, hι, -⟩ := B0198.RamifiedCharacters.embeddingAbove_spec (L := D.L) v
      have e : decomposition D.L (.inr v) = infiniteDecomposition D.L ι := by
        simp [decomposition, hι]
      rw [e] at hu
      have hu' : ∀ z, ‖ι (u z)‖ = ‖ι z‖ := hu
      have hζσ : (g⁻¹ * u * g) (zetaL D : D.L) = zetaL D :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem _
          (zeta_mem_decompositionField d hp hN)
      have h1σ : g⁻¹ * u * g = 1 := by
        apply isometry_eq_one (g⁻¹ * u * g) (ι.comp (g : D.L →+* D.L)) D.prime.out D.odd
          (zeta_primitive D) hζσ
        intro z
        change ‖ι (g ((g⁻¹ * u * g) z))‖ = ‖ι (g z)‖
        rw [← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
          AlgEquiv.mul_apply, hu']
      rw [h1σ]
      rfl

theorem sectionFamiliesConditional : SectionFamiliesConditional := fun hS _ =>
  sectionFamilies_of_split hS fun D => splitGenerator (hS D)

end B0199.Moment.Local
