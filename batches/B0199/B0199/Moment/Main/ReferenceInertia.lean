module

public import B0199.Moment.Main.LevelFields

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField

variable {D : Datum}

set_option linter.unusedVariables false in
theorem integral_of_isSIntegral_pow {S' : Finset (PrimeIdeal D.F)} {y : D.L} {s : 𝓞 D.F}
    (hint : IsIntegral ℤ (algebraMap D.F D.L (algebraMap (𝓞 D.F) D.F s) * y ^ D.p)) :
    IsIntegral ℤ (algebraMap D.F D.L (algebraMap (𝓞 D.F) D.F s) * y) := by
  have hpos := (Fact.out : D.p.Prime).pos
  set sL := algebraMap D.F D.L (algebraMap (𝓞 D.F) D.F s)
  have hsL : IsIntegral ℤ sL := by
    have h : sL = algebraMap (𝓞 D.F) D.L s := (IsScalarTower.algebraMap_apply _ _ _ s).symm
    rw [h]
    exact (RingOfIntegers.isIntegral_coe s).algebraMap
  refine IsIntegral.of_pow hpos ?_
  have e : (sL * y) ^ D.p = sL ^ (D.p - 1) * (sL * y ^ D.p) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
  rw [e]
  exact (hsL.pow _).mul hint

theorem inertia_fixes_sunit_root {S' : Finset (PrimeIdeal D.F)} {q : PrimeIdeal D.F}
    (hq : q ∉ S') (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal) {τ : Gal(D.L/D.F)}
    (hτ : τ ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) {y : D.L}
    (hU : IsSUnitOver S' (y ^ D.p)) (hfix : τ (y ^ D.p) = y ^ D.p) : τ y = y := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have := over.1
  have := over.2
  have hpos := (Fact.out : D.p.Prime).pos
  obtain ⟨hu0, ⟨s, hs0, hsS, hint⟩, ⟨s', hs0', hsS', hint'⟩⟩ := hU
  have hy0 : y ≠ 0 := fun h => hu0 (by rw [h, zero_pow hpos.ne'])
  set sL := algebraMap D.F D.L (algebraMap (𝓞 D.F) D.F s)
  set sL' := algebraMap D.F D.L (algebraMap (𝓞 D.F) D.F s')
  have hsL0 : sL ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap D.F D.L).injective]
    exact fun h => hs0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 D.F) D.F)).1 h)
  have intc : IsIntegral ℤ (sL * y) := integral_of_isSIntegral_pow (S' := S') hint
  have hint'' : IsIntegral ℤ (sL' * y⁻¹ ^ D.p) := by rwa [inv_pow]
  have intc' : IsIntegral ℤ (sL' * y⁻¹) := integral_of_isSIntegral_pow (S' := S') hint''
  let cO : 𝓞 D.L := ⟨sL * y, intc⟩
  let cO' : 𝓞 D.L := ⟨sL' * y⁻¹, intc'⟩
  have hprod : cO * cO' = algebraMap (𝓞 D.F) (𝓞 D.L) (s * s') := by
    apply RingOfIntegers.ext
    show sL * y * (sL' * y⁻¹) = _
    rw [show sL * y * (sL' * y⁻¹) = sL * sL' * (y * y⁻¹) by ring, mul_inv_cancel₀ hy0, mul_one]
    show sL * sL' = algebraMap (𝓞 D.L) D.L (algebraMap (𝓞 D.F) (𝓞 D.L) (s * s'))
    rw [← IsScalarTower.algebraMap_apply (𝓞 D.F) (𝓞 D.L) D.L,
      IsScalarTower.algebraMap_apply (𝓞 D.F) D.F D.L, map_mul, map_mul]
  have hcP : cO ∉ primeAbove D.L q := by
    intro h
    have h' : algebraMap (𝓞 D.F) (𝓞 D.L) (s * s') ∈ primeAbove D.L q := by
      rw [← hprod]
      exact Ideal.mul_mem_right _ _ h
    rw [← Ideal.mem_of_liesOver (primeAbove D.L q) q.asIdeal] at h'
    rcases Ideal.IsPrime.mem_or_mem inferInstance h' with h1 | h1
    · exact hq (hsS q h1)
    · exact hq (hsS' q h1)
  set c := sL * y
  have hc0 : c ≠ 0 := mul_ne_zero hsL0 hy0
  have hτs : τ sL = sL := AlgEquiv.commutes τ _
  have hτc : τ c ^ D.p = c ^ D.p := by
    rw [← map_pow, mul_pow, map_mul, map_pow, hτs, hfix]
  set ρ := τ c / c
  have hρ : ρ ^ D.p = 1 := by rw [div_pow, hτc, div_self (pow_ne_zero _ hc0)]
  have intρ : IsIntegral ℤ ρ := IsIntegral.of_pow hpos (by rw [hρ]; exact isIntegral_one)
  let ρO : 𝓞 D.L := ⟨ρ, intρ⟩
  have hτcO : τ • cO = ρO * cO := RingOfIntegers.ext (by
    change τ c = ρ * c
    rw [div_mul_cancel₀ _ hc0])
  have hmem : (ρO - 1) * cO ∈ primeAbove D.L q := by
    rw [sub_mul, one_mul, ← hτcO]
    exact Ideal.mem_inertia.mp hτ cO
  have hρP : ρO - 1 ∈ primeAbove D.L q :=
    (Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_right hcP
  have hρ1 : ρO = 1 := root_eq_of_sub_mem D.p (primeAbove D.L q)
    (p_notMem_primeAbove D.p q hpq) 1 ρO (one_pow _) (RingOfIntegers.ext (by exact hρ)) hρP
  have hρ1' : ρ = 1 := congrArg (fun z : 𝓞 D.L => (z : D.L)) hρ1
  have hτc' : τ c = c := by
    rw [← div_eq_one_iff_eq hc0]
    exact hρ1'
  rw [map_mul, hτs] at hτc'
  exact mul_left_cancel₀ hsL0 hτc'

theorem inertia_mem_referenceKernel (hbig : Arith.EnlargedSetSpec) (d : LowDatum D)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) : g ∈ referenceKernel d := by
  have hT := lattice_stable d
  have hqS : q ∉ D.S := fun h => hq ((hbig D).1 h)
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hρ : D.ρ g = 1 := D.unram q hqS _ over.1 over.2 g hg
  have h1 : g ∈ (residualField D d.lattice).fixingSubgroup := inertia_le_residualField hT hqS hg
  have hun : ¬ ramifiedAt D.p D.L (refChar d) q := fun h => hq ((hbig D).2.2.1 d q h)
  refine ⟨h1, fun x => ?_, ?_, ?_, fun y hy hU => ?_⟩
  · obtain ⟨y, rfl⟩ := exists_toResidue d.lattice 2 x
    rw [residueAct_toResidue]
    exact congrArg (toResidue d.lattice 2) (Subtype.ext (by simp [hρ]))
  · by_contra h
    exact hun ⟨g, hg, h⟩
  · have hmem := ((allowed_unramified d.lattice hT 2 (refChar d) q hqS hun _).1
      ((refCocycle_mem d).2.2 (.inl q))).2.2
    exact hmem ⟨g, Ideal.inertia_le_stabilizer _ hg⟩ hg
  · exact inertia_fixes_sunit_root hq (notMem_of_notMem_S hqS) hg hU
      ((IntermediateField.mem_fixingSubgroup_iff _ g).1 h1 _ hy)

theorem inertia_le_K1 (hbig : Arith.EnlargedSetSpec) (d : LowDatum D) {q : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) :
    (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ (K1 d).fixingSubgroup := by
  rw [(K1_spec d).1]
  exact fun g hg => inertia_mem_referenceKernel hbig d hq hg

end B0199.Moment
