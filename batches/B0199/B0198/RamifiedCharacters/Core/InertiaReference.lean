module

public import B0198.RamifiedCharacters.Core.DetectionModules
import B0198.RamifiedCharacters.Arithmetic.InertiaGenerator
import B0198.RamifiedCharacters.Arithmetic.UnramifiedSquareRoot

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

theorem selTau_spec_of_odd {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : PrimeIdeal F) (odd : (2 : 𝓞 F) ∉ p.asIdeal) :
    selTau L p ∈ (primeAbove L p).inertia Gal(L/F) ∧
      ∃ b : F, ∃ y : L, y ^ 2 = algebraMap F L b ∧ selTau L p y ≠ y := by
  have over := primeAbove_spec (L := L) p
  obtain ⟨τ, b, y, hy, hm⟩ :=
    (inertia_generator F L p (primeAbove L p) odd over.1 over.2).1
  exact Classical.epsilon_spec (p := fun τ : Gal(L/F) =>
    τ ∈ (primeAbove L p).inertia Gal(L/F) ∧
      ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ y ≠ y) ⟨τ.val, τ.2, b, y, hy, hm⟩

theorem inertia_fixes_unit_root {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    {S' : Finset (PrimeIdeal F)} (p : PrimeIdeal F) (P : Ideal (𝓞 L))
    (odd : (2 : 𝓞 F) ∉ p.asIdeal) (prime : P.IsPrime) (lies : P.LiesOver p.asIdeal)
    (hp : p ∉ S') {g : Gal(L/F)} (hg : g ∈ P.inertia Gal(L/F)) {y : L}
    (hfix : g (y ^ 2) = y ^ 2) (hu : IsSUnitOver S' (y ^ 2)) : g y = y := by
  obtain ⟨hx0, ⟨s, -, hsS, hsi⟩, ⟨s', -, hs'S, hs'i⟩⟩ := hu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hfix] : (g y) ^ 2 = y ^ 2) with h | h
  · exact h
  exfalso
  set c : L := algebraMap F L (algebraMap (𝓞 F) F (s * s'))
  set c' : L := algebraMap F L (algebraMap (𝓞 F) F s')
  have hYi : IsIntegral ℤ (c * y) := by
    apply IsIntegral.of_pow zero_lt_two
    have e : (c * y) ^ 2 = algebraMap F L (algebraMap (𝓞 F) F (s * s' ^ 2)) *
        (algebraMap F L (algebraMap (𝓞 F) F s) * y ^ 2) := by
      simp only [c, map_mul, map_pow]
      ring
    rw [e]
    exact ((RingOfIntegers.isIntegral_coe _).algebraMap).mul hsi
  let Y : 𝓞 L := ⟨c * y, hYi⟩
  let Z : 𝓞 L := ⟨c' * (y ^ 2)⁻¹, hs'i⟩
  have two : (2 : 𝓞 L) ∉ P := by
    rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
    exact odd
  have hgY : g • Y = -Y := RingOfIntegers.ext (by
    show g (c * y) = -(c * y)
    rw [map_mul, h, g.commutes]
    ring)
  have hYP : Y ∈ P := by
    have hi := (Ideal.mem_inertia.mp hg) Y
    rw [hgY, sub_eq_add_neg, ← neg_add, ← two_mul] at hi
    exact (prime.mem_or_mem (P.neg_mem_iff.mp hi)).resolve_left two
  have hprod : Y ^ 2 * Z = algebraMap (𝓞 F) (𝓞 L) (s ^ 2 * s' ^ 3) := by
    apply RingOfIntegers.ext
    show (c * y) ^ 2 * (c' * (y ^ 2)⁻¹) = algebraMap F L (algebraMap (𝓞 F) F (s ^ 2 * s' ^ 3))
    calc (c * y) ^ 2 * (c' * (y ^ 2)⁻¹) = c ^ 2 * c' * (y ^ 2 * (y ^ 2)⁻¹) := by ring
      _ = c ^ 2 * c' := by rw [mul_inv_cancel₀ hx0, mul_one]
      _ = _ := by
        simp only [c, c', map_mul, map_pow]
        ring
  have hmem : s ^ 2 * s' ^ 3 ∈ p.asIdeal := by
    rw [Ideal.mem_of_liesOver P p.asIdeal, ← hprod]
    exact P.mul_mem_right Z (by rw [sq]; exact P.mul_mem_left Y hYP)
  rcases p.isPrime.mem_or_mem hmem with h1 | h1
  · exact hp (hsS p (p.isPrime.mem_of_pow_mem 2 h1))
  · exact hp (hs'S p (p.isPrime.mem_of_pow_mem 3 h1))

variable {D : Datum}

theorem inertia_mem_referenceKernel (hS : IsEnlargedSet D (enlargedSet D)) {d : LowDatum D}
    (hd : HasReferencePair d) {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D)
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) :
    g ∈ referenceKernel d := by
  have hT := lattice_stable d
  have over := primeAbove_spec (L := D.L) p
  have hpS : p ∉ D.S := fun h => hp (hS.1 h)
  have odd : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h => hpS (D.dyadic p h)
  have even : Even (ord p (Quotient.out (referenceClass d))) := by
    by_contra h
    exact hp (hS.2.2 d ⟨hpS, h⟩)
  have spec := Classical.epsilon_spec hd
  have hρ : D.ρ g = 1 := D.unram p hpS _ over.1 over.2 g hg
  have hres := inertia_le_fixingSubgroup hT hS.1 hp hg
  refine ⟨fun y _ => ?_, ?_, ?_, hres, fun y hy hu => ?_⟩
  · have e : D.ρ g y - y = 0 := by
      rw [hρ]
      simp
    rw [e]
    exact zero_mem _
  · have fixed := unramified_square_root D.F D.L p (primeAbove D.L p) odd over.1 over.2
      (Quotient.out (referenceClass d)) (even_iff_two_dvd.mp even)
      (squareRoot D.L (referenceClass d)) (squareRoot_sq D.L (referenceClass d)) g hg
    simp [quadraticCharacter, fixed]
  · exact ((allowed_unramified d 2 (referenceClass d) p odd hpS even _).1
      (spec.1.2.2 (.inl p))).2.2 ⟨g, Ideal.inertia_le_stabilizer _ hg⟩ hg
  · exact inertia_fixes_unit_root p (primeAbove D.L p) odd over.1 over.2 hp hg
      ((IntermediateField.mem_fixingSubgroup_iff _ g).1 hres _ hy) hu

theorem inertia_le_referenceField (hS : IsEnlargedSet D (enlargedSet D)) {d : LowDatum D}
    (hd : HasReferencePair d) {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) :
    (primeAbove D.L p).inertia Gal(D.L/D.F) ≤ (referenceField d).fixingSubgroup := by
  intro g hg
  have hle : Subgroup.closure (referenceKernel d) ≤
      (IntermediateField.fixedField (Subgroup.closure (referenceKernel d))).fixingSubgroup :=
    (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl
  exact hle (Subgroup.subset_closure (inertia_mem_referenceKernel hS hd hp hg))

end B0198.Moment
