module

public import B0198.Moment.Means.DecompositionApproximation
public import B0198.Moment.Means.LocalSquareClasses
public import B0198.RamifiedCharacters.Arithmetic.SubgroupQuadraticCharacter
public import B0198.RamifiedCharacters.Arithmetic.DecompositionRestrictionImage
public import B0198.RamifiedCharacters.Arithmetic.QuadraticKummer
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.KrullTopology

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open NumberField B0198.RamifiedCharacters
open scoped Pointwise

theorem zmod_two_eq_of_iff {a b : ZMod 2} (h : a = 0 ↔ b = 0) : a = b := by
  revert a b
  decide

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]

theorem exists_global_character (P : Ideal (𝓞 L)) [hPp : P.IsPrime] (hP : P ≠ ⊥)
    (χ : MulAction.stabilizer Gal(L/K) P → ZMod 2) (hχ : IsLocallyConstant χ)
    (hadd : ∀ g h, χ (g * h) = χ g + χ h) :
    ∃ ψ : Gal(L/K) → ZMod 2, IsLocallyConstant ψ ∧ (∀ g h, ψ (g * h) = ψ g + ψ h) ∧
      ∀ h : MulAction.stabilizer Gal(L/K) P, ψ h = χ h := by
  classical
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Normal K L := IsAlgClosure.normal K L
  have : IsGalois K L := {}
  obtain ⟨y, hy0, hy⟩ := subgroup_quadratic_character K L (MulAction.stabilizer Gal(L/K) P)
    ⟨χ, hχ.continuous, hadd, fun g hg => absurd hg (Set.notMem_empty g)⟩
  have hopen : IsOpen (MulAction.stabilizer Gal(L/K) y : Set Gal(L/K)) :=
    stabilizer_isOpen_of_isIntegral y
  obtain ⟨E, hEfin, hEnorm, hEsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L _).mp
    (hopen.mem_nhds (Subgroup.one_mem _))
  have := hEfin
  have := hEnorm
  have : IsGalois K E := {}
  have : NumberField E := NumberField.of_module_finite K E
  have hyE : y ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun g hg => hEsub hg
  let ι : 𝓞 E →+* L := (algebraMap E L).comp (algebraMap (𝓞 E) E)
  set yE : E := ⟨y, hyE⟩
  have halg : IsAlgebraic ℤ yE :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr (IsAlgebraic.of_finite ℚ yE)
  obtain ⟨n, hn0, hnint⟩ := halg.exists_integral_multiple
  set b : 𝓞 E := ⟨n • yE, hnint⟩
  have hbL : ι b = (n : L) * y := by
    change ((n • yE : E) : L) = _
    rw [IntermediateField.coe_smul, zsmul_eq_mul]
  have hnL : (n : L) ≠ 0 := Int.cast_ne_zero.mpr hn0
  have hb0 : ι b ≠ 0 := by
    rw [hbL]
    exact mul_ne_zero hnL hy0
  have hbfix : ∀ h : MulAction.stabilizer Gal(L/K) P, h.1 (ι b) = ι b ↔ χ h = 0 := by
    intro h
    rw [hbL, map_mul, map_intCast, ← (hy h).2]
    exact ⟨fun e => mul_left_cancel₀ hnL e, fun e => by rw [e]⟩
  have hβfix : ∀ h : MulAction.stabilizer Gal(L/K) P, h.1 (ι b ^ 2) = ι b ^ 2 := by
    intro h
    rw [hbL, mul_pow, map_mul, map_pow, map_intCast, (hy h).1]
  have hw : P.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.under_ne_bot _ hP
  set Q := P.under (𝓞 E) with hQdef
  have hQ0 : Q ≠ ⊥ := Ideal.IsIntegral.under_ne_bot _ hP
  let p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨P.under (𝓞 K), inferInstance, hw⟩
  have hR := ((decomposition_restriction_image K L p P hPp ⟨rfl⟩).1 E).1
  have hres : ∀ h : MulAction.stabilizer Gal(L/K) P,
      AlgEquiv.restrictNormalHom E h.1 ∈ MulAction.stabilizer Gal(E/K) Q :=
    fun h => hR ▸ Subgroup.mem_map_of_mem _ h.2
  have hcoe : ∀ (h : Gal(L/K)) (x : 𝓞 E),
      ι ((AlgEquiv.restrictNormalHom E h) • x) = h (ι x) := fun h x =>
    AlgEquiv.restrictNormal_commutes h E (x : E)
  have hβD : ∀ δ ∈ MulAction.stabilizer Gal(E/K) Q, δ • b ^ 2 = b ^ 2 := by
    intro δ hδ
    rw [← hR] at hδ
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hδ
    have hinj : Function.Injective ι :=
      (algebraMap E L).injective.comp RingOfIntegers.coe_injective
    apply hinj
    rw [hcoe, map_pow]
    exact hβfix ⟨h, hh⟩
  have hβ0 : (b ^ 2 : 𝓞 E) ≠ 0 := by
    intro e
    apply hb0
    have := congrArg ι e
    rw [map_pow, map_zero] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hc0 : (4 * b ^ 2 : 𝓞 E) ≠ 0 := mul_ne_zero (by norm_num) hβ0
  obtain ⟨N, s, hsQ, hsfix, hden⟩ := exists_invariant_denominator (K := K) hQ0 hc0
  obtain ⟨a, ha⟩ := exists_approximation (K := K) hQ0 hβD N
  obtain ⟨y₀, hy₀Q, hy₀⟩ := hden _ ha
  have ha0 : (a : K) ≠ 0 := by
    intro e
    have ea : a = 0 := RingOfIntegers.ext (by simpa using e)
    rw [ea, map_zero, zero_sub] at hy₀
    have hsum : b ^ 2 * (4 * y₀ + s) = 0 := by linear_combination hy₀
    rcases mul_eq_zero.mp hsum with h | h
    · exact hβ0 h
    · apply hsQ
      have hs : s = -(4 * y₀) := by linear_combination h
      rw [hs]
      exact Q.neg_mem (Q.mul_mem_left _ hy₀Q)
  obtain ⟨χ', z', hz', hz'fix⟩ := character_of_root (L := L) (Units.mk0 (a : K) ha0)
  have hA0 : algebraMap K L (a : K) ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha0
  have hz'0 : z' ≠ 0 := by
    intro e
    apply hA0
    rw [← Units.val_mk0 ha0, ← hz', e, zero_pow two_ne_zero]
  have hιa : ι (algebraMap (𝓞 K) (𝓞 E) a) = algebraMap K L (a : K) := rfl
  set ζ := z' / ι b with hζ
  have hζ0 : ζ ≠ 0 := div_ne_zero hz'0 hb0
  have hζsq : ζ ^ 2 = algebraMap K L (a : K) / ι b ^ 2 := by
    rw [hζ, div_pow, hz', Units.val_mk0]
  have hfix : ∀ h : MulAction.stabilizer Gal(L/K) P, h.1 ζ = ζ := by
    intro h
    refine stabilizer_fixes_root h.1 hPp h.2 (s := algebraMap (𝓞 E) (𝓞 L) s)
      (y := algebraMap (𝓞 E) (𝓞 L) y₀) ?_ ?_ ?_ ?_ ?_
    · intro hs
      exact hsQ (Ideal.mem_comap.mpr hs)
    · have e := hcoe h.1 s
      rw [hsfix _ (hres h)] at e
      exact e.symm
    · exact Ideal.mem_comap.mp hy₀Q
    · have e := congrArg ι hy₀
      simp only [map_mul, map_sub, map_pow, map_ofNat, hιa] at e
      change ι s * (ζ ^ 2 - 1) = 4 * ι y₀
      rw [hζsq]
      field_simp
      linear_combination -e
    · rw [hζsq, map_div₀, h.1.commutes, hβfix h]
  refine ⟨χ'.val, (IsLocallyConstant.iff_continuous _).mpr χ'.2.1, χ'.2.2.1, fun h => ?_⟩
  apply zmod_two_eq_of_iff
  rw [← hz'fix, ← hbfix h]
  have hz'eq : z' = ζ * ι b := by
    rw [hζ, div_mul_cancel₀ _ hb0]
  rw [hz'eq, map_mul, hfix h]
  exact ⟨fun e => mul_left_cancel₀ hζ0 e, fun e => by rw [e]⟩

theorem finite_stabilizerCharacters (P : Ideal (𝓞 L)) [hPp : P.IsPrime] (hP : P ≠ ⊥) :
    {χ : MulAction.stabilizer Gal(L/K) P → ZMod 2 | IsLocallyConstant χ ∧
      ∀ g h, χ (g * h) = χ g + χ h}.Finite := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Normal K L := IsAlgClosure.normal K L
  set w := P.under (𝓞 K)
  have hw : w ≠ ⊥ := Ideal.IsIntegral.under_ne_bot _ hP
  have : w.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hw
  obtain ⟨κ, hκ⟩ := exists_characterColour P hPp w hw ⟨rfl⟩
  have hq : Nat.card (𝓞 K ⧸ w ^ (2 * Module.finrank ℚ K + 2)) =
      Ideal.absNorm w ^ (2 * Module.finrank ℚ K + 2) := card_quotient_pow w _
  have hq0 : Nat.card (𝓞 K ⧸ w ^ (2 * Module.finrank ℚ K + 2)) ≠ 0 := by
    rw [hq]
    exact pow_ne_zero _ fun h => hw (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 K ⧸ w ^ (2 * Module.finrank ℚ K + 2)) := Nat.finite_of_card_ne_zero hq0
  set S := {χ : MulAction.stabilizer Gal(L/K) P → ZMod 2 | IsLocallyConstant χ ∧
      ∀ g h, χ (g * h) = χ g + χ h}
  choose ψ hψ using fun χ : S => exists_global_character P hP χ.1 χ.2.1 χ.2.2
  refine Set.finite_coe_iff.mp (Finite.of_injective
    (fun χ : S => κ ⟨ψ χ, (hψ χ).1, (hψ χ).2.1⟩) fun χ χ' he => ?_)
  apply Subtype.ext
  funext h
  rw [← (hψ χ).2.2 h, ← (hψ χ').2.2 h]
  exact hκ _ _ he h.1 h.2

end B0198.Moment.Means
