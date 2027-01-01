module

public import B0198.Arithmetic.SquareCongruence
public import B0198.Arithmetic.SquareClassSupport
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

namespace B0198.Arithmetic

open NumberField InfinitePlace Completion
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem squareClass_one_iff {k : Type*} [Field k] (x : kˣ) :
    (QuotientGroup.mk x : SquareClass k) = 1 ↔ IsSquare x.val := by
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, by rw [powMonoidHom_apply, sq, Units.val_mul]⟩
  · rintro ⟨z, hz⟩
    have hn : z ≠ 0 := fun h => x.ne_zero (by simp [hz, h])
    exact ⟨Units.mk0 z hn, Units.ext (by
      rw [powMonoidHom_apply, sq, Units.val_mul, Units.val_mk0, hz])⟩

omit [NumberField K] in
theorem infinitePlace_square (v : InfinitePlace K) (x : K)
    (hx : ∀ σ : K →+* ℝ, 0 < σ x) : IsSquare (algebraMap K v.Completion x) := by
  rcases v.isReal_or_isComplex with hr | hc
  · let e := ringEquivRealOfIsReal hr
    have h := hx (e.toRingHom.comp (algebraMap K v.Completion))
    obtain ⟨z, hz⟩ := Real.isSquare_iff.mpr h.le
    exact ⟨e.symm z, e.injective (by rw [map_mul, e.apply_symm_apply]; exact hz)⟩
  · let e := ringEquivComplexOfIsComplex hc
    obtain ⟨z, hz⟩ := Complex.isSquare (e (algebraMap K v.Completion x))
    exact ⟨e.symm z, e.injective (by rw [map_mul, e.apply_symm_apply, hz])⟩

noncomputable def finiteModulus (S : Finset (PrimeIdeal K)) : IntegralIdeal K :=
  ⟨rayModulus S, mem_nonZeroDivisors_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ p.prime.ne_zero)⟩

noncomputable def principalIdeal (x : 𝓞 K) (hx : x ≠ 0) : IntegralIdeal K :=
  ⟨Ideal.span {x}, mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
    hx (Ideal.span_singleton_eq_bot.mp h)⟩

theorem localize_principal_ray (S : Finset (PrimeIdeal K)) (x : 𝓞 K)
    (hx : x ≠ 0) (hm : x - 1 ∈ rayModulus S) (hs : ∀ σ : K →+* ℝ, 0 < σ x.val) :
    localize S (QuotientGroup.mk (Units.mk0 (algebraMap (𝓞 K) K x)
      (by simpa using hx))) = 1 := by
  apply Prod.ext
  · funext p
    have hd : p.val.asIdeal ^ (2 * (ord p.val (Units.mk0 2 (by simp))).toNat + 1) ∣
        rayModulus S := Finset.dvd_prod_of_mem _ p.property
    unfold localize
    simp only [localClass_mk, squareClass_one_iff, Prod.fst_one, Pi.one_apply]
    exact localSquareCriterion K p.val x (Ideal.le_of_dvd hd hm)
  · funext v
    unfold localize
    simp only [localClass_mk, squareClass_one_iff, Prod.snd_one, Pi.one_apply]
    exact infinitePlace_square v x.val hs

end B0198.Arithmetic
