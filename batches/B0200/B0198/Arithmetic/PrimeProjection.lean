module

public import B0198.Arithmetic.PrimeSplitting

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

noncomputable def primeFiberSum (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (p : PrimeIdeal K) (Y : ℝ) :=
  ∑ q ∈ primesUpTo L Y with primeBelow K q = p, (primeNorm q)⁻¹

theorem primeFiberSum_total (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {Y : ℝ} (hy : 0 ≤ Y) :
    ∑ p ∈ primesUpTo K Y, primeFiberSum L p Y =
      reciprocalSum (fun _ : PrimeIdeal L => True) Y := by
  simp only [reciprocalSum, filter_true]
  exact sum_fiberwise_of_maps_to (fun q h =>
    (mem_primesUpTo hy (primeBelow K q)).mpr ((primeNorm_below q).trans
      ((mem_primesUpTo hy q).mp h))) _

theorem primeFiberSum_split (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {p : PrimeIdeal K} {Y : ℝ}
    (hy : 0 ≤ Y) (hp : p ∈ primesUpTo K Y) (hs : splitsCompletely L p) :
    primeFiberSum L p Y = Module.finrank K L * (primeNorm p)⁻¹ := by
  have he : (primesUpTo L Y).filter (fun q => primeBelow K q = p) = primesAbove L p := by
    ext q
    rw [mem_filter, mem_primesAbove]
    refine and_iff_right_of_imp fun h => (mem_primesUpTo hy q).mpr ?_
    rw [primeNorm_of_split hs ((mem_primesAbove p q).mpr h)]
    exact (mem_primesUpTo hy p).mp hp
  rw [primeFiberSum, he]
  calc
    _ = ∑ _ ∈ primesAbove L p, (primeNorm p)⁻¹ :=
      sum_congr rfl fun _ h => congrArg Inv.inv (primeNorm_of_split hs h)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, primesAbove_card,
        show (p.asIdeal.primesOver (𝓞 L)).ncard = _ from hs]

theorem primeFiberSum_bound (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {p : PrimeIdeal K} {Y : ℝ}
    (hs : ¬ splitsCompletely L p) :
    primeFiberSum L p Y ≤ Module.finrank K L *
      ((primeNorm p ^ 2)⁻¹ + if p ∈ ramifiedPrimes K L then 1 else 0) := by
  let t := (primesUpTo L Y).filter fun q => primeBelow K q = p
  let b := (primeNorm p ^ 2)⁻¹ + if p ∈ ramifiedPrimes K L then 1 else 0
  have hb : 0 ≤ b := by unfold b; split <;> positivity
  have ht : t ⊆ primesAbove L p := fun q h => (mem_primesAbove p q).mpr (mem_filter.mp h).2
  have hc := (card_le_card ht).trans (primesAbove_card_le K L p)
  have he (q : PrimeIdeal L) (hq : q ∈ t) : (primeNorm q)⁻¹ ≤ b := by
    unfold b
    split_ifs with h
    · exact (inv_le_one_of_one_le₀ (one_le_idealNorm (integralPrime q))).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [add_zero]
      exact inv_anti₀ (pow_pos (primeNorm_pos _) _) (primeNorm_sq_le hs h (ht hq))
  refine (sum_le_sum he).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb

end B0198.Arithmetic
