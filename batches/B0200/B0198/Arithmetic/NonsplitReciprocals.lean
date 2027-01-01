module

public import B0198.Arithmetic.QuadraticPrimeFibers
public import B0198.Arithmetic.SplitReciprocals
public import Mathlib.FieldTheory.KummerPolynomial

public section

namespace B0198.Arithmetic

open NumberField Finset Polynomial Filter
open scoped Classical

universe u

variable {K : Type u} [Field K] [NumberField K]

theorem exists_quadratic_extension (a : Kˣ) (ha : ¬ IsSquare a.val) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      Module.finrank K L = 2 ∧ IsSquare (algebraMap K L a.val) := by
  let f := X ^ 2 - C a.val
  have hf : Irreducible f := irreducible_X_pow_sub_C_of_prime Nat.prime_two
    (fun b hb => ha ⟨b, hb.symm.trans (sq b)⟩)
  let : Fact (Irreducible f) := ⟨hf⟩
  let : FiniteDimensional K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  let := NumberField.of_module_finite K (AdjoinRoot f)
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, ?_, AdjoinRoot.root f, ?_⟩
  · rw [PowerBasis.finrank (AdjoinRoot.powerBasis hf.ne_zero), AdjoinRoot.powerBasis_dim]
    simp [f]
  · rw [← sq]
    exact (root_X_pow_sub_C_pow 2 a.val).symm

theorem nonsplitReciprocals (a : Kˣ) (ha : ¬ IsSquare a.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 3 ≤ Y →
      |reciprocalSum (fun p => nonsplit a (.inl p)) Y - Real.log (Real.log Y) / 2| ≤ C := by
  obtain ⟨L, _, _, _, hd, hs⟩ := exists_quadratic_extension a ha
  let : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  obtain ⟨A, hA, ht⟩ := mertens K
  obtain ⟨B, hB, hs'⟩ := splitReciprocals K L
  have he (p : PrimeIdeal K) : nonsplit a (.inl p) ↔ ¬ splitsCompletely L p := by
    unfold splitsCompletely
    rw [← primesAbove_card, hd]
    have h := quadraticPrimeFiber ha hs p hd
    split at h <;> (constructor <;> intro <;> first | assumption | omega | contradiction)
  refine ⟨A + B, by positivity, fun Y hy => ?_⟩
  have h := hs' Y hy
  rw [hd, Nat.cast_ofNat] at h
  have ht' := ht Y hy
  simp only [reciprocalSum, filter_true, he] at h ht' ⊢
  rw [← sum_filter_add_sum_filter_not (primesUpTo K Y) (splitsCompletely L)] at ht'
  rw [abs_le] at h ht' ⊢
  constructor <;> linarith

theorem exists_nonsplit_outside (a : Kˣ) (ha : ¬ IsSquare a.val)
    (S : Finset (PrimeIdeal K)) :
    ∃ p : PrimeIdeal K, p ∉ S ∧ nonsplit a (.inl p) := by
  obtain ⟨C, _, hc⟩ := nonsplitReciprocals a ha
  let B := ∑ p ∈ S, (primeNorm p)⁻¹
  obtain ⟨Y, hy, hY⟩ := ((eventually_ge_atTop (3 : ℝ)).and
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_gt_atTop (2 * (B + C))))).exists
  change 2 * (B + C) < Real.log (Real.log Y) at hY
  by_contra! h
  have hu : reciprocalSum (fun p => nonsplit a (.inl p)) Y ≤ B := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => Classical.byContradiction fun hn => h p hn (mem_filter.mp hp).2
    · exact fun p _ _ => (inv_pos.mpr (primeNorm_pos p)).le
  linarith [(abs_le.mp (hc Y hy)).1]

end B0198.Arithmetic
