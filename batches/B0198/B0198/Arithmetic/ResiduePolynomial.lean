module

public import B0198.Arithmetic.ResidueField
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open scoped WithZero

theorem exists_missing_value (k : Type*) [Field k] [Finite k] :
    ∃ c : k, ∀ x : k, x ^ 2 + x ≠ c := by
  by_contra! h
  have hs : Function.Surjective (fun x : k => x ^ 2 + x) := h
  have hi := Finite.injective_iff_surjective.mpr hs
  exact one_ne_zero (show (1 : k) = 0 by
    have e : (-1 : k) = 0 := hi (by norm_num)
    simp at e)

variable {K : Type*} [Field K] [NumberField K] (p : PrimeIdeal K)

theorem missing_residue :
    ∃ c : p.adicCompletion K, ‖c‖ = 1 ∧
      ∀ t : p.adicCompletion K, ‖t‖ ≤ 1 → 1 ≤ ‖t ^ 2 + t - c‖ := by
  let A := p.adicCompletionIntegers K
  let := finite_residueField p
  obtain ⟨z, hz⟩ := exists_missing_value (ResidueField A)
  obtain ⟨c, rfl⟩ := residue_surjective z
  have h (t : p.adicCompletion K) (ht : ‖t‖ ≤ 1) : 1 ≤ ‖t ^ 2 + t - c.val‖ := by
    let x : A := ⟨t, Valued.toNormedField.norm_le_one_iff.mp ht⟩
    by_contra! hn
    have he : x ^ 2 + x - c ∈ maximalIdeal A :=
      (Valuation.mem_maximalIdeal_iff (p.adicCompletion K) Valued.v).mpr
        (Valued.toNormedField.norm_lt_one_iff.mp hn)
    have h' := (residue_eq_zero_iff _).mpr he
    rw [map_sub, map_add, map_pow, sub_eq_zero] at h'
    exact hz _ h'
  refine ⟨c.val, le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr c.property) ?_, h⟩
  simpa using h 0 (by simp)

theorem residue_square_approximation (ht : ‖(2 : p.adicCompletion K)‖ < 1)
    (u : p.adicCompletion K) (hu : ‖u‖ ≤ 1) :
    ∃ t : p.adicCompletion K, ‖t‖ ≤ 1 ∧ ‖u - t ^ 2‖ < 1 := by
  let A := p.adicCompletionIntegers K
  let := finite_residueField p
  have h2 : (2 : ResidueField A) = 0 := by
    rw [← map_ofNat (residue A), residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff (p.adicCompletion K) Valued.v).mpr
      (Valued.toNormedField.norm_lt_one_iff.mp ht)
  let x : A := ⟨u, Valued.toNormedField.norm_le_one_iff.mp hu⟩
  have hi : Function.Injective (fun y : ResidueField A => y ^ 2) := by
    intro a b e
    change a ^ 2 = b ^ 2 at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
    · exact h
    · rw [h, neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hi (residue A x)
  obtain ⟨t, rfl⟩ := residue_surjective y
  have he : x - t ^ 2 ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_sub, map_pow]
    exact sub_eq_zero.mpr hy.symm
  exact ⟨t.val, Valued.toNormedField.norm_le_one_iff.mpr t.property,
    Valued.toNormedField.norm_lt_one_iff.mpr
      ((Valuation.mem_maximalIdeal_iff (p.adicCompletion K) Valued.v).mp he)⟩

end B0198.Arithmetic
