module

public import B0198.Cohomology.QuadraticGenerator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace B0198.Cohomology

open IntermediateField

theorem binaryNormForm : Statements.BinaryNormForm := by
  intro K L _ _ _ h2 J H le hi u hu τ ht nt b _
  constructor
  · rintro ⟨z, hz, rfl⟩
    have e := conjugates hi ht nt hz
    refine ⟨(z + τ z) / 2, (z - τ z) / (2 * u), ?_, ?_, ?_⟩
    · rw [mem_fixedField_iff]
      intro g hg
      rw [map_div₀, map_add, map_ofNat]
      by_cases hj : g ∈ J
      · obtain ⟨a, d⟩ := (e g hg).1 hj
        rw [a, d]
      · obtain ⟨a, d⟩ := (e g hg).2 hj
        rw [a, d, add_comm]
    · rw [mem_fixedField_iff]
      intro g hg
      rw [map_div₀, map_sub, map_mul, map_ofNat]
      by_cases hj : g ∈ J
      · obtain ⟨a, d⟩ := (e g hg).1 hj
        rw [a, d, hu.2.1 g hj]
      · obtain ⟨a, d⟩ := (e g hg).2 hj
        rw [a, d, hu.2.2 g hg hj, mul_neg, ← neg_sub, neg_div_neg_eq]
    · have h := hu.1
      field_simp
      ring
  · rintro ⟨x, y, hx, hy, rfl⟩
    rw [mem_fixedField_iff] at hx hy
    refine ⟨x + u * y, ?_, ?_⟩
    · rw [mem_fixedField_iff]
      intro g hg
      rw [map_add, map_mul, hx g (le hg), hy g (le hg), hu.2.1 g hg]
    · rw [map_add, map_mul, hx τ ht, hy τ ht, hu.2.2 τ ht nt]
      ring

end B0198.Cohomology
