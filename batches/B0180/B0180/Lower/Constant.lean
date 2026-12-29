module

public import B0180.Lower.Transposition
public import B0180.Lower.Listing
public import B0180.Lower.Growth

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open B0180.Statements

theorem commuting_correction_constant_lower : CommutingCorrectionConstantLower := by
  refine ⟨lower_bound_transpositions, fun d q u C h h₂ h₃ => ?_, lower_bound_growth⟩
  by_cases h₁ : q.factorial ≤ d
  · exact (lower_bound_listing d q u C h h₁ h₂ h₃).2
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨t, -, ht⟩ := h₃ 1 (fun _ => 1)
    rw [defectCount_eq_card] at ht
    simp at ht
  rw [Nat.div_eq_of_lt (by omega : d < q.factorial), Nat.cast_zero, mul_zero, zero_mul,
    zero_mul, zero_pow hd]
  positivity

end B0180
