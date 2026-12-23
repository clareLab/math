module

public import B0073.BravermanHe.Check

@[expose] public section

namespace B0073.BravermanHe

theorem valueCheck_block0 : (List.range' 0 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block1 : (List.range' 70 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block2 : (List.range' 140 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block3 : (List.range' 210 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block4 : (List.range' 280 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block5 : (List.range' 350 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block6 : (List.range' 420 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block7 : (List.range' 490 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block8 : (List.range' 560 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block9 : (List.range' 630 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block10 : (List.range' 700 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block11 : (List.range' 770 70).all valueCheck = true := by decide +kernel
theorem valueCheck_block12 : (List.range' 840 70).all valueCheck = true := by decide +kernel

theorem valueCheck_all (q : ℕ) (hq : q < 910) : valueCheck q = true := by
  have hall : ∀ k < 13, (List.range' (70 * k) 70).all valueCheck = true := by
    intro k hk
    interval_cases k
    exacts [valueCheck_block0, valueCheck_block1, valueCheck_block2, valueCheck_block3,
      valueCheck_block4, valueCheck_block5, valueCheck_block6, valueCheck_block7,
      valueCheck_block8, valueCheck_block9, valueCheck_block10, valueCheck_block11,
      valueCheck_block12]
  have h := hall (q / 70) (by omega)
  rw [List.all_eq_true] at h
  exact h q (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end B0073.BravermanHe
