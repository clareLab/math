module

public import B0178.Valuation.Prism

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ} {R : Type} [AddCommGroup R] [LinearOrder R]
  {ν : Finset (PrismPoint N l) → R}

theorem chainExponent_take_succ {s : List Bool} (k : Fin s.length) :
    chainExponent (s.take (k.val + 1)) =
      if s.get k then chainExponent (s.take k.val) + 1 else 2 * chainExponent (s.take k.val) := by
  rw [List.take_succ_eq_append_getElem k.isLt]
  unfold chainExponent
  rw [List.foldl_append]
  rfl

theorem prismWeight_chainOut_eq_smul (hν : IsMatroidValuation (prismMatroid N l) ν)
    (q : PrismParam N) (k : Fin (chainKinds l).length) :
    prismWeight ν (chainOut q k) =
      chainExponent ((chainKinds l).take (k.val + 1)) • prismWeight ν (ofParam q) := by
  rw [prismWeight_chainOut hν, chainExponent_take_succ]
  have hi : prismWeight ν (chainIn₁ q k) =
      chainExponent ((chainKinds l).take k.val) • prismWeight ν (ofParam q) := by
    by_cases h : k.val = 0
    · simp [chainIn₁, h, chainExponent]
    · let j : Fin (chainKinds l).length := ⟨k.val - 1, by omega⟩
      have hj : j.val + 1 = k.val := by simp [j]; omega
      have hx : chainIn₁ q k = chainOut q j := by simp [chainIn₁, h, j]
      rw [hx, prismWeight_chainOut_eq_smul hν q j, hj]
  rw [chainIn₂, hi]
  split
  · rw [add_smul, one_smul]
  · rw [hi, mul_smul, two_smul]
termination_by k.val
decreasing_by simp; omega

theorem prismWeight_ofParam [IsOrderedAddMonoid R]
    (hν : IsMatroidValuation (prismMatroid N l) ν) (hl : 2 ≤ l) (q : PrismParam N) :
    prismWeight ν (ofParam q) = 0 := by
  have hpos := chainKinds_length_pos hl
  let k : Fin (chainKinds l).length := ⟨(chainKinds l).length - 1, by omega⟩
  have hk : k.val + 1 = (chainKinds l).length := Nat.sub_add_cancel hpos
  have ho : chainOut q k = X1 := by simp [chainOut, hk]
  have h := prismWeight_chainOut_eq_smul hν q k
  rw [ho, hk, List.take_length, chainExponent_chainKinds (by omega)] at h
  apply nsmul_right_injective (show l ≠ 0 by omega)
  change l • prismWeight ν (ofParam q) = l • (0 : R)
  rw [← h, smul_zero, prismWeight, sub_self]

end B0178
