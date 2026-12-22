module

public import B0028.Concat

@[expose] public section

namespace B0028
open Finset B0021.Statements
noncomputable section

variable {K I : Type*} [Field K] [Fintype I] {S T : Tensor I K}

theorem AfterMerging.block (hST : AfterMerging S T) (n : ℕ) (pos : 0 < n) :
    Restricts (tensorPower S (7*n+3)) (tensorPower T n) := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    exact ⟨fun _ _ _ => 0, fun y => (isEmptyElim (y 0 ⟨0, pos⟩))⟩
  | inr nonempty =>
    obtain ⟨p, hp, u, v, hle⟩ := exists_sliceMatrix_rank_ge S n pos
    rw [show 7*n+3 = n+(6*n+3) by omega]
    apply restricts_tensorPower_add S T p n (6*n+3)
    apply kron4_restricts ((hST p).pow n) _ u v
    rw [rank_flattening_tpow, rank_flattening_tpow]
    apply le_trans _ hle
    rw [pow_two]
    have hl := hp.rank S
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ((hST.local_rank p).trans hl) n)
      (Nat.pow_le_pow_left hl n)

theorem seven_block
    (hST : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T)
    (n : ℕ) (pos : 0 < n) :
    Restricts (tensorPower S (7*n+3)) (tensorPower T n) :=
  (linear_of_grouped hST).block n pos

end
end B0028
