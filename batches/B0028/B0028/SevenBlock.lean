module

public import B0028.Concat

@[expose] public section

namespace B0028
open Finset B0021.Statements
noncomputable section

variable {K I : Type*} [Field K] [Fintype I] {S T : Tensor I K}

theorem AfterMerging.block (same : AfterMerging S T) (n : ℕ) (pos : 0 < n) :
    Restricts (tensorPower S (7*n+3)) (tensorPower T n) := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    exact ⟨fun _ _ _ => 0, fun y => (isEmptyElim (y 0 ⟨0, pos⟩))⟩
  | inr nonempty =>
    obtain ⟨p, hp, u, v, enough⟩ := extract S n pos
    rw [show 7*n+3 = n+(6*n+3) by omega]
    apply concatenate S T p n (6*n+3)
    apply joint_restricts ((same p).raised n) _ u v
    rw [rank_repeat, rank_repeat]
    apply le_trans _ enough
    rw [pow_two]
    have left := hp.rank S
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ((same.local_rank p).trans left) n)
      (Nat.pow_le_pow_left left n)

theorem seven_block
    (same : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → GroupedEquivalent c S T)
    (n : ℕ) (pos : 0 < n) :
    Restricts (tensorPower S (7*n+3)) (tensorPower T n) :=
  (linear_of_grouped same).block n pos

end
end B0028
