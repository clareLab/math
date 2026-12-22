module

public import B0030.Large
public import B0032.Basic

@[expose] public section

namespace B0032
open B0030 B0032.Statements

theorem towerStep_eq {M : ℕ} (pos : 0 < M) (l : ℕ) :
    towerStep M (4 ^ M) l = 4 ^ (M * l ^ (2 * M)) + 1 := by
  rw [towerStep, ← pow_mul, max_eq_right]
  have h1 : l ≤ l ^ (2 * M) := Nat.le_self_pow (by omega) l
  have h2 : l ^ (2 * M) ≤ M * l ^ (2 * M) := Nat.le_mul_of_pos_left _ pos
  have h3 : M * l ^ (2 * M) < 4 ^ (M * l ^ (2 * M)) := Nat.lt_pow_self (by decide)
  exact ((h1.trans h2).trans h3.le).trans (Nat.le_succ _)

theorem towerBound_eq {M : ℕ} (pos : 0 < M) (s : ℕ) :
    towerBound M (4 ^ M) s = (fun l => 4 ^ (M * l ^ (2 * M)) + 1)^[s] 1 := by
  rw [towerBound,
    show towerStep M (4 ^ M) = fun l => 4 ^ (M * l ^ (2 * M)) + 1 from funext (towerStep_eq pos)]

theorem explicit_works (M : ℕ) (pos : 0 < M) : Works M (explicitBound M) :=
  works_of_lower pos fun _ _ large C => lower_explicit pos (by
    rw [towerBound_eq pos]
    unfold explicitBound at large
    omega) C

end B0032
