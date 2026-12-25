module

public import B0015.Pruning.Rejection
public import B0015.Search.Frontier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0015.Search

open B0015.Statements

variable {n d r : ℕ} {F : Formula (Fin n)} {guess : CNF → Assignment}

def recover (d : ℕ) (F : Formula (Fin n)) (guess : CNF → Assignment) : Option (Vec n) :=
  solve F (prune (d := d) F guess)

theorem sound {x : Vec n} (result : recover d F guess = some x) :
    accepts F x = true := solve_sound result

theorem recover_iff (valid : Exact F) (ok : WithinRadius guess (size n d) r)
    (room : 2*r + n + 3 < size n d + 2^d) :
    (recover d F guess).isSome = true ↔ ∃ x, accepts F x = true :=
  solve_iff (prune_keeps valid ok room)

def depth (n : ℕ) := (n+3).log2 + 1

theorem depth_bounds (n : ℕ) : n + 3 < 2 ^ depth n ∧ 2 ^ depth n ≤ 2*(n+3) := by
  refine ⟨Nat.lt_log2_self, ?_⟩
  rw [depth, Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

theorem recover_iff_halfRadiusAt (valid : Exact F) (ok : HalfRadiusAt guess) :
    (recover (depth n) F guess).isSome = true ↔ ∃ x, accepts F x = true := by
  apply recover_iff valid (halfRadiusAt_withinRadius ok _)
  have := (depth_bounds n).1
  omega

theorem resources (d : ℕ) (F : Formula (Fin n)) (guess : CNF → Assignment) :
    let s := frontier (prune (d := d) F guess) n
    s.1.length < 2 * (2^d)^2 ∧ s.2 ≤ 4 * n * (2^d)^2 ∧
    ∀ (T : Table n d) (k : ℕ), (queryCNF F T k).length ≤
      F.length + n + 16 * 2^d + 6*(2^d)^2 + (2^d)^2 * (2*(2^d)^2 + 2*n) := by
  dsimp only
  have eq : width d = 2 * (2^d)^2 := by unfold width; ring
  obtain ⟨narrow, calls⟩ := frontier_bound (prune (d := d) F guess) n
  rw [eq] at narrow calls
  refine ⟨narrow, calls.trans_eq (by ring), fun T k => ?_⟩
  rw [queryCNF, number, List.length_map, compile_length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.min_le_left ..)) _)) _

end B0015.Search
