module

public import B0006.Local
public import B0006.Cached

@[expose] public section

namespace B0006
open Finset Statements

def syntaxThreshold (k : Nat) := syntaxSpace (space k) (lineWidth k)
def largerSpace (k s : Nat) := syntaxSpace (cacheSpace k s) (lineWidth k)

def slowFactor (k s : Nat) :=
  quadraticFactor k s * nodes (space k * lineWidth k)

def fastFactor (k s : Nat) :=
  cacheFactor k s * nodes (cacheSpace k s * lineWidth k)

variable {k s : Nat}

theorem quadratic_syntax (hk : 0 < k) (room : syntaxThreshold k ≤ s) (n : Nat) :
    ∃ d l, Refutes (hard k s n) 1 s Syntactic d l ∧
      l ≤ slowFactor k s * (n+1)^2 := by
  obtain ⟨_, _, path, len⟩ := length_upper_clausal hk (le_refl (space k)) s n
  obtain ⟨d, l, run, cost⟩ := syntactic_replay (sizes hk s n).2.2 path
  refine ⟨d, l, raise_bounds room le_rfl run, cost.trans ?_⟩
  rw [slowFactor, Nat.mul_right_comm (quadraticFactor k s)]
  exact Nat.mul_le_mul_right _ len

theorem linear_syntax (hk : 0 < k) (s n : Nat) :
    ∃ d l, Refutes (hard k s n) 1 (largerSpace k s) Syntactic d l ∧
      l ≤ fastFactor k s * (n+1) := by
  obtain ⟨_, _, path, len⟩ := cached_length_clausal hk s n
  obtain ⟨d, l, run, cost⟩ := syntactic_replay (sizes hk s n).2.2 path
  refine ⟨d, l, run, cost.trans ?_⟩
  rw [fastFactor, Nat.mul_right_comm (cacheFactor k s)]
  exact Nat.mul_le_mul_right _ len

theorem time_space_gap : TimeSpaceGap := by
  intro k hk
  refine ⟨syntaxThreshold k, fun s room => ⟨largerSpace k s, linearFactor k s, slowFactor k s,
    fastFactor k s, ?_, fun n => ?_⟩⟩
  · have := cache_larger hk s
    unfold largerSpace syntaxSpace
    omega
  · obtain ⟨lo, hi, width⟩ := sizes hk s n
    exact ⟨hard k s n, ⟨lo, hi⟩, width, fun _ _ h => length_lower hk h, quadratic_syntax hk room n,
      fun _ _ _ h => any_space_lower hk h, linear_syntax hk s n⟩

end B0006
