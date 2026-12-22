module

public import B0006.Local
public import B0006.PathSinks

@[expose] public section

namespace B0006
open Finset Statements

def syntaxThreshold (k : Nat) := syntaxSpace (space k) (lineWidth k)
def largerSpace (k s : Nat) := syntaxSpace (largeSpace k s) (lineWidth k)

def slowFactor (k s : Nat) :=
  quadraticFactor k s * nodes (space k * lineWidth k)

def fastFactor (k s : Nat) :=
  largeSpaceFactor k s * nodes (largeSpace k s * lineWidth k)

variable {k s : Nat}

theorem quadratic_syntax (hk : 0 < k) (hspace : syntaxThreshold k ≤ s) (n : Nat) :
    ∃ d l, Refutes (hardFormula k s n) 1 s Syntactic d l ∧
      l ≤ slowFactor k s * (n+1)^2 := by
  obtain ⟨_, _, path, len⟩ := length_upper_clausal hk (le_refl (space k)) s n
  obtain ⟨d, l, run, hlen⟩ := syntactic_of_clausal (sizes hk s n).2.2 path
  refine ⟨d, l, raise_bounds hspace le_rfl run, hlen.trans ?_⟩
  rw [slowFactor, Nat.mul_right_comm (quadraticFactor k s)]
  exact Nat.mul_le_mul_right _ len

theorem linear_syntax (hk : 0 < k) (s n : Nat) :
    ∃ d l, Refutes (hardFormula k s n) 1 (largerSpace k s) Syntactic d l ∧
      l ≤ fastFactor k s * (n+1) := by
  obtain ⟨_, _, path, len⟩ := linear_length_clausal hk s n
  obtain ⟨d, l, run, hlen⟩ := syntactic_of_clausal (sizes hk s n).2.2 path
  refine ⟨d, l, run, hlen.trans ?_⟩
  rw [fastFactor, Nat.mul_right_comm (largeSpaceFactor k s)]
  exact Nat.mul_le_mul_right _ len

theorem time_space_gap : TimeSpaceGap := by
  intro k hk
  refine ⟨syntaxThreshold k, fun s hspace => ⟨largerSpace k s, linearFactor k s, slowFactor k s,
    fastFactor k s, ?_, fun n => ?_⟩⟩
  · have := lt_largeSpace hk s
    unfold largerSpace syntaxSpace
    omega
  · obtain ⟨lo, hi, width⟩ := sizes hk s n
    exact ⟨hardFormula k s n, ⟨lo, hi⟩, width, fun _ _ h => length_lower hk h,
      quadratic_syntax hk hspace n, fun _ _ _ h => any_space_lower hk h, linear_syntax hk s n⟩

end B0006
