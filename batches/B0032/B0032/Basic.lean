module

public import B0025.Upper
public import B0032.Statements.Main

@[expose] public section

namespace B0032
open B0025.Statements B0032.Statements

theorem works_of_lower {M B : ℕ} (pos : 0 < M)
    (lower : ∀ N k : ℕ, B ≤ N → HasScheme M N k → 2 * (M / 2) + 1 ≤ k) : Works M B :=
  fun N k large => ⟨lower N k large, fun le => B0025.Compression.mono le (B0025.upper pos)⟩

theorem two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h (by omega)

def axisOf (c : ℕ) : Fin 2 := if c % 2 = 0 then 0 else 1

def hyp {N : ℕ} (c : ℕ) (x : Fin 2 → Fin N) : Bool := cut (axisOf c) (c / 2) x

theorem hyp_code {N : ℕ} (j : Fin 2) (t : ℕ) : hyp (N := N) (j + 2 * t) = cut j t := by
  have lt := j.isLt
  have h1 : axisOf (j + 2 * t) = j := by
    rcases two_cases j with rfl | rfl
    · show axisOf (0 + 2 * t) = 0
      unfold axisOf
      rw [ite_eq_left (by omega)]
    · show axisOf (1 + 2 * t) = 1
      unfold axisOf
      rw [ite_eq_right (by omega)]
  have h2 : (j + 2 * t) / 2 = t := by omega
  funext x
  simp only [hyp, h1, h2]

end B0032
