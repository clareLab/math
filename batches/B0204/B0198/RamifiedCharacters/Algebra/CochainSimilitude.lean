module

public import B0198.RamifiedCharacters.Algebra.SignedCoboundary
import Mathlib.Tactic.LinearCombination

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V]

theorem diagonal_translate (T : V →+ V) (i : Bits) (x : Coefficients V) :
    diagonalAction T (translate i x) = translate i (diagonalAction T x) := by
  obtain ⟨a, b, c, d⟩ := x
  have act (w x y z : V) : diagonalAction T (w, x, y, z) = (T w, T x, T y, T z) := rfl
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [translate, act]

theorem cochain_similitude : Statements.CochainSimilitude := by
  intro V _ q T u hu hQ i j x y p α
  have hB (a b : V) : q.B (T a) (T b) = u * q.B a b := by
    have e := q.polar (T a) (T b)
    rw [← map_add, hQ, hQ, hQ, q.polar] at e
    linear_combination -e
  let D := diagonalAction T
  have hp (v w : Coefficients V) : pair q (D v) (D w) = u * pair q v w := by
    rw [pair, pair, mul_add]
    exact congrArg₂ (· + ·) (hB _ _) (hB _ _)
  have hc (v w : Coefficients V) :
      contraction q (D v) (D w) = u * contraction q v w := by
    rw [contraction, contraction, hp]
    change _ + 2 * q.B (T v.2.2.2) (T w.2.1 + T w.2.2.1) = _
    rw [← map_add, hB]
    ring
  have hk : correction q i (D y) = u * correction q i y := by
    obtain ⟨a, b, c, d⟩ := y
    change correction q i (T a, T b, T c, T d) = _
    simp only [correction, hB, hQ]
    ring
  have hz : 2 * central q i j (D x) (D y) α = u * (2 * central q i j x y α) := by
    have fst (v : Coefficients V) : (D v).1 = T v.1 := rfl
    have snd (v : Coefficients V) : (D v).2.1 = T v.2.1 := rfl
    simp only [central, fst, snd, hB, hQ]
    linear_combination -bit j.a * α * hu
  rw [cochain, cochain, ← diagonal_translate, ← map_add, hc, hp, hk, hz]
  ring

end B0198.RamifiedCharacters
