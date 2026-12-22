module

public import B0013.TapeCompose
public import B0013.UniformCompiler

@[expose] public section

namespace B0013.SingleTape
open Statements Wide Wide.Uniform Polynomial

noncomputable def sourcePoly (c : Nat) : Polynomial Nat :=
  let X := Polynomial.X (R := Nat)
  2*X+1 + (1+C c*X*(2+3*(2*X+3)))

theorem source_bound {n M c : Nat} (few : M ≤ c*n) (f : Three n M) :
    (sourceWord f).length ≤ (sourcePoly c).eval n := by
  have width : Width (source f) 3 := by
    intro l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    simp
  have idx : Indexed (source f) n := by
    intro l hl t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact (f i j).1.isLt
  have count : (source f).length ≤ c*n := by simpa [source] using few
  change Bits.width (unary n, source f) ≤ _
  simp only [Bits.width_pair, Bits.width_word, length_unary, sourcePoly,
    eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat]
  exact Nat.add_le_add_left ((formula_bits width idx).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)) _

theorem transfer {d e B c : Nat} {g : Nat → Nat} (mono : Monotone g)
    (reduce : ∃ (m : Model) (P Q : Polynomial Nat), ∀ (n M : Nat) (f : Three n M), 0 < M →
      ∃ p : Instance, Outputs m (sourceWord f) (instanceWord p) (P.eval (sourceWord f).length) ∧
        Legal d p ∧ (GameTrue p ↔ ¬ HasSolution f) ∧ existential p ^ e ≤ B * M ∧
        (instanceWord p).length ≤ Q.eval (n + M))
    (solve : ∃ (m : Model) (P : Polynomial Nat), ∀ p : Instance, Legal d p → ∃ b : Bool,
      Halts m (instanceWord p) b (2 ^ g (existential p ^ e) * P.eval (instanceWord p).length) ∧
        (b = true ↔ GameTrue p)) :
    ∃ (m : Model) (P : Polynomial Nat), ∀ (n M : Nat) (f : Three n M), 0 < M → M ≤ c * n →
      ∃ b : Bool, Halts m (sourceWord f) b (2 ^ g (B * c * n) * P.eval n) ∧
        (b = true ↔ HasSolution f) := by
  obtain ⟨front, P, Q, reduce⟩ := reduce
  obtain ⟨back, R, solve⟩ := solve
  let full := Compose.join front back
  refine ⟨{full with answer := fun q => !(full.answer q)},
    (P.comp (sourcePoly c) + 1) + R.comp (Q.comp (Polynomial.X + C c * Polynomial.X)),
    fun n M f pos few => ?_⟩
  obtain ⟨p, out, legal, game, small, long⟩ := reduce n M f pos
  obtain ⟨b, run, correct⟩ := solve p legal
  obtain ⟨i, le, final, path, stop, ans⟩ := Compose.compose front back out run
  refine ⟨!b, ⟨i, le.trans ?_, final, path, stop, congrArg Bool.not ans⟩, ?_⟩
  · have grow : g (existential p ^ e) ≤ g (B * c * n) := by
      apply mono
      rw [mul_assoc]
      exact small.trans (Nat.mul_le_mul_left B few)
    have size : (instanceWord p).length ≤ Q.eval (n + c * n) :=
      long.trans (Bits.eval_mono Q (Nat.add_le_add_left few n))
    simp only [eval_add, eval_one, eval_comp, eval_mul, eval_C, eval_X]
    rw [mul_add (2 ^ g (B * c * n))]
    refine Nat.add_le_add ?_ ?_
    · exact (Nat.add_le_add_right (Bits.eval_mono P (source_bound few f)) 1).trans
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) grow) (Bits.eval_mono R size)
  rw [Bool.not_eq_true', ← Bool.not_eq_true, correct, game, not_not]

end B0013.SingleTape
