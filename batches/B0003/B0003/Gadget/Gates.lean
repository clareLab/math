import B0003.Parity

namespace B0003

open Statements

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem litVal_neg (a : ℕ → Bool) (l : Lit) : litVal a (neg l) = !litVal a l := by
  simp only [litVal, neg]; cases a l.1 <;> cases l.2 <;> rfl

theorem litVal_not (a : ℕ → Bool) (v : ℕ) (b : Bool) : litVal a (v, !b) = !litVal a (v, b) := by
  simp only [litVal]; cases a v <;> cases b <;> rfl

theorem litVal_true (a : ℕ → Bool) (z : ℕ) : litVal a (z, true) = a z := by simp [litVal]

theorem litVal_false (a : ℕ → Bool) (z : ℕ) : litVal a (z, false) = !a z := by simp [litVal]

theorem litVal_mask (a : ℕ → Bool) (v : ℕ) (b X μ : Bool) (h : a v = (X ^^ μ)) :
    litVal a (v, b) = ((X == b) ^^ μ) := by
  simp only [litVal, h]; cases X <;> cases b <;> cases μ <;> rfl

theorem holds_append (a : ℕ → Bool) (G G' : CNF) :
    holds a (G ++ G') = (holds a G && holds a G') := by simp [holds]

theorem holds_flatMap {α : Type} (a : ℕ → Bool) (l : List α) (f : α → CNF) :
    holds a (l.flatMap f) = l.all (fun e => holds a (f e)) := by simp [holds, List.all_flatMap]

theorem holds_majC (a : ℕ → Bool) (z : ℕ) (u v w : Lit) :
    holds a (majC z u v w) = (a z == maj (litVal a u) (litVal a v) (litVal a w)) := by
  simp only [holds, majC, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    litVal_neg, litVal_true, litVal_false]
  cases litVal a u <;> cases litVal a v <;> cases litVal a w <;> cases a z <;> rfl

theorem holds_xorC (a : ℕ → Bool) (x y t : ℕ) :
    holds a (xorC x y t) = (a t == (a x ^^ a y)) := by
  simp only [holds, xorC, List.all_cons, List.all_nil, List.any_cons, List.any_nil, litVal_true,
    litVal_false]
  cases a x <;> cases a y <;> cases a t <;> rfl

theorem holds_eqC (a : ℕ → Bool) (u v w : ℕ) : holds a (eqC u v w) = (a u == a v) := by
  simp only [holds, eqC, List.all_cons, List.all_nil, List.any_cons, List.any_nil, litVal_true,
    litVal_false]
  cases a u <;> cases a v <;> cases a w <;> rfl

theorem holds_clauseC (a : ℕ → Bool) (o n j : ℕ) (l₀ l₁ l₂ : Lit) :
    holds a (clauseC o n j [l₀, l₁, l₂]) =
      ((a (o + 1 + n + j) ==
          maj (litVal a (o + 1 + l₀.1, l₀.2)) (litVal a (o + 1 + l₁.1, l₁.2)) (!a o)) &&
        ((a (o + 1 + n + j) || litVal a (o + 1 + l₂.1, l₂.2) || a o) &&
          (!a (o + 1 + n + j) || !litVal a (o + 1 + l₂.1, l₂.2) || !a o))) := by
  simp only [clauseC, holds_append, holds_majC, litVal_false]
  simp only [holds, List.all_cons, List.all_nil, List.any_cons, List.any_nil, litVal_true,
    litVal_false, litVal_not]
  cases a (o + 1 + n + j) <;> cases litVal a (o + 1 + l₀.1, l₀.2) <;>
    cases litVal a (o + 1 + l₁.1, l₁.2) <;> cases litVal a (o + 1 + l₂.1, l₂.2) <;> cases a o <;>
    rfl

theorem holds_stepC (a : ℕ → Bool) (o n m i : ℕ) :
    holds a (stepC o n m i) = true ↔
      a (o + 1 + 2 * n + m + 3 * i) = maj (a (accIdx o n m i)) (a (o + 2 + n + m + i)) (!a o) ∧
      a (o + 2 + 2 * n + m + 3 * i) = maj (a (accIdx o n m i)) (a (o + 2 + n + m + i)) (a o) ∧
      a (o + 3 + 2 * n + m + 3 * i) =
        maj (a (o + 1 + 2 * n + m + 3 * i)) (!a (o + 2 + 2 * n + m + 3 * i)) (a o) := by
  simp only [stepC, holds_append, holds_majC, litVal_true, litVal_false, Bool.and_eq_true,
    beq_iff_eq, and_assoc]

theorem holds_sideC (a : ℕ → Bool) (n : ℕ) (F : CNF) (s : Fin n → Bool) (o t : ℕ) :
    holds a (sideC n F s o t) = true ↔
      (∀ j < F.length, holds a (clauseC o n j (F.getD j [])) = true) ∧
      (∀ i < n, a (o + 1 + n + F.length + i) = a (if ext s i then o + 1 + i else o)) ∧
      (∀ i < n - 1, holds a (stepC o n F.length i) = true) := by
  simp only [sideC, holds_append, holds_flatMap, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, termC, holds_eqC, beq_iff_eq, and_assoc]

theorem maj_or (A B μ : Bool) : maj (A ^^ μ) (B ^^ μ) (!μ) = ((A || B) ^^ μ) := by
  cases A <;> cases B <;> cases μ <;> rfl

theorem maj_and (A B μ : Bool) : maj (A ^^ μ) (B ^^ μ) μ = ((A && B) ^^ μ) := by
  cases A <;> cases B <;> cases μ <;> rfl

theorem maj_xor (A B μ : Bool) :
    maj ((A || B) ^^ μ) (!((A && B) ^^ μ)) μ = ((A ^^ B) ^^ μ) := by
  cases A <;> cases B <;> cases μ <;> rfl

end B0003
