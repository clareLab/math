import B0004.Statements.Construction

namespace B0024.Statements

open Finset B0004.Statements

def groupSize (m b : ℕ) : ℕ := (m + b - 1) / b

theorem clauses_pos {H : SAT3} {b : ℕ} (r : Fin (groupSize H.clauses.length b)) :
    0 < H.clauses.length := by
  have hr := r.isLt
  by_contra h0
  have hz : groupSize H.clauses.length b = 0 := by
    rw [groupSize, show H.clauses.length = 0 by omega, zero_add]
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · rw [hb0, Nat.div_zero]
    · exact Nat.div_eq_of_lt (by omega)
  omega

def groupClause (H : SAT3) (b i : ℕ) (r : Fin (groupSize H.clauses.length b)) :
    Fin 3 → Fin H.n × Bool :=
  H.clauses.get ⟨(i * groupSize H.clauses.length b + r) % H.clauses.length,
    Nat.mod_lt _ (clauses_pos r)⟩

def groupScope (H : SAT3) (b i : ℕ) (t : Fin (3 * groupSize H.clauses.length b)) : Fin H.n :=
  (groupClause H b i ⟨t / 3, by have := t.isLt; omega⟩ ⟨t % 3, by omega⟩).1

def groupWords (H : SAT3) (b i : ℕ) : Finset ℕ :=
  (range (2 ^ (3 * groupSize H.clauses.length b))).filter fun u =>
    ∀ r : Fin (groupSize H.clauses.length b), ∃ k : Fin 3,
      u.testBit (3 * r + k) = (groupClause H b i r k).2

def groupCSP (H : SAT3) (b : ℕ) : CSP where
  n := H.n
  w := 3 * groupSize H.clauses.length b
  cons := (List.finRange b).map fun i : Fin b => (groupScope H b i, groupWords H b i)

def reduceGrouped (H : SAT3) (b : ℕ) : CNF (daSystem (groupCSP H b)
    (6 * groupSize H.clauses.length b)).Var :=
  reduceCSP (groupCSP H b) (6 * groupSize H.clauses.length b)

/-- R0064 3-SAT to exact 3-SAT with clauses times bias linear in the number of groups: for every
  b >= 1 an explicit map, running time not claimed, sends each 3-CNF with m clauses of three
  literals each (repeats allowed) to an exact 3-CNF with M clauses, satisfiable exactly when the
  3-CNF is, by cutting its clause list cyclically into b groups of g = ceil(m/b) clauses (group
  i < b takes clauses ig to ig+g-1 modulo m), turning each group into one constraint on its 3g
  literal positions that allows exactly the assignments satisfying all its clauses, and passing
  the b constraints through the compiler of R0012 to R0014 at level e = 6g; then
  M·β <= 1024(b+1) and M <= 1024(b+1)·2^(6g), where β is the largest single or pairwise solution
  bias of the output under the uniform law on its satisfying assignments (0 if there are none) -/
def GroupedReduction : Prop :=
  ∀ (H : SAT3) (b : ℕ), 1 ≤ b →
    (reduceGrouped H b).Exact3 ∧ ((reduceGrouped H b).Sat ↔ H.Sat) ∧
      ((reduceGrouped H b).card : ℝ) * (reduceGrouped H b).beta ≤ 1024 * ((b : ℝ) + 1) ∧
      (reduceGrouped H b).card ≤ 1024 * (b + 1) * 2 ^ (6 * groupSize H.clauses.length b)

end B0024.Statements
