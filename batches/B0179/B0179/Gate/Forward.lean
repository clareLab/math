module

public import B0179.Gate.Span

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula RankProfile

universe u

namespace Circuit

variable {R : Type u} [Ring R] {n : ℕ}

abbrev Space (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n

def blocks (P Q S : RM R n n) : Matrix (Space n) (Fin n) R := fromRows P (fromRows Q S)

def vec {M : Type*} (u v w : Fin n → M) : Space n → M := Sum.elim u (Sum.elim v w)

def put {M : Type*} [Zero M] (i : Fin 3) (y : Fin n → M) : Space n → M :=
  ![vec y 0 0, vec 0 y 0, vec 0 0 y] i

def part {M : Type*} (i : Fin 3) (z : Space n → M) : Fin n → M :=
  ![z ∘ Sum.inl, z ∘ Sum.inr ∘ Sum.inl, z ∘ Sum.inr ∘ Sum.inr] i

section Vectors

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem smulVec_blocks (P Q S : RM R n n) (y : Fin n → M) :
    smulVec (blocks P Q S) y = vec (smulVec P y) (smulVec Q y) (smulVec S y) := by
  simp only [blocks, fromRows_smulVec]
  rfl

omit [Module R M] in
theorem vec_add (u v w u' v' w' : Fin n → M) :
    vec u v w + vec u' v' w' = vec (u + u') (v + v') (w + w') := by
  simp only [vec, sumElim_add_sumElim]

omit [Module R M] in
theorem vec_eq_zero (u v w : Fin n → M) : vec u v w = 0 ↔ u = 0 ∧ v = 0 ∧ w = 0 := by
  simp only [vec, sumElim_eq_zero]

omit [Module R M] in
theorem part_add (i : Fin 3) (z z' : Space n → M) : part i (z + z') = part i z + part i z' := by
  fin_cases i <;> rfl

omit [Module R M] in
theorem part_zero (i : Fin 3) : part i (0 : Space n → M) = 0 := by
  fin_cases i <;> rfl

omit [Module R M] in
theorem part_put (i j : Fin 3) (y : Fin n → M) : part i (put j y) = if i = j then y else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

omit [AddCommGroup M] [Module R M] in
theorem ext_part {z z' : Space n → M} (h : ∀ i, part i z = part i z') : z = z' := by
  funext k
  rcases k with k | k | k
  · exact congrFun (h 0) k
  · exact congrFun (h 1) k
  · exact congrFun (h 2) k

omit [Module R M] in
theorem eq_put (z : Space n → M) :
    z = put 0 (part 0 z) + put 1 (part 1 z) + put 2 (part 2 z) := by
  refine ext_part fun i => ?_
  fin_cases i <;> simp [part_add, part_put]

end Vectors

def spaceEquiv (n : ℕ) : Fin (n + (n + n)) ≃ Space n :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

theorem source_ne_target (p : Fin 3) : source p ≠ target p := by
  fin_cases p <;> decide

variable (C : Circuit) (x : Fin C.names → RM R n n)

def labelMatrix : C.Label → Matrix (Space n) (Fin n) R
  | Sum.inl i => ![blocks 1 0 0, blocks 0 1 0, blocks 0 0 1] i
  | Sum.inr (Sum.inl (p, a)) => ![blocks 1 (-x a) 0, blocks 0 1 (-x a), blocks 1 0 (-x a)] p
  | Sum.inr (Sum.inr g) => blocks 1 (-x (C.addGate g).1) (-x (C.addGate g).2.1)

def matrixConfiguration : Fin C.size → RM R (n + (n + n)) n :=
  configuration (spaceEquiv n) (C.labelMatrix x)

section Values

variable {M : Type*} [AddCommGroup M] [Module R M] (y : Fin n → M)

theorem smulVec_axis (i : Fin 3) : smulVec (C.labelMatrix x (C.axis i)) y = put i y := by
  fin_cases i <;> simp [labelMatrix, axis, put, smulVec_blocks, one_smulVec, zero_smulVec]

theorem smulVec_graph (p : Fin 3) (a : Fin C.names) :
    smulVec (C.labelMatrix x (C.graph p a)) y =
      put (source p) y + put (target p) (-smulVec (x a) y) := by
  fin_cases p <;> simp [labelMatrix, graph, put, source, target, smulVec_blocks, one_smulVec,
    zero_smulVec, neg_smulVec, vec_add]

theorem smulVec_adder (g : Fin C.addGates) :
    smulVec (C.labelMatrix x (C.adder g)) y =
      put 0 y + put 1 (-smulVec (x (C.addGate g).1) y) +
        put 2 (-smulVec (x (C.addGate g).2.1) y) := by
  simp [labelMatrix, adder, put, smulVec_blocks, one_smulVec, neg_smulVec, vec_add]

end Values

end Circuit

end B0179
