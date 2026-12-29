module

public import B0181.Configuration.TripleSystem

@[expose] public section

open B0178

namespace B0181

variable {Λ K : Type} [Field K]

def negateTerms (l : List (Bool × Λ)) : List (Bool × Λ) := l.map (Prod.map Bool.not id)

theorem signedSum_append (v : Λ → K) (l r : List (Bool × Λ)) :
    signedSum v (l ++ r) = signedSum v l + signedSum v r := by
  simp [signedSum]

theorem signedSum_negateTerms (v : Λ → K) (l : List (Bool × Λ)) :
    signedSum v (negateTerms l) = -signedSum v l := by
  induction l with
  | nil => simp [negateTerms, signedSum]
  | cons a l ih =>
    rw [show negateTerms (a :: l) = [(!a.1, a.2)] ++ negateTerms l from rfl,
      show a :: l = [a] ++ l from rfl, signedSum_append, signedSum_append, ih]
    cases h : a.1 <;> simp [signedSum, signedValue, h, add_comm]

namespace TripleLabel

variable {ι J : Type}

abbrev Relation (ι J : Type) := List (Bool × TripleLabel ι J)

def leftTerms (i : ι) : Relation ι J := List.ofFn fun a : Fin 3 => (true, first (i, a))

def rightTerms (i : ι) : Relation ι J := List.ofFn fun a : Fin 3 => (true, second (i, a))

def imageTerms (i : ι) (j : J) : Relation ι J :=
  List.ofFn fun a : Fin 3 => (true, image (i, a) j)

def productTerms (i j : ι) : Relation ι J :=
  (List.ofFn fun a : Fin 3 => List.ofFn fun b : Fin 3 => (true, product (i, a) (j, b))).flatten

def constantTerms (z : ℤ) : Relation ι J :=
  if 0 ≤ z then List.replicate z.natAbs (true, (system ι J).one)
  else List.replicate z.natAbs (false, (system ι J).one)

variable (v : TripleLabel ι J → K)

theorem signedSum_leftTerms (i : ι) : signedSum v (leftTerms i) = leftSum v i := by
  simp [leftTerms, signedSum, Fin.sum_univ_succ, signedValue, leftSum]

theorem signedSum_rightTerms (i : ι) : signedSum v (rightTerms i) = rightSum v i := by
  simp [rightTerms, signedSum, Fin.sum_univ_succ, signedValue, rightSum]

theorem signedSum_imageTerms (i : ι) (j : J) : signedSum v (imageTerms i j) = imageSum v i j := by
  simp [imageTerms, signedSum, Fin.sum_univ_succ, signedValue, imageSum]

theorem signedSum_productTerms (i j : ι) : signedSum v (productTerms i j) = productSum v i j := by
  simp [productTerms, signedSum, List.ofFn_succ, Fin.sum_univ_succ, signedValue, productSum,
    add_assoc]

theorem signedSum_constantTerms (h1 : v (system ι J).one = 1) (z : ℤ) :
    signedSum v (constantTerms z) = z := by
  cases z with
  | ofNat n => simp [constantTerms, signedSum, signedValue, h1, List.sum_replicate]
  | negSucc n => simp [constantTerms, signedSum, signedValue, h1, List.sum_replicate]

variable {m k : ℕ}

open DifferencePolynomial

def terms (idx : DifferencePolynomial m k → ι) :
    DifferencePolynomial m k → Relation ι (Fin k)
  | var i => leftTerms (idx (var i))
  | const z => constantTerms z
  | add f g => leftTerms (idx f) ++ leftTerms (idx g)
  | mul f g => productTerms (idx f) (idx g)
  | neg f => negateTerms (leftTerms (idx f))
  | apply j f => imageTerms (idx f) j

def equation (idx : DifferencePolynomial m k → ι) (f : DifferencePolynomial m k) :
    Relation ι (Fin k) := leftTerms (idx f) ++ negateTerms (terms idx f)

def equality (i : ι) : Relation ι J := leftTerms i ++ negateTerms (rightTerms i)

theorem signedSum_equality (i : ι) : signedSum v (equality i) = 0 ↔ leftSum v i = rightSum v i := by
  rw [equality, signedSum_append, signedSum_negateTerms, signedSum_leftTerms,
    signedSum_rightTerms, ← sub_eq_add_neg, sub_eq_zero]

theorem signedSum_equation (c : TripleLabel ι (Fin k) → K)
    (idx : DifferencePolynomial m k → ι) (f : DifferencePolynomial m k) :
    signedSum c (equation idx f) = 0 ↔ leftSum c (idx f) = signedSum c (terms idx f) := by
  rw [equation, signedSum_append, signedSum_negateTerms, signedSum_leftTerms, ← sub_eq_add_neg,
    sub_eq_zero]

end TripleLabel

end B0181
