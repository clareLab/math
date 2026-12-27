module

public import B0156.Comparison.PermutationList

@[expose] public section

namespace B0156

open Equiv

section Definitions

variable {W : Type*} [DecidableEq W]

def fourSetList (a b c d : W) : List (ℤ × Perm W) :=
  [(2, 1), (2, swap a b * swap c d), (2, swap a c * swap b d), (2, swap a d * swap b c),
    (-1, swap a b * swap b c), (-1, swap a c * swap c b), (-1, swap a b * swap b d),
    (-1, swap a d * swap d b), (-1, swap a c * swap c d), (-1, swap a d * swap d c),
    (-1, swap b c * swap c d), (-1, swap b d * swap d c)]

def kleinFourList (a b c d : W) : List (ℤ × Perm W) :=
  [(1, 1), (1, swap a b * swap c d), (1, swap a c * swap b d), (1, swap a d * swap b c)]

def alternatingFourList (a b c d : W) : List (ℤ × Perm W) :=
  [(1, 1), (1, swap a b * swap c d), (1, swap a c * swap b d), (1, swap a d * swap b c),
    (1, swap a b * swap b c), (1, swap a c * swap c b), (1, swap a b * swap b d),
    (1, swap a d * swap d b), (1, swap a c * swap c d), (1, swap a d * swap d c),
    (1, swap b c * swap c d), (1, swap b d * swap d c)]

def fiveSetList (x p q r t : W) : List (ℤ × Perm W) :=
  fourSetList x q r t ++ fourSetList x p r t ++ fourSetList x p q t ++ fourSetList x p q r ++
    listScale (-1) (fourSetList p q r t)

end Definitions

def omittedFourSetList (i : Fin 5) : List (ℤ × Perm (Fin 5)) :=
  fourSetList (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) (i.succAbove 3)

def omittedKleinFourList (i : Fin 5) : List (ℤ × Perm (Fin 5)) :=
  kleinFourList (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) (i.succAbove 3)

def omittedAlternatingFourList (i : Fin 5) : List (ℤ × Perm (Fin 5)) :=
  alternatingFourList (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) (i.succAbove 3)

def signedFiveSetList (i : Fin 5) : List (ℤ × Perm (Fin 5)) :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).flatMap fun j =>
    if j = i then listScale (-1) (omittedFourSetList j) else omittedFourSetList j

lemma fourSetList_sq_coefficients :
    SameCoefficients (codeList (listProduct (fourSetList (0 : Fin 4) 1 2 3) (fourSetList 0 1 2 3)))
      (codeList (listScale 12 (fourSetList (0 : Fin 4) 1 2 3))) = true := by
  decide +kernel

lemma fourSetList_inverse_coefficients :
    SameCoefficients (codeList (listInverse (fourSetList (0 : Fin 4) 1 2 3)))
      (codeList (fourSetList (0 : Fin 4) 1 2 3)) = true := by
  decide +kernel

lemma fourSetList_swap_coefficients :
    SameCoefficients (codeList (fourSetList (1 : Fin 4) 0 2 3))
        (codeList (fourSetList (0 : Fin 4) 1 2 3)) = true ∧
      SameCoefficients (codeList (fourSetList (0 : Fin 4) 2 1 3))
        (codeList (fourSetList (0 : Fin 4) 1 2 3)) = true ∧
      SameCoefficients (codeList (fourSetList (0 : Fin 4) 1 3 2))
        (codeList (fourSetList (0 : Fin 4) 1 2 3)) = true := by
  decide +kernel

lemma omittedFourSetList_sq_coefficients (i : Fin 5) :
    SameCoefficients (codeList (listProduct (omittedFourSetList i) (omittedFourSetList i)))
      (codeList (listScale 12 (omittedFourSetList i))) = true := by
  revert i
  decide +kernel

lemma omittedFourSetList_inverse_coefficients (i : Fin 5) :
    SameCoefficients (codeList (listInverse (omittedFourSetList i)))
      (codeList (omittedFourSetList i)) = true := by
  revert i
  decide +kernel

lemma omittedFourSetList_factor_coefficients (i : Fin 5) :
    SameCoefficients (codeList (listScale 4 (omittedFourSetList i)))
      (codeList (listProduct (omittedKleinFourList i)
        ((12, 1) :: listScale (-1) (omittedAlternatingFourList i)))) = true := by
  revert i
  decide +kernel

lemma signedFiveSetList_klein_coefficients (i : Fin 5) :
    SameCoefficients (codeList (listProduct (signedFiveSetList i) (omittedKleinFourList i)))
      [] = true := by
  revert i
  decide +kernel

lemma fiveSetList_coefficients :
    SameCoefficients (codeList (fiveSetList (0 : Fin 5) 1 2 3 4))
      (codeList (signedFiveSetList 0)) = true := by
  decide +kernel

end B0156
