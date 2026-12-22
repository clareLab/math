import B0004.Statements.Construction

namespace B0004.Statements

open Finset

section Sparse

variable {V : Type} [DecidableEq V]

def CNF.twoTrueCount (F : CNF V) (x : V → Bool) : ℕ :=
  (F.filter fun c => (c.filter fun l => x l.1 = l.2).card = 2).card

def CNF.SatFewTwoTrue (F : CNF V) (k : ℕ) : Prop := ∃ x : V → Bool, F.Holds x ∧ F.twoTrueCount x ≤ k

end Sparse

structure VecInst where
  h : ℕ
  cols : List (Fin h → Bool)
  target : Fin h → Bool

def VecInst.Yes (I : VecInst) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin I.cols.length), S.card ≤ k ∧
    ∀ i : Fin I.h, decide (Odd (S.filter fun p => I.cols.get p i = true).card) = I.target i

inductive VSym (k Q : ℕ) : Type
  | one : VSym k Q
  | sel : Fin k → Fin Q → VSym k Q
  | pre : Fin k → Fin Q → VSym k Q
  deriving DecidableEq, Fintype

section VectorSystem

variable {k Q : ℕ}

def vPrefixEq (a : Fin k) (p : Fin Q) : List (VSym k Q) :=
  if (p : ℕ) = 0 then [.pre a p, .sel a p] else [.pre a p, .pre a (predPos p), .sel a p]

def vPrefixCond (a : Fin k) (p : Fin Q) : CondXor (VSym k Q) :=
  ⟨.sel a p, if (p : ℕ) = 0 then [] else [.pre a (predPos p)]⟩

def vecSystem (I : VecInst) (k : ℕ) : System (VSym k (I.cols.length + 1)) where
  eqs := ([.one], true) :: ((List.finRange k).flatMap fun a =>
      (List.finRange (I.cols.length + 1)).map (fun p => (vPrefixEq a p, false)) ++
        [([.pre a (Fin.last _), .one], false)]) ++
    (List.finRange I.h).map fun i =>
      (.one :: (List.finRange k).flatMap fun a =>
        ((List.finRange I.cols.length).filter fun p => I.cols.get p i).map fun p => .sel a p.succ,
        !I.target i)
  conds := (List.finRange k).flatMap fun a =>
    (List.finRange (I.cols.length + 1)).map (vPrefixCond a)

def reduceVec (I : VecInst) (k : ℕ) : CNF (vecSystem I k).Var := (vecSystem I k).compile

end VectorSystem

def CompilerExceptions : Prop :=
  ∀ (P : CSP) (e : ℕ) (x : (addrSystem P e).Var → Bool), (reduceCSP P e).Holds x →
    (reduceCSP P e).twoTrueCount x = 18 * P.cons.length

/-- R0016 Binary vector sum to exact 3-SAT with 6k two-true clauses: an explicit map, running time
  not claimed, sends n binary vectors of length h, a target and k to an exact 3-CNF with at most
  256(k+1)(n+2)(h+1) clauses that is satisfiable exactly when at most k of the vectors sum to the
  target over GF(2) and in which every model has exactly 6k clauses with exactly two true literals
  -/
def VectorToSparse : Prop :=
  ∀ (I : VecInst) (k : ℕ),
    (reduceVec I k).Exact3 ∧ ((reduceVec I k).Sat ↔ I.Yes k) ∧
      (∀ x, (reduceVec I k).Holds x → (reduceVec I k).twoTrueCount x = 6 * k) ∧
      ((reduceVec I k).SatFewTwoTrue (6 * k) ↔ I.Yes k) ∧
      (reduceVec I k).card ≤ 256 * (k + 1) * (I.cols.length + 2) * (I.h + 1)

end B0004.Statements
