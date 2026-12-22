module

public import B0040.Statements.Reduce

@[expose] public section

namespace B0040

def LinSys.expand {q : ℕ} (S : LinSys q) (r : S.R) : List S.V :=
  (S.row r).flatMap fun x => List.replicate x.2.val x.1

inductive LVar {q : ℕ} (S : LinSys q) where
  | base (v : S.V)
  | o
  | pr (x : Σ r : S.R, {ii : Fin (S.row r).length × Fin (S.row r).length // ii.1 ≠ ii.2})
  | sm (x : Σ r : S.R, Fin (S.expand r).length)
  | ng (x : Σ r : S.R, Fin (S.expand r).length)
  | sm' (v : S.V) (i : Fin q)
  | ng' (v : S.V) (i : Fin q)
  deriving DecidableEq, Fintype

namespace LinSys

variable {q : ℕ} (S : LinSys q)

def sig (r : S.R) (i : ℕ) : LVar S :=
  if h : 0 < i ∧ i ≤ (S.expand r).length then LVar.sm ⟨r, ⟨i - 1, by omega⟩⟩ else LVar.o

def sig' (v : S.V) (i : ℕ) : LVar S :=
  if h : 0 < i ∧ i ≤ q then LVar.sm' v ⟨i - 1, by omega⟩ else LVar.o

noncomputable def rowCons (m : ℕ) (r : S.R) : List (LinCons (LVar S) m) :=
  ((Finset.univ : Finset {ii : Fin (S.row r).length × Fin (S.row r).length //
      ii.1 ≠ ii.2}).toList.map fun ii =>
    LinCons.tri (LVar.base (S.row r)[ii.1.1].1) (LVar.base (S.row r)[ii.1.2].1)
      (LVar.pr ⟨r, ii⟩) 0) ++
  ((List.finRange (S.expand r).length).flatMap fun i : Fin (S.expand r).length =>
    [LinCons.tri (S.sig r i.val) (LVar.base (S.expand r)[i]) (LVar.ng ⟨r, i⟩) 0,
      LinCons.tri (LVar.ng ⟨r, i⟩) (LVar.sm ⟨r, i⟩) LVar.o 0]) ++
  [LinCons.tri (S.sig r (S.expand r).length) LVar.o LVar.o
    ((m / q * (S.rhs r).val : ℕ) : ZMod m)]

def varCons (m : ℕ) (v : S.V) : List (LinCons (LVar S) m) :=
  ((List.finRange q).flatMap fun i : Fin q =>
    [LinCons.tri (S.sig' v i.val) (LVar.base v) (LVar.ng' v i) 0,
      LinCons.tri (LVar.ng' v i) (LVar.sm' v i) LVar.o 0]) ++
  [LinCons.tri (S.sig' v q) LVar.o LVar.o 0]

end LinSys

noncomputable def linOf (m : ℕ) {q : ℕ} (S : LinSys q) : LinList m where
  V := LVar S
  cons := LinCons.zero LVar.o :: ((Finset.univ : Finset S.R).toList.flatMap (S.rowCons m) ++
    (Finset.univ : Finset S.V).toList.flatMap (S.varCons m))

noncomputable def toLin (m : ℕ) (P : FinPres) (w : Word P.n) : LinList m :=
  linOf m (reduce (Nat.minFac m) P w)

def bs : FinPres :=
  ⟨2, [[(1, true), (0, true), (0, true), (1, false), (0, false), (0, false), (0, false)]]⟩

def bsWord : Word 2 :=
  [(1, true), (0, true), (1, false), (0, true), (1, true), (0, false), (1, false), (0, false)]

end B0040
