module

public import B0016.Defs.Distr

@[expose] public section

namespace B0016

open B0016.Statements

abbrev Bits (d : ℕ) : Type := Fin d → Bool

def natBits (d j : ℕ) : Bits d := fun k => j.testBit k.val

def bitsNat {d : ℕ} (a : Bits d) : ℕ :=
  (List.finRange d).foldr (fun k acc => (if a k then 2 ^ k.val else 0) + acc) 0

def lowBits (e k : ℕ) : List Bool := List.ofFn (fun i : Fin e => k.testBit i.val)

def remStep (f r : List Bool) (c : Bool) : List Bool :=
  List.zipWith (fun u v => u ^^ (r.getLastD false && v)) (c :: r.dropLast) f

def prem (f a : List Bool) : List Bool :=
  a.reverse.foldl (remStep f) (List.replicate f.length false)

def monicOf (d k : ℕ) : List Bool := lowBits d k ++ [true]

def noSmallFactor (d k : ℕ) : Bool :=
  (List.range (d / 2)).all fun e =>
    (List.range (2 ^ (e + 1))).all fun j => (prem (lowBits (e + 1) j) (monicOf d k)).any id

def modIndex (d : ℕ) : ℕ := ((List.range (2 ^ d)).find? (noSmallFactor d)).getD 0

def modulus (d : ℕ) : List Bool := monicOf d (modIndex d)

def fzero (d : ℕ) : Bits d := fun _ => false

def fone (d : ℕ) : Bits d := fun i => decide (i.val = 0)

def fadd (d : ℕ) (a b : Bits d) : Bits d := fun i => a i ^^ b i

def xtimeWith (d : ℕ) (m : List Bool) (r : Bits d) : Bits d :=
  fun i => (decide (i.val ≠ 0) && ext r (i.val - 1)) ^^ (ext r (d - 1) && m.getD i.val false)

def mat {d : ℕ} (a : Bits d) : Bits d :=
  let l := List.ofFn a
  fun i => l.getD i.val false

theorem mat_eq {d : ℕ} (a : Bits d) : mat a = a := by
  funext i
  simp [mat]

def fmul (d : ℕ) (a b : Bits d) : Bits d :=
  let m := modulus d
  (List.finRange d).reverse.foldl
    (fun r k => mat (fadd d (xtimeWith d m r) (if b k then a else fzero d))) (fzero d)

def mulMat (d : ℕ) (t : Bits d) : Fin d → Fin d → Bool :=
  let cols := List.ofFn fun k : Fin d => List.ofFn (fmul d t (fun l => decide (l = k)))
  fun i k => (cols.getD k.val []).getD i.val false

theorem mulMat_apply (d : ℕ) (t : Bits d) (i k : Fin d) :
    mulMat d t i k = fmul d t (fun l => decide (l = k)) i := by
  simp [mulMat]

def matVec {a b : ℕ} (M : Fin a → Fin b → Bool) (x : Fin b → Bool) : Fin a → Bool :=
  fun i => (List.finRange b).foldl (fun acc k => acc ^^ (M i k && x k)) false

def tag {n d : ℕ} (z : Fin n → Bits d) (x : Fin n → Bool) : Bits d :=
  fun k => (List.finRange n).foldl (fun acc i => acc ^^ (x i && z i k)) false

def unitVec (d : ℕ) {n : ℕ} (i l : Fin n) : Bits d := if l = i then fone d else fzero d

def pt (d : ℕ) {n : ℕ} (A₀ A₁ : Fin n → Bits d) (i : Fin n) (t : Bits d) : Fin n → Bits d :=
  fun l => fadd d (A₀ l) (fmul d t (fadd d (A₁ l) (unitVec d i l)))

end B0016
