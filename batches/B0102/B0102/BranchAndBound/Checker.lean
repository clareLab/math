module

public import Mathlib.Data.Nat.Dist

@[expose] public section

namespace B0102.BranchAndBound

def field (v i : ℕ) : ℕ := (v >>> (16 * i)) % 65536

structure Instance where
  size : ℕ
  bound : ℕ
  colA : List ℕ
  colB : List ℕ
  onesRow : ℕ
  onesCol : ℕ
  ones : ℕ
  degA : ℕ
  degB : ℕ
deriving DecidableEq

structure State where
  cost : ℕ
  free : ℕ
  mismatch : ℕ
  degRow : ℕ
  degCol : ℕ
  rowInd : ℕ
  colInd : ℕ
  rowSet : ℕ
  colSet : ℕ

def Instance.start (I : Instance) : State where
  cost := 0
  free := I.size
  mismatch := 0
  degRow := I.degA
  degCol := I.degB
  rowInd := I.ones
  colInd := I.ones
  rowSet := 2 ^ I.size - 1
  colSet := 2 ^ I.size - 1

def State.extend (I : Instance) (s : State) (x y : ℕ) : State where
  cost := s.cost + 2 * field s.mismatch (x + I.size * y)
  free := s.free - 1
  mismatch := s.mismatch + (I.colA.getD x 0 ^^^ I.colB.getD y 0)
  degRow := s.degRow - I.colA.getD x 0
  degCol := s.degCol - I.colB.getD y 0
  rowInd := s.rowInd - (I.onesCol <<< (16 * x))
  colInd := s.colInd - (I.onesRow <<< (16 * (I.size * y)))
  rowSet := s.rowSet ^^^ 2 ^ x
  colSet := s.colSet ^^^ 2 ^ y

def spread (set stride : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | _, 0, d, v, t => (v, t, d)
  | i, k + 1, d, v, t =>
    if set.testBit i then
      spread set stride (i + 1) k (d >>> 8) (v + (d % 256) <<< (stride * i)) (t + d % 256)
    else spread set stride (i + 1) k d v t

def State.feasible (I : Instance) (s : State) (va vb K : ℕ) : Bool :=
  let ab := va * I.onesCol
  let bb := I.onesRow * vb
  let base := 2 * s.mismatch + (K + 1024) * I.ones
  let g := (s.rowInd &&& s.colInd) <<< 10
  ((base + s.degRow - (s.degCol + ab + bb)) ||| (base + s.degCol - (s.degRow + ab + bb))) &&& g
    == g

def State.entry (I : Instance) (s : State) (x y : ℕ) : ℕ :=
  2 * field s.mismatch (x + I.size * y) +
    Nat.dist (field s.degRow (x + I.size * y)) (field s.degCol (x + I.size * y))

abbrev Result := Option (List ℕ × List (List (ℕ × ℕ)))

def branch (I : Instance) (rec : List (ℕ × ℕ) → State → List ℕ → Result) (L : List (ℕ × ℕ))
    (s : State) (row : Bool) (line : ℕ) (keep : ℕ → ℕ → Bool) :
    ℕ → ℕ → List ℕ → List (List (ℕ × ℕ)) → Result
  | _, 0, data, D => some (data, D)
  | t, k + 1, data, D =>
    if (if row then s.colSet.testBit t else s.rowSet.testBit t) &&
        keep (if row then line else t) (if row then t else line) then
      match rec ((if row then line else t, if row then t else line) :: L)
          (s.extend I (if row then line else t) (if row then t else line)) data with
      | none => none
      | some (data', D') => branch I rec L s row line keep (t + 1) k data' (D ++ D')
    else branch I rec L s row line keep (t + 1) k data D

def check (I : Instance) : ℕ → List (ℕ × ℕ) → State → List ℕ → Result
  | 0, _, _, _ => none
  | f + 1, L, s, data =>
    if I.bound < s.cost then some (data, [])
    else
      match data with
      | [] => none
      | [_] => none
      | r :: r' :: rest =>
        if r % 4 = 3 then some (rest, [L])
        else
          match spread s.rowSet 16 0 I.size (r >>> 16) 0 0 with
          | (va, sa, _) =>
            match spread s.colSet (16 * I.size) 0 I.size r' 0 0 with
            | (vb, sb, _) =>
              if s.feasible I va vb ((r >>> 7) % 256) then
                if r % 4 = 0 then
                  if I.bound + s.free * ((r >>> 7) % 256) < sa + sb + s.cost then some (rest, [])
                  else none
                else
                  if (if r % 4 = 1 then s.rowSet.testBit ((r >>> 2) % 32)
                      else s.colSet.testBit ((r >>> 2) % 32)) then
                    branch I (check I f) L s (r % 4 = 1) ((r >>> 2) % 32)
                      (fun x y => s.entry I x y + (r >>> 7) % 256 + (sa + sb + s.cost) ≤
                        I.bound + s.free * ((r >>> 7) % 256) + field va x +
                          field vb (I.size * y)) 0 I.size rest []
                  else none
              else none

def build (I : Instance) : List (ℕ × ℕ) → Option State
  | [] => some I.start
  | (x, y) :: L =>
    match build I L with
    | none => none
    | some s => if s.rowSet.testBit x && s.colSet.testBit y then some (s.extend I x y) else none

def checkParts (I : Instance) :
    List (List (ℕ × ℕ)) → List ℕ → List (List (ℕ × ℕ)) → List (List (ℕ × ℕ)) → Bool
  | [], data, acc, D => data.isEmpty && acc == D
  | L :: Ls, data, acc, D =>
    match build I L with
    | none => false
    | some s =>
      match check I (I.size + 1) L s data with
      | none => false
      | some (rest, D') => checkParts I Ls rest (acc ++ D') D

def packStride (stride : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => packStride stride f k + f k <<< (stride * k)

def packMatrix (n : ℕ) (F : ℕ → ℕ → ℕ) : ℕ :=
  packStride 16 (fun i => F (i % n) (i / n)) (n * n)

def countBelow (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countBelow p k + if p k then 1 else 0

def Instance.ofGraphs (n bound : ℕ) (adjA adjB : ℕ → ℕ → Bool) : Instance where
  size := n
  bound := bound
  colA := (List.range n).map fun x0 => packMatrix n fun x _ => if adjA x x0 then 1 else 0
  colB := (List.range n).map fun y0 => packMatrix n fun _ y => if adjB y y0 then 1 else 0
  onesRow := packStride 16 (fun _ => 1) n
  onesCol := packStride (16 * n) (fun _ => 1) n
  ones := packMatrix n fun _ _ => 1
  degA := packMatrix n fun x _ => countBelow (adjA x) n
  degB := packMatrix n fun _ y => countBelow (adjB y) n

end B0102.BranchAndBound
