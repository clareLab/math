module

public import B0127.Coding.Binary
public import B0127.Coding.Encoding
public import B0127.Coding.GameData
public import B0127.Complexity.Enumeration

@[expose] public section

namespace B0127

open B0060.Statements HaltingGameValue Encodable Primrec

def decodeList (m : ℕ) : List ℕ := (decode m : Option (List ℕ)).getD []

theorem decodeList_encode (l : List ℕ) : decodeList (encode l) = l := by
  simp [decodeList]

def baseVar (zc : List ℕ) : List ℕ := [0, encode zc]

def baseConst (κ : List ℕ) : List ℕ := [2, encode κ]

def baseVal (zc ac : List ℕ) : List ℕ := baseConst [3, encode zc, encode ac]

def baseBit (b : ℕ) : List ℕ := baseConst [b]

namespace GameData

variable (g : GameData)

def varCodes : List (List ℕ) :=
  (List.range (g.nX + 1)).flatMap fun x => (List.range (g.nA + 1)).map fun a => [x, a]

def forbCodes : List (List ℕ) :=
  (List.range (g.nX + 1)).flatMap fun x => (List.range (g.nX + 1)).flatMap fun y =>
    (List.range (g.nA + 1)).flatMap fun a => (List.range (g.nA + 1)).flatMap fun b =>
      if forbB g x y a b then [[1, x, y, a, b]] else []

def conCodes : List (List ℕ) := (List.range (g.nX + 1)).map (fun x => [0, x]) ++ forbCodes g

def conArity (c : List ℕ) : ℕ := if c.headI = 0 then g.nA + 1 else 2

def scopeCode (c : List ℕ) (i : ℕ) : List ℕ :=
  if c.headI = 0 then [c.getI 1, i]
  else if i = 0 then [c.getI 1, c.getI 3] else [c.getI 2, c.getI 4]

def oneHotCodes : List (List ℕ) :=
  (allLists [0, 1] (g.nA + 1)).flatMap fun l => if l.idxOf 1 < l.length then [l] else []

def allowedCodes (c : List ℕ) : List (List ℕ) :=
  if c.headI = 0 then oneHotCodes g else [[0, 0], [0, 1], [1, 0]]

def zCodes : List (List ℕ) :=
  (varCodes g).map (fun v => [0, encode v]) ++ (conCodes g).map (fun c => [1, encode c]) ++
    [[2], [3]]

def valCodes (zc : List ℕ) : List (List ℕ) :=
  if zc.headI = 1 then allowedCodes g (decodeList (zc.getI 1)) else [[0], [1]]

def tableCodes : List (List ℕ) :=
  (zCodes g).map (fun zc => [0, encode zc]) ++
    (conCodes g).flatMap (fun c => (List.range (conArity g c)).map fun i => [1, encode c, i]) ++
      [[2], [3], [4]]

def constCodes : List (List ℕ) :=
  [[0], [1], [2]] ++ (zCodes g).flatMap (fun zc => (valCodes g zc).map fun ac =>
    [3, encode zc, encode ac]) ++ (tableCodes g).map (fun T => [4, encode T])

def baseCodes : List (List ℕ) :=
  (zCodes g).map baseVar ++ [[1]] ++ (constCodes g).map baseConst

def rowsE (zc : List ℕ) : List (List (List ℕ)) :=
  [[1], baseVar zc] :: (valCodes g zc).map fun ac => [baseConst [2], baseVal zc ac]

def rowsG (c : List ℕ) (i : ℕ) : List (List (List ℕ)) :=
  [baseVar [1, encode c], baseVar [0, encode (scopeCode c i)]] ::
    (allowedCodes g c).map fun t =>
      [baseVal [1, encode c] t, baseVal [0, encode (scopeCode c i)] [t.getI i]]

def rowsNOT : List (List (List ℕ)) := [[baseBit 0, baseBit 1], [baseBit 1, baseBit 0]]

def rowsAND : List (List (List ℕ)) :=
  [[baseBit 0, baseBit 0, baseBit 0], [baseBit 0, baseBit 1, baseBit 0],
    [baseBit 1, baseBit 0, baseBit 0], [baseBit 1, baseBit 1, baseBit 1]]

def rowsM : List (List (List ℕ)) :=
  (baseCodes g).map (fun w => [baseBit 1, w, w]) ++
    (baseCodes g).map fun w => [baseBit 0, w, baseBit 0]

def rowCodes (T : List ℕ) : List (List (List ℕ)) :=
  if T.headI = 0 then rowsE g (decodeList (T.getI 1))
  else if T.headI = 1 then rowsG g (decodeList (T.getI 1)) (T.getI 2)
  else if T.headI = 2 then rowsNOT
  else if T.headI = 3 then rowsAND
  else rowsM g

def eltCodes : List (List ℕ) :=
  (baseCodes g).map (fun o => [0, encode o]) ++
    (tableCodes g).flatMap fun T => (rowCodes g T).map fun tl => [1, encode T, tupleCode tl]

def readCode (j : ℕ) (x : List ℕ) : List ℕ :=
  if x.headI = 0 then (if j = 3 then [0, encode (baseConst [0])] else x)
  else if j < (decodeList (x.getI 2)).length then [0, (decodeList (x.getI 2)).getI j]
  else if j = 3 then [0, encode (baseConst [4, x.getI 1])] else [0, encode (baseConst [0])]

def chainOf (D : List (List ℕ)) : List (List ℕ × List ℕ) :=
  (List.range (D.length - 1)).map fun i =>
    ([0, encode (baseConst (D.getI i))], [0, encode (baseConst (D.getI (i + 1)))])

def chainCodes : List (List ℕ × List ℕ) := chainOf (dedupList (constCodes g))

def graphCodes (j : ℕ) : List (List ℕ × List ℕ) := (eltCodes g).map fun x => (x, readCode j x)

def structCode : Statements.StructCode :=
  binaryCode (eltCodes g) (chainCodes g) (graphCodes g 0) (graphCodes g 1) (graphCodes g 2)
    (graphCodes g 3)

end GameData

end B0127
