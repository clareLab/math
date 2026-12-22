module

public import B0016.Defs.QueryFormula

@[expose] public section

namespace B0016

open B0016.Statements

def instrWidth : Instr → ℕ
  | .oracle N _ _ => N
  | _ => 1

def instrsWidth (gs : List Instr) : ℕ := (gs.map instrWidth).sum

def shiftIdx (k δ i : ℕ) : ℕ := if i < k then i else i + δ

def shiftInstr (k δ : ℕ) : Instr → Instr
  | .nand i j => .nand (shiftIdx k δ i) (shiftIdx k δ j)
  | .oracle N body r => .oracle N (body.map fun e => (e.1, shiftIdx k δ e.2)) (shiftIdx k δ r)
  | g => g

def OracleAt (k : ℕ) (gs : List Instr) : Prop := ∀ N body r, Instr.oracle N body r ∈ gs → k ≤ r

def blockLen (q : Polynomial ℕ) (N : ℕ) (H : CNF) : ℕ := q.eval (N + (encCNF H).length)

def randS (k : ℕ) : Sampler := ⟨List.replicate k .coin, []⟩

def tailInstrs (k : ℕ) (C D : Sampler) : List Instr :=
  (D.instrs.drop k).map (shiftInstr k (instrsWidth C.instrs - k))

def prodS (k : ℕ) (C D : Sampler) : Sampler :=
  ⟨C.instrs ++ tailInstrs k C D, C.out ++ D.out.map (shiftIdx k (instrsWidth C.instrs - k))⟩

def copiesS (k : ℕ) : ℕ → Sampler → Sampler
  | 0, _ => randS k
  | r + 1, C => prodS k (copiesS k r C) C

def bitsS (k r : ℕ) : Sampler :=
  ⟨List.replicate (k + r) .coin, (List.range r).map (k + ·)⟩

def constS (k : ℕ) (y : Word) : Sampler :=
  ⟨List.replicate k .coin ++ y.map .const, (List.range y.length).map (k + ·)⟩

def swapS (P : Sampler × Sampler) : Sampler × Sampler := (P.2, P.1)

def padS (L : ℕ) (C : Sampler) : Sampler :=
  ⟨C.instrs ++ [.const false],
    C.out ++ List.replicate (L - C.out.length) (instrsWidth C.instrs)⟩

def closeS (k : ℕ) (C : Sampler) : Sampler :=
  ⟨List.replicate k .coin ++ C.instrs.drop k, List.range k ++ C.out⟩

def fixS (σ : Word) (C : Sampler) : Sampler :=
  ⟨σ.map .const ++ C.instrs.drop σ.length, C.out⟩

def Sampler.size (C : Sampler) : ℕ := (encNats (serSampler C)).length

def andG (w i j : ℕ) : List Instr := [.nand i j, .nand w w]

def orG (w i j : ℕ) : List Instr := [.nand i i, .nand j j, .nand w (w + 1)]

def xorG (w i j : ℕ) : List Instr := [.nand i j, .nand i w, .nand j w, .nand (w + 1) (w + 2)]

def muxG (w c i j : ℕ) : List Instr := [.nand c c, .nand c j, .nand w i, .nand (w + 1) (w + 2)]

def xorFold : ℕ → ℕ → List ℕ → List Instr × ℕ
  | _, a, [] => ([], a)
  | w, a, i :: is => let t := xorFold (w + 4) (w + 3) is; (xorG w a i ++ t.1, t.2)

def xorAllG (w : ℕ) (b : Bool) (is : List ℕ) : List Instr × ℕ :=
  let t := xorFold (w + 1) w is
  (.const b :: t.1, t.2)

def ltFold (c : ℕ) : ℕ → ℕ → ℕ → List ℕ → List Instr × ℕ
  | _, _, g, [] => ([], g)
  | r, w, g, x :: xs =>
    if c.testBit r then
      let t := ltFold c (r + 1) (w + 2) (w + 1) xs
      (andG w x g ++ t.1, t.2)
    else
      let t := ltFold c (r + 1) (w + 3) (w + 2) xs
      (orG w x g ++ t.1, t.2)

def ltConstG (w : ℕ) (xs : List ℕ) (c : ℕ) : List Instr × ℕ :=
  if c < 2 ^ xs.length then
    let t := ltFold c 0 (w + 1) w xs
    (.const false :: t.1, t.2)
  else ([.const false], w)

def rowsG : ℕ → List (Bool × List ℕ) → List Instr × List ℕ
  | _, [] => ([], [])
  | w, r :: rs =>
    let a := xorAllG w r.1 r.2
    let b := rowsG (w + a.1.length) rs
    (a.1 ++ b.1, a.2 :: b.2)

def andPairsG : ℕ → List (ℕ × ℕ) → List Instr × List ℕ
  | _, [] => ([], [])
  | w, p :: ps => let t := andPairsG (w + 2) ps; (andG w p.1 p.2 ++ t.1, (w + 1) :: t.2)

def hashRowG (w : ℕ) (pairs : List (ℕ × ℕ)) (b : ℕ) : List Instr × ℕ :=
  let a := andPairsG w pairs
  let x := xorFold (w + a.1.length) b a.2
  (a.1 ++ x.1, x.2)

def keyLen (ℓ L : ℕ) : ℕ := 2 * ℓ + L

def toeplitzRows (key xs : List ℕ) (ℓ : ℕ) : List (List (ℕ × ℕ) × ℕ) :=
  (List.range ℓ).map fun o =>
    ((List.range xs.length).map (fun r => (key.getD (o + r) 0, xs.getD r 0)),
      key.getD (ℓ + xs.length + o) 0)

def hashFold : ℕ → List (List (ℕ × ℕ) × ℕ) → List Instr × List ℕ
  | _, [] => ([], [])
  | w, r :: rs =>
    let a := hashRowG w r.1 r.2
    let b := hashFold (w + a.1.length) rs
    (a.1 ++ b.1, a.2 :: b.2)

def toeplitzG (w : ℕ) (key xs : List ℕ) (ℓ : ℕ) : List Instr × List ℕ :=
  hashFold w (toeplitzRows key xs ℓ)

def guardG (bits : List ℕ) : List Instr := bits.map fun i => .nand i i

def coinBitsFrom : ℕ → List Instr → List ℕ
  | _, [] => []
  | w, .coin :: gs => w :: coinBitsFrom (w + 1) gs
  | w, g :: gs => coinBitsFrom (w + instrWidth g) gs

def coinBits (k : ℕ) (C : Sampler) : List ℕ := coinBitsFrom k (C.instrs.drop k)

def maskedBitsS (k : ℕ) (rw : List ℕ) (L : ℕ) : Sampler :=
  let cmp := (List.range L).foldl (fun acc l =>
    let t := ltConstG (k + L + acc.1.length) rw (l / 4)
    (acc.1 ++ t.1, acc.2 ++ [t.2])) (([] : List Instr), ([] : List ℕ))
  let w₀ := k + L + cmp.1.length
  let ands := andPairsG w₀ ((List.range L).map fun l => (k + l, cmp.2.getD l 0))
  ⟨List.replicate (k + L) .coin ++ cmp.1 ++ ands.1, ands.2⟩

end B0016
