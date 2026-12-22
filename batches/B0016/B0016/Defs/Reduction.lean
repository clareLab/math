module

public import B0016.Defs.Isolate

@[expose] public section

namespace B0016

open B0016.Statements

def satB (G : CNF) : Bool :=
  (List.range (2 ^ varCount G)).any fun a => holds (fun i => a.testBit i) G

def farPair : Sampler × Sampler := (⟨[.const false], [0]⟩, ⟨[.const true], [0]⟩)

def nearPair : Sampler × Sampler := (⟨[.const false], [0]⟩, ⟨[.const false], [0]⟩)

def sOf (s₀ n m : ℕ) : ℕ := max s₀ (Nat.clog 2 (n + m + 2))

def roundCount (n : ℕ) : ℕ := 80 * (n + 1)

def roundOf (n : ℕ) (F : CNF) (τ : ℕ) : ℕ × CNF × List ℕ := isoForm n (τ % (n + 1) + 1) F

def roundRand (d n : ℕ) (F : CNF) (τ : ℕ) : ℕ :=
  2 * (roundOf n F τ).1 * d + (roundOf n F τ).2.2.length

def randOff (d n : ℕ) (F : CNF) (τ : ℕ) : ℕ := ((List.range τ).map (roundRand d n F)).sum

def flatCopies (M : ℕ) : ℕ := 2 ^ 16 * (M + 1) ^ 6

def polarExp (occ : ℕ) : ℕ := Nat.clog 2 (100 * (occ + 1)) + 4

structure Params : Type where
  s : ℕ
  n₀ : ℕ
  n : ℕ
  F : CNF
  rounds : ℕ
  base : ℕ
  jb : ℕ
  R : ℕ

def paramsOf (s₀ N₀ : ℕ) (G : CNF) : Params :=
  let n₀ := varCount G
  let nF := norm3 G
  let top := roundOf nF.1 nF.2 nF.1
  let s := sOf (max (max s₀ 2) (Nat.clog 2 N₀)) top.1 top.2.1.length
  let T := roundCount nF.1
  let J := T * 2 ^ deg s * 2 ^ deg s * n₀
  let R := 2 ^ Nat.clog 2 (1000 * (J + 1))
  ⟨s, n₀, nF.1, nF.2, T, randOff (deg s) nF.1 nF.2 T, Nat.log 2 R, R⟩

def Params.len (p : Params) : ℕ := p.base + p.jb

def Params.jw (p : Params) : List ℕ := (List.range p.jb).map (p.base + ·)

def Params.layout (p : Params) (τ : ℕ) : RandLayout :=
  let o := randOff (deg p.s) p.n p.F τ
  let n' := (roundOf p.n p.F τ).1
  ⟨p.len, o, o + n' * deg p.s, o + 2 * n' * deg p.s⟩

def Params.edLeaf (p : Params) (q : Polynomial ℕ) (τ i u v : ℕ) : Sampler × Sampler :=
  let tr := roundOf p.n p.F τ
  if h : i < tr.1 then
    (leafS q (p.layout τ) p.s tr.1 tr.2.1 tr.2.2 ⟨i, h⟩ (natBits (deg p.s) u) (natBits (deg p.s) v)
        false,
      leafS q (p.layout τ) p.s tr.1 tr.2.1 tr.2.2 ⟨i, h⟩ (natBits (deg p.s) u) (natBits (deg p.s) v)
        true)
  else nearPair

def Params.edPair (p : Params) (q : Polynomial ℕ) (idx : ℕ) : Sampler × Sampler :=
  let m := 2 ^ deg p.s
  let i := idx % p.n₀
  let v := idx / p.n₀ % m
  let u := idx / p.n₀ / m % m
  let τ := idx / p.n₀ / m / m
  let E := p.edLeaf q τ i u v
  entShiftS p.len p.jw p.R E.1 E.2

def toSD (k occ : ℕ) (P : Sampler × Sampler) : Sampler × Sampler :=
  let M := P.1.out.length + P.2.out.length + (coinBits k P.1).length + (coinBits k P.2).length
  let c := flatCopies M
  polar k (polarExp occ) (edSD k c (hashLen k c P.1) P.1 P.2)

def red (q : Polynomial ℕ) (s₀ N₀ L₀ : ℕ) (G : CNF) : Sampler × Sampler :=
  if (encCNF G).length < L₀ ∨ G = [] ∨ [] ∈ G then
    (if satB G then farPair else nearPair)
  else
    let p := paramsOf s₀ N₀ G
    let f := decodeFml G p.n₀ (2 ^ deg p.s) p.rounds
    let P := f.sd p.len (toSD p.len f.leaves.length) (p.edPair q)
    (closeS p.len P.1, closeS p.len P.2)

end B0016
