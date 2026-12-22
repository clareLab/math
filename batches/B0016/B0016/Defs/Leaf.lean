module

public import B0016.Defs.Circuit

@[expose] public section

namespace B0016

open B0016.Statements

structure RandLayout : Type where
  len : ℕ
  vec0 : ℕ
  vec1 : ℕ
  pin : ℕ

def coefRows (σ : RandLayout) (d n : ℕ) (i : ℕ) (t : Bits d) : List (Bool × List ℕ) :=
  (List.range n).flatMap fun l =>
    (List.finRange d).map fun k =>
      (decide (l = i) && t k,
        (σ.vec0 + l * d + k.val) ::
          ((List.finRange d).filter (mulMat d t k)).map (fun k' => σ.vec1 + l * d + k'.val))

def srcPos (d n np : ℕ) : Src → ℕ
  | .one => 0
  | .coef l k => if l < n ∧ k < d then 1 + l * d + k else 0
  | .pin p => if p < np then 1 + n * d + p else 0
  | .tab j => if j < 2 ^ d then 1 + n * d + np + j else 0

def tagIdx (d : ℕ) (u v t : Bits d) (b : Bool) : ℕ :=
  bitsNat (fadd d u (fmul d t (fadd d v (if b then fone d else fzero d))))

def leafBlock (q : Polynomial ℕ) (σ : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ) (i : ℕ)
    (u v : Bits (deg s)) (b : Bool) (w : ℕ) (t : Bits (deg s)) : List Instr × List ℕ :=
  let d := deg s
  let N := qfVars s n G.length
  let K := blockLen q N ((qfBody s n G pins).map Prod.fst)
  let c := rowsG w (coefRows σ d n i t)
  let w₁ := w + c.1.length
  let srcs := [w₁] ++ c.2 ++ (List.range pins.length).map (σ.pin + ·) ++
    (List.range (2 ^ d)).map (w₁ + 1 + ·)
  let wn := w₁ + 1 + 2 ^ d
  let wa := wn + srcs.length
  let gw : Guard → ℕ := fun g =>
    if g.2 then srcs.getD (srcPos d n pins.length g.1) 0 else wn + srcPos d n pins.length g.1
  (c.1 ++ [.const true] ++ List.replicate (2 ^ d) .coin ++ guardG srcs ++
      List.replicate K .coin ++ [.oracle N ((qfBody s n G pins).map fun e => (e.1, gw e.2)) wa],
    (List.range N).map (wa + K + ·) ++ [w₁ + 1 + tagIdx d u v t b])

def nonzero (d : ℕ) : List (Bits d) := (List.range (2 ^ d)).tail.map (natBits d)

def leafS (q : Polynomial ℕ) (σ : RandLayout) (s n : ℕ) (G : CNF) (pins : List ℕ) (i : Fin n)
    (u v : Bits (deg s)) (b : Bool) : Sampler :=
  let r := (nonzero (deg s)).foldl (fun acc t =>
    let blk := leafBlock q σ s n G pins i.val u v b acc.2.2 t
    (acc.1 ++ blk.1, acc.2.1 ++ blk.2, acc.2.2 + instrsWidth blk.1))
    (List.replicate σ.len Instr.coin, ([] : List ℕ), σ.len)
  ⟨r.1, r.2.1⟩

noncomputable def score (A : Approximator) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (A₀ A₁ : Fin n → Bits (deg s)) (π : ℕ → Bool) (i : Fin n) (u v : Bits (deg s)) (b : Bool) :
    ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Bits (deg s) => t ≠ fzero (deg s)),
    info A s n G pins (pt (deg s) A₀ A₁ i t) π
      (fadd (deg s) u (fmul (deg s) t (fadd (deg s) v (if b then fone (deg s) else fzero (deg s)))))

def entShiftS (k : ℕ) (rw : List ℕ) (R : ℕ) (C₀ C₁ : Sampler) : Sampler × Sampler :=
  (prodS k (copiesS k (4 * R) C₀) (constS k (List.replicate (4 * R) false)),
    prodS k (copiesS k (4 * R) C₁) (maskedBitsS k rw (4 * R)))

end B0016
