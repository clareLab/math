import B0003.Statements.Decoder

namespace B0003.Statements

def padded (n : ℕ) (F : CNF) (p q : Fin n → Bool) (M : ℕ) : CNF :=
  gadget n F p q ++ (List.range (M - gadgetSize n F.length)).flatMap
    (fun u => eqC (2 * side n F.length) (gadgetSize n F.length + u) 0)

def liftPad (n : ℕ) (F : CNF) (p q x : Fin n → Bool) (M : ℕ) : Fin M → Bool :=
  fun j => liftN n F p q x (if j.val < gadgetSize n F.length then j.val else 2 * side n F.length)

def clip (N : ℕ) (r : ℤ) : ℤ := max (-(N : ℤ)) (min (N : ℤ) r)

def linkSum (N M : ℕ) (y : Fin M → Bool) : ℤ :=
  sgn (ext y (N - 1)) + ∑ u ∈ Finset.range (M - N), sgn (ext y (N + u))

def clipCompress (N M : ℕ) (y : Fin M → Bool) : Fin (2 * N - 1) → Bool := fun j =>
  if j.val < N - 1 then ext y j.val
  else decide (((j.val - (N - 1) : ℕ) : ℤ) < ((N : ℤ) - clip N (linkSum N M y)) / 2)

def paddedDecoder (n : ℕ) (F : CNF) (M : ℕ) : Prog (Option (Fin n → Bool)) :=
  decodeWith n M (2 * gadgetSize n F.length - 1) (side n F.length) F
    (fun p q => padded n F p q M) (clipCompress (gadgetSize n F.length) M)

def PaddedGadget : Prop :=
  ∀ (n : ℕ) (F : CNF) (p q : Fin n → Bool) (M : ℕ), 1 ≤ n → Exact3 n F →
    gadgetSize n F.length ≤ M →
    Exact3 M (padded n F p q M) ∧
    (∀ x : Fin n → Bool, Solution n F x → Solution M (padded n F p q M) (liftPad n F p q x M)) ∧
    (∀ z : Fin M → Bool, Solution M (padded n F p q M) z →
      ∃ x : Fin n → Bool, Solution n F x ∧ z = liftPad n F p q x M) ∧
    (∀ x y : Fin n → Bool, liftPad n F p q x M = liftPad n F p q y M → x = y)

def ClipSurplus : Prop :=
  ∀ (N M : ℕ) (y z : Fin M → Bool), N % 2 = 1 → M % 2 = 1 → N ≤ M →
    (∀ u, u < M - N → ext z (N + u) = ext z (N - 1)) →
    hammingDist y z ≤ M / 2 →
    1 ≤ ∑ j : Fin (2 * N - 1), sgn (clipCompress N M y j) *
      sgn (ext z (if j.val < N - 1 then j.val else N - 1))

/-- R0011 Padded half-radius recovery: an explicit decoder, running time not claimed, recovers from
  answers within Hamming distance floor(M/2) on gadget formulas padded to any odd M >= N variables
  the unique satisfying assignment with at most 256 n (2N-1)^4 queries, independent of M -/
def PaddedDecoder : Prop :=
  ∀ (n : ℕ) (F : CNF) (M : ℕ), Exact3 n F → M % 2 = 1 → gadgetSize n F.length ≤ M →
    (∀ O : Oracle, ((paddedDecoder n F M).run O []).2.length ≤
      256 * n * (2 * gadgetSize n F.length - 1) ^ 4) ∧
    (∀ O : Oracle, ∀ e ∈ ((paddedDecoder n F M).run O []).2,
      e.1 = M ∧ ∃ p q : Fin n → Bool, e.2.1 = padded n F p q M) ∧
    (∀ (O : Oracle) (y : Fin n → Bool), ((paddedDecoder n F M).run O []).1 = some y →
      Solution n F y) ∧
    (∀ (O : Oracle) (x : Fin n → Bool), UniqueSolution n F x →
      (∀ e ∈ ((paddedDecoder n F M).run O []).2, HalfRadiusAnswer e) →
      ((paddedDecoder n F M).run O []).1 = some x)

end B0003.Statements
