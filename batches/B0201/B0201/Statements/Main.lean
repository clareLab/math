module

public import B0184.Statements.Main
public import B0185.Statements.Main

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B]

def IsCopyCoupling (P : Table A B) (Q : A × A × B → ℝ) : Prop :=
  IsLaw Q ∧ law Q (fun z => (z.1, z.2.2)) = P ∧ law Q (fun z => (z.2.1, z.2.2)) = P

def copyInfo (Q : A × A × B → ℝ) : ℝ := mutualInfo Q (fun z => z.1) (fun z => z.2.1)

def rowCopyBound (P : Table A B) : ℝ := sInf (copyInfo '' {Q | IsCopyCoupling P Q})

def colCopyBound (P : Table A B) : ℝ := rowCopyBound (transpose P)

def rowMass (P : Table A B) (x : A) : ℝ := ∑ y, P (x, y)

def colMass (P : Table A B) (y : B) : ℝ := ∑ x, P (x, y)

def RowsMeet (P : Table A B) (x x' : A) : Prop := ∃ y, 0 < P (x, y) ∧ 0 < P (x', y)

def meetMass (P : Table A B) (x : A) : ℝ := ∑ x' ∈ univ.filter (RowsMeet P x), rowMass P x'

def missProb (P : Table A B) : ℝ :=
  ∑ x, ∑ x' ∈ univ.filter (fun x' => ¬ RowsMeet P x x'), rowMass P x * rowMass P x'

def meetBound (P : Table A B) : ℝ := ∑ x, rowMass P x * (-log (meetMass P x))

def dualValue (P : Table A B) (g : A × A → ℝ) : ℝ :=
  (⨅ Q : {Q : A × A × B → ℝ // IsCopyCoupling P Q}, ∑ z, Q.1 z * g (z.1, z.2.1)) -
    log (∑ x, ∑ x', rowMass P x * rowMass P x' * exp (g (x, x')))

def diagonalLaw (n : ℕ) : Table (Fin n) (Fin n) := fun z => if z.1 = z.2 then 1 / (n : ℝ) else 0

def necklaceLaw (k : ℕ) : Table (Fin (k + 3)) (Fin (k + 3)) :=
  fun z => if z.2 = z.1 ∨ z.2 = z.1 + 1 then 1 / (2 * ((k : ℝ) + 3)) else 0

def erasureChannel (δ : ℝ) : Table Bool (Option Bool) := fun z =>
  match z.2 with
  | none => δ / 2
  | some b => if b = z.1 then (1 - δ) / 2 else 0

namespace Statements

/-- R0549 Copy-coupling bound for the stabilized Ingleton cost: with R0476 and R0482 notation, for a
  law P on finite A × B let K(P) be the set of laws of triples (X₁, X₂, Y) on A × A × B such that
  (X₁, Y) and (X₂, Y) both have law P, let J_X(P) be the infimum of I(X₁;X₂) over K(P), and J_Y(P) =
  J_X(Pᵀ) for the transposed law. The infimum is attained. For every law P' on finite A' × B',
  J_X(P ⊗ P') = J_X(P) + J_X(P') with the independent product on (A × A') × (B × B'). For every
  integer n ≥ 0, J_X(P^n) = nJ_X(P). For every integer n ≥ 1, all auxiliary pairs for P^n have cost
  b ≥ n max(J_X(P), J_Y(P)). Hence T_∞(P) ≥ max(J_X(P), J_Y(P)), and every point (u, v, w) of the
  stabilized Ingleton region R_∞(P) has u + v + w ≥ max(J_X(P), J_Y(P)) -/
def CopyCouplingBound : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (∃ Q, IsCopyCoupling P Q ∧ copyInfo Q = rowCopyBound P) ∧
    (∀ {U V : Type} [Fintype U] [Fintype V] (P' : Table U V), IsLaw P' →
      rowCopyBound (tensor P P') = rowCopyBound P + rowCopyBound P') ∧
    (∀ n : ℕ, rowCopyBound (power P n) = n * rowCopyBound P) ∧
    (∀ n : ℕ, 0 < n → ∀ r : Extension (power P n),
      (n : ℝ) * max (rowCopyBound P) (colCopyBound P) ≤ r.costT) ∧
    max (rowCopyBound P) (colCopyBound P) ≤ Tinf P ∧
    ∀ v ∈ stabilizedRegion P, max (rowCopyBound P) (colCopyBound P) ≤ v 0 + v 1 + v 2

/-- R0550 Meeting, component and dual bounds for the copy bound: with R0476 notation and K(P), J_X,
  J_Y as in R0549, for a law P on finite A × B call rows x, x' meeting if P(x, y) > 0 and
  P(x', y) > 0 for some y, let m(x) be the total mass of the rows meeting x, and π the probability
  that two independent draws from the law of X are rows that do not meet. Then 0 ≤ π < 1 and
  J_X(P) ≥ Σ_{x : Pr(X = x) > 0} Pr(X = x)(−log m(x)) ≥ −log(1 − π). Also J_X(P) ≥ 2I(X;Y) − H(Y)
  and J_Y(P) ≥ 2I(X;Y) − H(X). With the component notation of R0476, J_X(P) = H(J) + Σ_{j ∈ supp J}
  w_j J_X(P_j) ≥ H(J). For g : A × A → ℝ let L(g) be the infimum of the expectation of g(X₁, X₂)
  over K(P) and Λ(g) = log Σ_{x, x'} Pr(X = x) Pr(X = x') e^{g(x, x')}; then J_X(P) is the least
  upper bound of L(g) − Λ(g) over all g. If E + T = M then T = T_∞ = J_X = J_Y = H(J) -/
def MeetingComponentDualBounds : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    0 ≤ missProb P ∧ missProb P < 1 ∧
    -log (1 - missProb P) ≤ meetBound P ∧ meetBound P ≤ rowCopyBound P ∧
    2 * M P - hY P ≤ rowCopyBound P ∧ 2 * M P - hX P ≤ colCopyBound P ∧
    rowCopyBound P = componentEntropy P +
      ∑ j ∈ components P, componentWeight P j * rowCopyBound (componentLaw P j) ∧
    componentEntropy P ≤ rowCopyBound P ∧
    IsLUB (Set.range (dualValue P)) (rowCopyBound P) ∧
    (E P + T P = M P → T P = Tinf P ∧ Tinf P = rowCopyBound P ∧
      rowCopyBound P = colCopyBound P ∧ colCopyBound P = componentEntropy P)

/-- R0551 Linear bounds from two disjoint rows or columns, sharpening R0485: with R0476 notation
  (0 log 0 = 0) and J_X, J_Y as in R0549, let x, x' be two rows of a law P on finite A × B with
  disjoint supports and masses p = Pr(X = x), q = Pr(X = x'), and put
  f = −p log(1 − q) − q log(1 − p). Then J_X(P) ≥ f ≥ −log(1 − 2pq) ≥ 2pq, T_∞(P) ≥ f, and for
  every integer n ≥ 1 all auxiliary pairs for P^n have cost b ≥ nf. If p, q > 0 then T_∞(P) =
  −log(1 − 2pq) iff p = q = 1/2. If p + q = 1 then T(P) = T_∞(P) = J_X(P) = f. The same holds for
  two columns y, y' with disjoint supports, p = Pr(Y = y), q = Pr(Y = y') and J_Y in place of J_X -/
def DisjointRowsColumns : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (∀ x x' : A, (∀ y, ¬ (0 < P (x, y) ∧ 0 < P (x', y))) →
      let p := rowMass P x
      let q := rowMass P x'
      let f := -(p * log (1 - q)) - q * log (1 - p)
      f ≤ rowCopyBound P ∧ -log (1 - 2 * p * q) ≤ f ∧ 2 * p * q ≤ -log (1 - 2 * p * q) ∧
      f ≤ Tinf P ∧ (∀ n : ℕ, 0 < n → ∀ r : Extension (power P n), (n : ℝ) * f ≤ r.costT) ∧
      (0 < p → 0 < q → (Tinf P = -log (1 - 2 * p * q) ↔ p = 1 / 2 ∧ q = 1 / 2)) ∧
      (p + q = 1 → T P = f ∧ Tinf P = f ∧ rowCopyBound P = f)) ∧
    ∀ y y' : B, (∀ x, ¬ (0 < P (x, y) ∧ 0 < P (x, y'))) →
      let p := colMass P y
      let q := colMass P y'
      let f := -(p * log (1 - q)) - q * log (1 - p)
      f ≤ colCopyBound P ∧ -log (1 - 2 * p * q) ≤ f ∧ 2 * p * q ≤ -log (1 - 2 * p * q) ∧
      f ≤ Tinf P ∧ (∀ n : ℕ, 0 < n → ∀ r : Extension (power P n), (n : ℝ) * f ≤ r.costT) ∧
      (0 < p → 0 < q → (Tinf P = -log (1 - 2 * p * q) ↔ p = 1 / 2 ∧ q = 1 / 2)) ∧
      (p + q = 1 → T P = f ∧ Tinf P = f ∧ colCopyBound P = f)

/-- R0552 Copy bounds of diagonal, necklace, three-cell bit and erasure laws: with R0476 notation,
  J_X, J_Y as in R0549 and m, π as in R0550, for the uniform law on the diagonal of n ≥ 1 points
  T = T_∞ = J_X = J_Y = −log(1 − π) = log n. For every integer n ≥ 3 and the law of (X, X + ξ) with
  X uniform on ℤ/n and ξ ∈ {0, 1} an independent fair bit, J_X = J_Y = Σ_{x : Pr(X = x) > 0}
  Pr(X = x)(−log m(x)) = −log(1 − π) = log(n/3) ≤ T_∞. For P_ε of R0478 with 0 < ε < 1,
  J_X(P_ε) = J_Y(P_ε), J_X(P_ε) = 0 iff ε ≥ √5 − 2, and J_X(P_ε) = 0 < T_∞(P_ε) for
  √5 − 2 ≤ ε < 1/2. For X a fair bit and Y its output through a binary erasure channel with erasure
  probability δ, 0 < δ < 1/2, J_X = log 2 − h(δ) < 2I(X;Y) − H(X) = (1 − 2δ) log 2 with h the
  binary entropy -/
def CopyBoundExamples : Prop :=
  (∀ n : ℕ, 0 < n →
    T (diagonalLaw n) = log n ∧ Tinf (diagonalLaw n) = log n ∧
    rowCopyBound (diagonalLaw n) = log n ∧ colCopyBound (diagonalLaw n) = log n ∧
    -log (1 - missProb (diagonalLaw n)) = log n) ∧
  (∀ k : ℕ,
    rowCopyBound (necklaceLaw k) = log (((k : ℝ) + 3) / 3) ∧
    colCopyBound (necklaceLaw k) = log (((k : ℝ) + 3) / 3) ∧
    meetBound (necklaceLaw k) = log (((k : ℝ) + 3) / 3) ∧
    -log (1 - missProb (necklaceLaw k)) = log (((k : ℝ) + 3) / 3) ∧
    log (((k : ℝ) + 3) / 3) ≤ Tinf (necklaceLaw k)) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 →
    colCopyBound (erasure ε) = rowCopyBound (erasure ε) ∧
    (rowCopyBound (erasure ε) = 0 ↔ √5 - 2 ≤ ε) ∧
    (√5 - 2 ≤ ε → ε < 1 / 2 → rowCopyBound (erasure ε) = 0 ∧ 0 < Tinf (erasure ε))) ∧
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    rowCopyBound (erasureChannel δ) = log 2 - binEntropy δ ∧
    rowCopyBound (erasureChannel δ) < 2 * M (erasureChannel δ) - hX (erasureChannel δ) ∧
    2 * M (erasureChannel δ) - hX (erasureChannel δ) = (1 - 2 * δ) * log 2

end Statements

end B0201
