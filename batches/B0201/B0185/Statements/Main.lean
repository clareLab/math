module

public import B0184.Finite.Conditioning
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Filter Topology MeasureTheory Classical

variable {A B : Type} [Fintype A] [Fintype B]

abbrev LawSpace (A B : Type) [Fintype A] [Fintype B] := {Q : Table A B // IsLaw Q}

def IsProductTable (Q : Table A B) : Prop :=
  IsLaw Q ∧ ∀ x y, Q (x, y) = law Q Prod.fst x * law Q Prod.snd y

def IndependentCoveringOn (P : Table A B) (U V : Type) [MeasurableSpace U]
    [MeasurableSpace V] : Prop :=
  ∃ (m : A × B → Measure (U × V)) (q : U → Table A B) (r : V → Table A B),
    let μ := ∑ c, m c
    IsProbabilityMeasure μ ∧ (∀ z, m z Set.univ = ENNReal.ofReal (P z)) ∧
    (∀ s : Set U, MeasurableSet s → ∀ t : Set V, MeasurableSet t →
      μ (s ×ˢ t) = μ (Prod.fst ⁻¹' s) * μ (Prod.snd ⁻¹' t)) ∧
    (∀ z, Measurable (fun u => q u z) ∧ Measurable (fun v => r v z)) ∧
    (∀ᵐ w ∂μ, IsProductTable (q w.1) ∧ IsProductTable (r w.2)) ∧
    (∀ z, ∀ s : Set U, MeasurableSet s →
      (m z (Prod.fst ⁻¹' s)).toReal = ∫ w in Prod.fst ⁻¹' s, q w.1 z ∂μ) ∧
    ∀ z, ∀ t : Set V, MeasurableSet t →
      (m z (Prod.snd ⁻¹' t)).toReal = ∫ w in Prod.snd ⁻¹' t, r w.2 z ∂μ

def CompactIndependentCovering (P : Table A B) : Prop :=
  ∃ (U V : Type) (_ : MetricSpace U) (_ : MetricSpace V) (_ : CompactSpace U)
    (_ : CompactSpace V) (_ : MeasurableSpace U) (_ : MeasurableSpace V) (_ : BorelSpace U)
    (_ : BorelSpace V), IndependentCoveringOn P U V

abbrev Grid (A B : Type) (k : ℕ) := Fin k → Fin k → A × B

def Supported (P : Table A B) {k : ℕ} (a : Grid A B k) : Prop := ∀ i j, 0 < P (a i j)

def LineTest {k : ℕ} (w : Grid A B k → ℝ) (line : Grid A B k → Fin k → A × B) : Prop :=
  ∀ (x : A) (y : B) (a b c d : Fin k),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    prob w (fun g => line g a = (x, y) ∧ line g b = (x, y)) -
      2 * prob w (fun g => line g a = (x, y) ∧ (line g b).1 = x ∧ (line g c).2 = y) +
      prob w (fun g => (line g a).1 = x ∧ (line g b).1 = x ∧ (line g c).2 = y ∧
        (line g d).2 = y) = 0

def LinearTestsFeasible (P : Table A B) (k : ℕ) : Prop :=
  ∃ w : Grid A B k → ℝ, IsLaw w ∧ (∀ g, 0 < w g → Supported P g) ∧
    (∀ i j z, prob w (fun g => g i j = z) = P z) ∧
    (∀ i j i' j' z z', i ≠ i' → j ≠ j' →
      prob w (fun g => g i j = z ∧ g i' j' = z') = P z * P z') ∧
    (∀ i, LineTest w (fun g j => g i j)) ∧ ∀ j, LineTest w (fun g i => g i j)

def empirical {Ω S : Type} [Fintype Ω] (f : Ω → S) (z : S) : ℝ :=
  ((univ.filter fun i => f i = z).card : ℝ) / Fintype.card Ω

def arrayDistance (P : Table A B) {k : ℕ} (a : Grid A B k) : ℝ :=
  (∑ z, (empirical (fun ij : Fin k × Fin k => a ij.1 ij.2) z - P z) ^ 2) +
    (∑ i, productDefect (empirical (a i))) / k +
    (∑ j, productDefect (empirical fun i => a i j)) / k

def ArrayPasses (P : Table A B) (k : ℕ) (u : ℝ) : Prop :=
  ∃ a : Grid A B k, Supported P a ∧ arrayDistance P a ≤ u

def LinearTests (P : Table A B) : Prop := ∀ k : ℕ, 4 ≤ k → LinearTestsFeasible P k

def ArrayTests (P : Table A B) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ArrayPasses P k (50 * (cellCount P : ℝ) / k)

def SharpArrayTests (P : Table A B) : Prop :=
  ∀ k : ℕ, 0 < k → ArrayPasses P k (4 / (k : ℝ))

def DisjointRows (P : Table A B) : Prop :=
  ∃ x x' : A, (∃ y, 0 < P (x, y)) ∧ (∃ y, 0 < P (x', y)) ∧
    ∀ y, ¬ (0 < P (x, y) ∧ 0 < P (x', y))

def SmallDiscrepancy (P : Table A B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∃ a : Grid A B k, arrayDistance P a ≤ ε

def DisjointRowBound (P : Table A B) : Prop :=
  ∀ x x' : A, (∀ y, ¬ (0 < P (x, y) ∧ 0 < P (x', y))) →
    let p := (∑ y, P (x, y)) * (∑ y, P (x', y))
    p ^ 2 / 6 ≤ T P ∧ ∀ r : Extension P,
      p ≤ 2 * √(condMutualInfo r.μ r.X r.Y r.C / 2) +
        2 * √(condMutualInfo r.μ r.X r.Y r.D / 2) + 2 * √(mutualInfo r.μ r.C r.D / 2)

def uniformLaw (k : ℕ) (_ : Fin k) : ℝ := 1 / (k : ℝ)

def HasUniformLaw {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → ℕ) (k : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, Function.Injective f ∧ law μ X = law (uniformLaw k) f

variable {k : ℕ}

def sampleMean (φ : (Fin k → A × B) → ℝ) (Q : Table A B) :=
  ∑ u, (∏ i, Q (u i)) * φ u

def LineBound (w : Grid A B k → ℝ) (f : Grid A B k → Fin k → A × B) : Prop :=
  ∀ (φ : (Fin k → A × B) → ℝ) (b : ℝ), (∀ Q, IsProductTable Q → sampleMean φ Q ≤ b) →
    ∑ g, w g * φ (f g) ≤ b

namespace Statements

/-- R0484 Zero cost and independent perfect coverings: with R0476 and R0478 notation, for any P let
  D(G) be the squared Euclidean distance from the empirical law of a k × k array G to P plus the row
  and column averages of the squared Euclidean distances from their empirical laws to the products
  of their marginals. Call G supported if its entries lie in supp P. The linear test at k asks for a
  law on supported arrays with entries Z = (X, Y) of law P, independent in pairs in different rows
  and different columns, satisfying Pr(Z₁ = Z₂ = z) − 2Pr(Z₁ = z, X₂ = x, Y₃ = y) + Pr(X₁ = X₂ = x,
  Y₃ = Y₄ = y) = 0 for every z = (x, y) and every ordered quadruple of distinct positions in a
  common row or column. Then T = 0 iff there are independent perfect coverings valued in the
  probability simplex on A × B. Independent perfect coverings on arbitrary measurable spaces
  suffice. Equivalently, the linear test passes for every integer k ≥ 1, or for arbitrarily large k.
  At T = 0, for every k ≥ 1 the test law can be chosen so that each row and column satisfies every
  expectation bound valid for k iid draws from any product law on A × B. Further equivalent
  conditions are that for every k ≥ 1 some supported G has D(G) ≤ 4/k, likewise for k ≥ 4 with bound
  50d/k, that D(G) can be arbitrarily small on arrays of positive side length, and that b can be
  arbitrarily small with independent C, D. Passing the linear test at any k ≥ 1 gives a supported G
  with D(G) ≤ 26/k. Any G of side k ≥ 1 gives independent C, D each uniform on exactly k values with
  b ≤ 2f_d(2√(d D(G))) -/
def CoveringCriterion : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (T P = 0 ↔ IndependentCoveringOn P (LawSpace A B) (LawSpace A B)) ∧
    (∀ {U V : Type} [MeasurableSpace U] [MeasurableSpace V],
      IndependentCoveringOn P U V → T P = 0) ∧
    (T P = 0 ↔ ∀ k : ℕ, 0 < k → LinearTestsFeasible P k) ∧
    (T P = 0 ↔ ∀ n : ℕ, ∃ k : ℕ, n < k ∧ LinearTestsFeasible P k) ∧
    (T P = 0 → ∀ k : ℕ, 0 < k → ∃ w : Grid A B k → ℝ, IsLaw w ∧
      (∀ g, 0 < w g → Supported P g) ∧ (∀ i j z, prob w (fun g => g i j = z) = P z) ∧
      (∀ i j i' j' z z', i ≠ i' → j ≠ j' →
        prob w (fun g => g i j = z ∧ g i' j' = z') = P z * P z') ∧
      (∀ i, LineTest w (fun g j => g i j) ∧ LineBound w (fun g => g i)) ∧
      ∀ j, LineTest w (fun g i => g i j) ∧ LineBound w (fun g i => g i j)) ∧
    (T P = 0 ↔ SharpArrayTests P) ∧
    (T P = 0 ↔ ArrayTests P) ∧
    (T P = 0 ↔ SmallDiscrepancy P) ∧
    (T P = 0 ↔ ∀ δ : ℝ, 0 < δ → ∃ r : Extension P,
      mutualInfo r.μ r.C r.D = 0 ∧ r.costT < δ) ∧
    (∀ k : ℕ, 0 < k → LinearTestsFeasible P k → ArrayPasses P k (26 / k)) ∧
    ∀ k : ℕ, 0 < k → ∀ a : Grid A B k, ∃ r : Extension P,
      mutualInfo r.μ r.C r.D = 0 ∧ r.cardC ≤ k ∧ r.cardD ≤ k ∧
        HasUniformLaw r.μ r.C k ∧ HasUniformLaw r.μ r.D k ∧
        r.costT ≤ 2 * entropyModulus (cellCount P)
          (2 * √((cellCount P : ℝ) * arrayDistance P a))

/-- R0485 Component tests for equality in the uncertainty inequality: with R0476, R0478 and R0484
  notation, for every P, E + T = M iff T = H(J) iff T_∞ = H(J) iff E + T(P^n)/n = M for any integer
  n ≥ 1. In this case T(P^n) = nH(J) for all n ≥ 1. Equivalent conditions on the laws P_j for j ∈
  supp J are that each has independent perfect coverings in compact metric spaces, each passes all
  linear tests at k ≥ 4, each passes all 4/k tests, each passes all 50d/k tests, or each allows
  arbitrarily small discrepancy D. For any two rows or two columns of P with disjoint supports and
  masses p, q, T ≥ (pq)²/6 and pq ≤ 2√(I(X;Y|C)/2) + 2√(I(X;Y|D)/2) + 2√(I(C;D)/2) for all
  auxiliaries. Two such positive-mass rows or columns in a connected P or in some P_j (j ∈ supp J)
  imply the uniform gap of R0478 for P. Whenever E + T > M, the largest such δ is E + T_∞ − M -/
def ComponentCriterion : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (E P + T P = M P ↔ T P = componentEntropy P) ∧
    (E P + T P = M P ↔ Tinf P = componentEntropy P) ∧
    (∀ n : ℕ, 0 < n → (E P + rate P n = M P ↔ E P + T P = M P)) ∧
    (E P + T P = M P → ∀ n : ℕ, 0 < n → T (power P n) = n * componentEntropy P) ∧
    (E P + T P = M P ↔ EachComponent P CompactIndependentCovering) ∧
    (E P + T P = M P ↔ EachComponent P LinearTests) ∧
    (E P + T P = M P ↔ EachComponent P SharpArrayTests) ∧
    (E P + T P = M P ↔ EachComponent P ArrayTests) ∧
    (E P + T P = M P ↔ EachComponent P SmallDiscrepancy) ∧
    DisjointRowBound P ∧ DisjointRowBound (transpose P) ∧
    (ConnectedSupport P → DisjointRows P ∨ DisjointRows (transpose P) →
      UniformUncertaintyGap P) ∧
    (∀ j ∈ components P, DisjointRows (componentLaw P j) ∨
      DisjointRows (transpose (componentLaw P j)) → UniformUncertaintyGap P) ∧
    (M P < E P + T P → IsGreatest {δ : ℝ | 0 < δ ∧ ∀ n : ℕ, 0 < n →
      ∀ r : Extension (power P n), (n : ℝ) * (M P - E P + δ) ≤ r.costT}
      (E P + Tinf P - M P))

end Statements

end B0185
