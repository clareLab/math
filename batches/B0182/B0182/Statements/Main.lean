module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

namespace B0182

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable def gowersNorm {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ) : ℝ :=
  ‖𝔼 x : G, 𝔼 h : Fin s → G, ∏ ω : Fin s → Bool,
      (starRingEnd ℂ)^[#{i | ω i}] (f (x + ∑ i, if ω i then h i else 0))‖ ^ ((2 : ℝ) ^ s)⁻¹

namespace Statements

def cubeDiff {V G : Type*} [AddCommGroup V] [AddCommGroup G] {k : ℕ} (P : V → G)
    (h : Fin k → V) (x : V) : G :=
  ∑ S : Finset (Fin k), ((-1 : ℤ) ^ (k - S.card)) • P (x + ∑ i ∈ S, h i)

def IsNonclassicalPoly {V G : Type*} [AddCommGroup V] [AddCommGroup G] (d : ℕ)
    (P : V → G) : Prop :=
  ∀ (h : Fin (d + 1) → V) (x : V), cubeDiff P h x = 0

section Ergodic

variable {X : Type*} [MeasurableSpace X]

noncomputable def cubeAverage {Γ : Type*} [AddCommGroup Γ] [AddAction Γ X] (μ : Measure X)
    (H : AddSubgroup Γ) [Fintype H] (s : ℕ) (f : X → ℂ) : ℝ :=
  (𝔼 h : Fin s → H, ∫ x, ∏ ω : Fin s → Bool,
      (starRingEnd ℂ)^[#{i | ω i}] (f ((∑ i, if ω i then (h i : Γ) else 0) +ᵥ x)) ∂μ).re

noncomputable def ghkPow {Γ : Type*} [AddCommGroup Γ] [AddAction Γ X] (μ : Measure X) (s : ℕ)
    (f : X → ℂ) : ℝ :=
  ⨅ H : {H : AddSubgroup Γ // Finite H},
    haveI : Fintype H.1 := @Fintype.ofFinite _ H.2
    cubeAverage μ H.1 s f

def IsErgodicAction (Γ : Type*) [AddCommGroup Γ] [AddAction Γ X] (μ : Measure X) : Prop :=
  ∀ s : Set X, MeasurableSet s → (∀ γ : Γ, (γ +ᵥ ·) ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0

def IsOfOrderAtMost (Γ : Type*) [AddCommGroup Γ] [AddAction Γ X] (μ : Measure X) (k : ℕ) :
    Prop :=
  ∀ f : X → ℂ, MemLp f ⊤ μ → ghkPow (Γ := Γ) μ (k + 1) f = 0 → f =ᵐ[μ] 0

def IsPolynomial (Γ : Type*) [AddCommGroup Γ] [AddAction Γ X] (μ : Measure X) (k : ℕ)
    (P : X → UnitAddCircle) : Prop :=
  Measurable P ∧ ∀ γ : Fin (k + 1) → Γ, ∀ᵐ x ∂μ,
    ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • P ((∑ i ∈ S, γ i) +ᵥ x) = 0

def IsAbramov (Γ : Type*) [AddCommGroup Γ] [AddAction Γ X] (μ : Measure X) (k : ℕ) : Prop :=
  ∀ f : X → ℂ, MemLp f 2 μ → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (c : Fin n → ℂ)
    (P : Fin n → X → UnitAddCircle), (∀ i, IsPolynomial Γ μ k (P i)) ∧
      eLpNorm (fun x => f x - ∑ i, c i * (AddCircle.toCircle (P i x) : ℂ)) 2 μ < ENNReal.ofReal ε

structure IsSystem (Γ : Type*) [AddCommGroup Γ] [AddAction Γ X] (μ : Measure X) : Prop where
  standardBorelSpace : StandardBorelSpace X
  isProbabilityMeasure : IsProbabilityMeasure μ
  measurableConstVAdd : MeasurableConstVAdd Γ X
  vaddInvariantMeasure : VAddInvariantMeasure Γ X μ

end Ergodic

def primary (G : Type*) [AddCommGroup G] (p : ℕ) : Set G :=
  {g | ∃ n : ℕ, p ^ n • g = 0}

def StrongInverse (m k : ℕ) [NeZero m] {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)] : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → Antitone ε → ∃ M : ℕ, ∀ (i : ι)
    (f : G i → ℂ), (∀ x, ‖f x‖ ≤ 1) → η ≤ gowersNorm (k + 1) f →
      ∃ H : Finset (Fin M → G i), (1 / 2 : ℝ) * (Fintype.card (G i) : ℝ) ^ M ≤ H.card ∧
        ∀ h ∈ H, ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧ ∃ P : G i → UnitAddCircle, IsNonclassicalPoly k P ∧
          ∃ F : EuclideanSpace ℂ (Fin M → ZMod m) → ℂ, LipschitzWith (M : NNReal) F ∧
            1 / (j : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
            𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
              F (WithLp.toLp 2 fun a => f (x + ∑ t, (a t).val • h t))‖ ≤ ε j

structure TorsionGroup (m : ℕ) where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [fintype : Fintype carrier]
  torsion : ∀ g : carrier, m • g = 0

attribute [instance] TorsionGroup.addCommGroup TorsionGroup.fintype

structure IsCountablyGeneratedSystem {X : Type*} [MeasurableSpace X] (Γ : Type*) [AddCommGroup Γ]
    [AddAction Γ X] (μ : Measure X) : Prop where
  countablyGenerated : MeasurableSpace.CountablyGenerated X
  isProbabilityMeasure : IsProbabilityMeasure μ
  measurableConstVAdd : MeasurableConstVAdd Γ X
  vaddInvariantMeasure : VAddInvariantMeasure Γ X μ

def UniformStrongInverse (m k : ℕ) [NeZero m] {ι : Type*} (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → ∃ M : ℕ, 1 ≤ M ∧ ∀ (i : ι)
    (f : G i → ℂ), (∀ x, ‖f x‖ ≤ 1) → η ≤ gowersNorm (k + 1) f →
      ∃ H : Finset (Fin M → G i), (1 / 2 : ℝ) * (Fintype.card (G i) : ℝ) ^ M ≤ H.card ∧
        ∀ h ∈ H, ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧ ∃ P : G i → UnitAddCircle, IsNonclassicalPoly k P ∧
          ∃ F : EuclideanSpace ℂ (Fin M → ZMod m) → ℂ, LipschitzWith (M : NNReal) F ∧
            (∀ z, ‖F z‖ ≤ 1) ∧ 1 / (j : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
            𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
              F (WithLp.toLp 2 fun a => f (x + ∑ t, (a t).val • h t))‖ < ε j

def AbramovProperty (Γ : Type) [AddCommGroup Γ] (k : ℕ) : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [AddAction Γ X] (μ : Measure X),
    IsCountablyGeneratedSystem Γ μ → IsErgodicAction Γ μ → IsOfOrderAtMost Γ μ k →
      IsAbramov Γ μ k

def IsAdmissibleOrder (m k : ℕ) : Prop :=
  k ≤ 1 ∨ (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → k ≤ p + 2)

/-- R0467 The Abramov and strong inverse theorems have the same range, k ≤ p + 2 over F_p: for
  integers m ≥ 1 and k ≥ 0 each of the following holds if and only if k ≤ 1 or m is squarefree and k
  ≤ p + 2 for every prime p dividing m. (i) Every ergodic (⊕_ℕ ℤ/m)-system of order at most k on a
  countably generated probability space is Abramov of order at most k. (ii) The strong inverse
  property below holds uniformly over all finite abelian groups G with mG = 0. (iii) It holds
  uniformly over (ℤ/m)^n for n ≥ 0. The property, which fails in the cases of R0120 and R0121,
  is that for every η > 0 and ε : ℕ → (0, ∞) there is M ≥ 1 such that for every such G and f : G → ℂ
  with |f| ≤ 1 and ‖f‖_{U^{k+1}} ≥ η, for at least half the h ∈ G^M there are 1 ≤ j ≤ M, a
  non-classical polynomial P : G → ℝ/ℤ of degree at most k and an M-Lipschitz F : ℂ^((ℤ/m)^M) → ℂ in
  the Euclidean metric with |F| ≤ 1, |E_x f(x)·e(−P(x))| ≥ 1/j and E_x |e(P(x)) − F((f(x + a·h))_{a
  ∈ (ℤ/m)^M})| < ε(j), where e(θ) = exp(2πiθ) and a·h = Σ_i a_i h_i -/
def TorsionClassification : Prop :=
  ∀ (m k : ℕ) [NeZero m],
    (AbramovProperty (ℕ →₀ ZMod m) k ↔ IsAdmissibleOrder m k) ∧
    (UniformStrongInverse m k (fun G : TorsionGroup m => G.carrier) ↔ IsAdmissibleOrder m k) ∧
    (UniformStrongInverse m k (fun n : ℕ => Fin n → ZMod m) ↔ IsAdmissibleOrder m k)

def HasNonAbramovFactor (Γ : Type) [AddCommGroup Γ] (k : ℕ) (K : Set Γ) : Prop :=
  ∃ (X Y : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
    (_ : AddAction Γ X) (_ : AddAction Γ Y) (μ : Measure X) (ν : Measure Y) (π : Y → X),
    IsSystem Γ μ ∧ IsSystem Γ ν ∧ IsErgodicAction Γ μ ∧ IsOfOrderAtMost Γ μ k ∧
    ¬ IsAbramov Γ μ k ∧ IsErgodicAction Γ ν ∧ IsAbramov Γ ν k ∧ IsOfOrderAtMost Γ ν k ∧
    Measurable π ∧ Measure.map π ν = μ ∧ (∀ (γ : Γ) y, π (γ +ᵥ y) = γ +ᵥ π y) ∧
    ∀ γ ∈ K, (∀ x : X, γ +ᵥ x = x) ∧ ∀ y : Y, γ +ᵥ y = y

/-- R0468 The Abramov property for countable abelian groups of bounded exponent: for every countable
  abelian group Γ of bounded exponent and every integer k ≥ 0, the following are equivalent. (i)
  Every ergodic Γ-system of order at most k on a countably generated probability space is Abramov of
  order at most k. (ii) Either k ≤ 1 or every infinite p-primary component Γ_p satisfies |pΓ_p| < ∞
  and k ≤ p + 2. (iii) Among ergodic Γ-systems of order at most k on standard Borel probability
  spaces, the Abramov property of order at most k passes to factors under everywhere equivariant
  measurable measure-preserving maps -/
def AbramovClassification : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] [Countable Γ], (∃ m : ℕ, 0 < m ∧ ∀ g : Γ, m • g = 0) →
    ∀ k : ℕ, (AbramovProperty Γ k ↔ k ≤ 1 ∨
      ∀ p : ℕ, p.Prime → (primary Γ p).Infinite → ((p • ·) '' primary Γ p).Finite ∧ k ≤ p + 2) ∧
      (AbramovProperty Γ k ↔ ¬ HasNonAbramovFactor Γ k ∅)

/-- R0469 The strong inverse theorem for families of finite abelian groups of bounded exponent: for
  integers m ≥ 1 and k ≥ 0 and every family (G_i) of finite abelian groups with mG_i = 0, the strong
  inverse property of R0467 holds uniformly in i if and only if k ≤ 1 or for every prime p dividing
  m the orders |pG_{i,p}| are bounded in i and, if k > p + 2, so are |G_{i,p}|, where G_{i,p} is the
  p-primary component of G_i -/
def FamilyClassification : Prop :=
  ∀ (m k : ℕ) [NeZero m] {ι : Type} (G : ι → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)], (∀ i (g : G i), m • g = 0) →
      (UniformStrongInverse m k G ↔ k ≤ 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m →
        BddAbove (Set.range fun i => Nat.card ((p • ·) '' primary (G i) p)) ∧
          (p + 2 < k → BddAbove (Set.range fun i => Nat.card (primary (G i) p))))

/-- R0470 The Abramov property of order at most k need not pass to factors: for every prime p,
  natural numbers r and k with (r = 1 and k ≥ p + 3) or (r ≥ 2 and k ≥ 2), abelian group Γ and
  quotient map Γ → ⊕_ℕ ℤ/p^r, there are ergodic Γ-systems X and Y on standard Borel probability
  spaces and a measurable measure-preserving map Y → X equivariant everywhere. Both actions factor
  through the given quotient map and both systems have order at most k (using the infimum of cube
  averages over finite subgroups). Y is Abramov of order at most k and X is not -/
def NonAbramovQuotients : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r k : ℕ), (r = 1 ∧ p + 3 ≤ k) ∨ (2 ≤ r ∧ 2 ≤ k) →
    ∀ (Γ : Type) [AddCommGroup Γ] (ψ : Γ →+ (ℕ →₀ ZMod (p ^ r))), Function.Surjective ψ →
      HasNonAbramovFactor Γ k {γ | ψ γ = 0}

noncomputable def stabilityThreshold : ℕ → ℝ → ℝ
  | 0, ε => ε ^ 2 / 4
  | d + 1, ε => min (ε / 2)
      (stabilityThreshold d (min (ε ^ 2 / 224) ((1 / 2 : ℝ) ^ d / 8)) / (4 * (1 + 2 ^ (d + 2))))

end Statements

end B0182
