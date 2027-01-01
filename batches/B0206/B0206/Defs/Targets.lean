module

public import B0206.Defs.Banach
public import B0206.Defs.Carnot
public import B0206.Defs.Couple
public import B0206.Defs.Forest
public import B0206.Base.Definitions
public import B0206.Base.Heisenberg.LieAlgebra
public import B0197.Statements.Main
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0206.Statements

noncomputable section

open B0206 B0206.Base

def IsCarnotEmbedding4 {𝔤 X : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [NormedAddCommGroup X]
    (σ : Stratification 𝔤) (f : 𝔤 → X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y, c * carnotCaratheodoryDist σ x y ≤ ‖f x - f y‖ ∧
    ‖f x - f y‖ ≤ 4 * carnotCaratheodoryDist σ x y

def ContainsAllCarnotGroups (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤),
    ∃ f : 𝔤 → X, IsCarnotEmbedding4 σ f

abbrev CarnotMaps (X : Type) : Type 1 :=
  ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤], Stratification 𝔤 → 𝔤 → X

def EmbedsInCarnotGroup {A : Type} (δ : A → A → ℝ) : Prop :=
  ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℝ 𝔤) (_ : FiniteDimensional ℝ 𝔤)
    (σ : Stratification 𝔤) (f : A → 𝔤) (c C : ℝ), 0 < c ∧ ∀ x y,
      c * δ x y ≤ carnotCaratheodoryDist σ (f x) (f y) ∧
      carnotCaratheodoryDist σ (f x) (f y) ≤ C * δ x y

def ContainsHeisenberg (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ f : HeisenbergAlgebra → X,
    IsBiLipschitz (carnotCaratheodoryDist HeisenbergAlgebra.stratification) f

def wordDistR (g h : DiscreteHeisenberg) : ℝ := (DiscreteHeisenberg.wordDist g h : ℝ)

def HeisenbergBallsUniform (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (C : ℝ) : Prop :=
  ∀ N : ℕ, ∃ f : DiscreteHeisenberg → X,
    HasDistortionLE wordDistR (fun x : X => ‖x‖) (DiscreteHeisenberg.wordBall N) f C

noncomputable def wordMetricOf {Γ : Type} [Group Γ] (S : Finset Γ) (g h : Γ) : ℕ :=
  sInf {n | ∃ l : List Γ, l.length = n ∧ (∀ s ∈ l, s ∈ S) ∧ g * l.prod = h}

def UniformlyConvexRenorming : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X], SuperReflexive X →
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : UniformConvexSpace Y), Nonempty (X ≃L[ℝ] Y)

def PowerTypeRenorming : Prop :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [UniformConvexSpace Y],
    ∃ (Z : Type) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z) (_ : CompleteSpace Z) (p K : ℝ),
      2 ≤ p ∧ 0 < K ∧ PowerTypeInequality Z p K ∧ Nonempty (Y ≃L[ℝ] Z)

def UnboundedHeisenbergBallDistortion : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] (p K : ℝ),
    2 ≤ p → 0 < K → PowerTypeInequality Z p K → ∀ C : ℝ, ¬ HeisenbergBallsUniform Z C

structure OptimalityHypotheses : Prop where
  /-- Every superreflexive real Banach space X (every real Banach space finitely representable in X
    is reflexive) is linearly homeomorphic to a uniformly convex real Banach space. P. Enflo, Banach
    spaces which can be given an equivalent uniformly convex norm, Israel J. Math. 13 (1972)
    281–288; G. Pisier, Martingales in Banach spaces (in connection with type and cotype), course
    notes, IHP 2011, Theorem 3.37, (i) implies (iii), page 75. -/
  uniformConvexity : UniformlyConvexRenorming
  /-- Every uniformly convex real Banach space is linearly homeomorphic to a real Banach space Z
    such that, for some p ≥ 2 and K > 0, ‖(x + y)/2‖^p ≤ (‖x‖^p + ‖y‖^p)/2 − (‖(x − y)/2‖/K)^p for
    all x, y ∈ Z. G. Pisier, Martingales with values in uniformly convex spaces, Israel J. Math. 20
    (1975) 326–350, Theorem 3.1. -/
  powerType : PowerTypeRenorming
  /-- No real Banach space Z such that, for some p ≥ 2 and K > 0, ‖(x + y)/2‖^p ≤
    (‖x‖^p + ‖y‖^p)/2 − (‖(x − y)/2‖/K)^p for all x, y ∈ Z admits, for some real C and every
    N ∈ ℕ, a map of distortion at most C of the closed ball of radius N about the identity in the
    discrete Heisenberg group ℤ³ with the product (u, v, w)(u', v', w') = (u + u', v + v',
    w + w' + uv') and the word metric for a = (1, 0, 0), b = (0, 1, 0). T. Austin, A. Naor and
    R. Tessera, Sharp quantitative nonembeddability of the Heisenberg group into superreflexive
    Banach spaces, Groups Geom. Dyn. 7 (2013) 497–522, Theorem 1.3, page 500. -/
  ballDistortion : UnboundedHeisenbergBallDistortion

def FiniteDetermination : Prop :=
  ∀ (A : Type) (δ : A → A → ℝ), IsMetricFn δ → IsLocallyFiniteFn δ →
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (C : ℝ),
      (∀ E : Finset A, ∃ f : A → X, HasDistortionLE δ (fun x : X => ‖x‖) (E : Set A) f C) →
      ∃ f : A → X, IsBiLipschitz δ f

def LatticeWordMetricBound : Prop :=
  ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
    (Γ : Type) [Group Γ] (S : Finset Γ), (∀ s ∈ S, s⁻¹ ∈ S) →
    Subgroup.closure (S : Set Γ) = ⊤ → ∀ ι : Γ → 𝔤, Function.Injective ι →
    (∀ g h, ι (g * h) = bchProduct σ.step (ι g) (ι h)) →
    (∃ R : ℝ, ∀ x, ∃ g, carnotCaratheodoryDist σ x (ι g) ≤ R) →
    (∃ c : ℝ, 0 < c ∧ ∀ g, g ≠ 1 → c ≤ carnotCaratheodoryDist σ 0 (ι g)) →
    ∃ C C' : ℝ, ∀ g h, (wordMetricOf S g h : ℝ) ≤ C * carnotCaratheodoryDist σ (ι g) (ι h) + C'

structure FiniteDeterminationHypothesis : Prop where
  /-- A metric space A whose closed balls are finite admits a bi-Lipschitz embedding into a real
    Banach space X as soon as, for one real C, every finite subset of A admits a map into X of
    distortion at most C. M. I. Ostrovskii, Embeddability of locally finite metric spaces into
    Banach spaces is finitely determined, Proc. Amer. Math. Soc. 140 (2012) 2721–2730,
    Theorem 1.2. -/
  finiteDetermination : FiniteDetermination

structure LatticeHypotheses : Prop extends FiniteDeterminationHypothesis where
  /-- For a group Γ with a finite symmetric generating set S and an injective homomorphism ι into
    a finite-dimensional Carnot group with the Carnot–Carathéodory distance d of an inner product
    on its first layer, whose image is R-dense for some R and satisfies d(0, ι g) ≥ c for some
    fixed c > 0 and all g ≠ 1, there are C, C' with |g⁻¹h|_S ≤ C d(ι g, ι h) + C' for all g, h ∈ Γ.
    M. R. Bridson and A. Haefliger, Metric spaces of non-positive curvature (Springer 1999),
    Part I, Proposition 8.19. -/
  wordMetricBound : LatticeWordMetricBound

def CarnotUniversalLogTarget : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
    ContainsAllCarnotGroups X ∧
    (∀ n : ℕ, 1 ≤ n → LocalEuclideanLE X n (10 ^ 8 * Real.log (n + 1))) ∧
    ∀ a b : ℝ, 1 ≤ a → a < 2 → 2 < b → HasType X a ∧ HasCotype X b

def CarnotUniversalTypeTwoTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : CompleteSpace X), ContainsAllCarnotGroups X ∧ HasType X 2 ∧ HasCotype X (2 + ε)

def CarnotUniversalCotypeTwoTarget : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : CompleteSpace X), ContainsAllCarnotGroups X ∧ HasType X (2 - ε) ∧ HasCotype X 2

def SpanInherits (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (Φ : CarnotMaps X) : Prop :=
  ∀ (K : Type) [Countable K] (𝔤 : K → Type) [∀ k, LieRing (𝔤 k)] [∀ k, LieAlgebra ℝ (𝔤 k)]
    [∀ k, FiniteDimensional ℝ (𝔤 k)] (σ : ∀ k, Stratification (𝔤 k)),
    let X' : Submodule ℝ X :=
      (Submodule.span ℝ (⋃ k, Set.range (Φ (𝔤 k) (σ k)))).topologicalClosure
    TopologicalSpace.SeparableSpace X' ∧ (∀ k x, Φ (𝔤 k) (σ k) x ∈ X') ∧
    (∀ n D, LocalEuclideanLE X n D → LocalEuclideanLE X' n D) ∧
    (∀ a T, TypeConst X a T → TypeConst X' a T) ∧ (∀ b C, CotypeConst X b C → CotypeConst X' b C)

def CarnotSeparableTargets : Prop :=
  (∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (Φ : CarnotMaps X),
      (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤),
        IsCarnotEmbedding4 σ (Φ 𝔤 σ)) ∧
      (∀ n : ℕ, 1 ≤ n → LocalEuclideanLE X n (10 ^ 8 * Real.log (n + 1))) ∧
      (∀ a b : ℝ, 1 ≤ a → a < 2 → 2 < b → HasType X a ∧ HasCotype X b) ∧ SpanInherits X Φ) ∧
  (∀ ε : ℝ, 0 < ε → ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (Φ : CarnotMaps X),
      (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤),
        IsCarnotEmbedding4 σ (Φ 𝔤 σ)) ∧ HasType X 2 ∧ HasCotype X (2 + ε) ∧ SpanInherits X Φ) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (Φ : CarnotMaps X),
      (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤),
        IsCarnotEmbedding4 σ (Φ 𝔤 σ)) ∧ HasType X (2 - ε) ∧ HasCotype X 2 ∧ SpanInherits X Φ)

def NonSuperReflexiveLogLowerBound : Prop :=
  (∀ n : ℕ, 1 ≤ n → Real.log (n + 1) / 5 ≤ max 1 ((Real.log n - 1) / Real.pi)) ∧
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X], ¬ SuperReflexive X →
    ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, D < max 1 ((Real.log n - 1) / Real.pi) → ¬ LocalEuclideanLE X n D

def HeisenbergBallsNotSuperReflexive : Prop :=
  OptimalityHypotheses → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (C : ℝ), HeisenbergBallsUniform X C → ¬ SuperReflexive X

def HeisenbergForcesLogDistortion : Prop :=
  OptimalityHypotheses → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X], ((∃ C, HeisenbergBallsUniform X C) ∨ ContainsHeisenberg X) →
    ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, D < Real.log (n + 1) / 5 → ¬ LocalEuclideanLE X n D

def CarnotUniversalLogTargetSharp : Prop :=
  OptimalityHypotheses → ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : CompleteSpace X), ContainsAllCarnotGroups X ∧
    (∀ n : ℕ, 1 ≤ n → LocalEuclideanLE X n (10 ^ 8 * Real.log (n + 1)) ∧
      ∀ D : ℝ, D < Real.log (n + 1) / 5 → ¬ LocalEuclideanLE X n D) ∧
    ∀ a b : ℝ, 1 ≤ a → a < 2 → 2 < b → HasType X a ∧ HasCotype X b

def ReflexiveTargetsFor {K : Type} (A : K → Type) (δ : ∀ k, A k → A k → ℝ) : Prop :=
  (∃ (J : Type) (_ : Countable J) (E : J → Type) (_ : ∀ j, NormedAddCommGroup (E j))
      (_ : ∀ j, NormedSpace ℝ (E j)) (_ : ∀ j, FiniteDimensional ℝ (E j)),
      TopologicalSpace.SeparableSpace (lp E 2) ∧ IsReflexive (lp E 2) ∧
      (∀ n : ℕ, 1 ≤ n → LocalEuclideanLE (lp E 2) n (10 ^ 8 * Real.log (n + 1))) ∧
      ∀ k, ∃ f : A k → lp E 2, IsBiLipschitz (δ k) f) ∧
  (∀ ε : ℝ, 0 < ε → ∃ (J : Type) (_ : Countable J) (E : J → Type)
      (_ : ∀ j, NormedAddCommGroup (E j)) (_ : ∀ j, NormedSpace ℝ (E j))
      (_ : ∀ j, FiniteDimensional ℝ (E j)),
      TopologicalSpace.SeparableSpace (lp E 2) ∧ IsReflexive (lp E 2) ∧
      HasType (lp E 2) 2 ∧ HasCotype (lp E 2) (2 + ε) ∧
      ∀ k, ∃ f : A k → lp E 2, IsBiLipschitz (δ k) f) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ (J : Type) (_ : Countable J) (E : J → Type)
      (_ : ∀ j, NormedAddCommGroup (E j)) (_ : ∀ j, NormedSpace ℝ (E j))
      (_ : ∀ j, FiniteDimensional ℝ (E j)),
      TopologicalSpace.SeparableSpace (lp E 2) ∧ IsReflexive (lp E 2) ∧
      HasType (lp E 2) (2 - ε) ∧ HasCotype (lp E 2) 2 ∧
      ∀ k, ∃ f : A k → lp E 2, IsBiLipschitz (δ k) f)

def DiscreteReflexiveTargets : Prop :=
  FiniteDeterminationHypothesis →
    ∀ (K : Type) [Countable K] (A : K → Type) (δ : ∀ k, A k → A k → ℝ),
    (∀ k, IsMetricFn (δ k)) → (∀ k, IsLocallyFiniteFn (δ k)) → (∀ k, EmbedsInCarnotGroup (δ k)) →
    ReflexiveTargetsFor A δ

def HeisenbergLatticeReflexiveTargets : Prop :=
  FiniteDeterminationHypothesis →
    ReflexiveTargetsFor (fun k : ℕ => B0197.Statements.lattice (k + 1))
      (fun _ g h => (B0197.Statements.wordDist g h : ℝ))

def CarnotLatticeReflexiveTargets : Prop :=
  LatticeHypotheses → ∀ (K : Type) [Countable K] (Γ : K → Type) [∀ k, Group (Γ k)]
    (S : ∀ k, Finset (Γ k)) (𝔤 : K → Type) [∀ k, LieRing (𝔤 k)] [∀ k, LieAlgebra ℝ (𝔤 k)]
    [∀ k, FiniteDimensional ℝ (𝔤 k)] (σ : ∀ k, Stratification (𝔤 k)) (ι : ∀ k, Γ k → 𝔤 k),
    (∀ k, ∀ s ∈ S k, s⁻¹ ∈ S k) → (∀ k, Subgroup.closure (S k : Set (Γ k)) = ⊤) →
    (∀ k, Function.Injective (ι k)) →
    (∀ k g h, ι k (g * h) = bchProduct (σ k).step (ι k g) (ι k h)) →
    (∀ k, ∃ R : ℝ, ∀ x, ∃ g, carnotCaratheodoryDist (σ k) x (ι k g) ≤ R) →
    (∀ k, ∃ c : ℝ, 0 < c ∧ ∀ g, g ≠ 1 → c ≤ carnotCaratheodoryDist (σ k) 0 (ι k g)) →
    ReflexiveTargetsFor Γ (fun k g h => (wordMetricOf (S k) g h : ℝ))

def ForestInterpolation : Prop :=
  (∀ r p s : ℝ, 1 < r → r < p → p < s → ∀ T : HilbertForest, T.toNormed.TransferLE 2 →
      MatrixBoundFun (T.toNormed.wNorm p) r s (cRPS r p s)) ∧
  (∀ r p s : ℝ, 1 < r → r < p → p < s → ∀ T : HilbertForest, T.toNormed.TransferLE 2 →
      MatrixBoundFun (T.toNormed.circNorm p) r s (cCircRPS r p s)) ∧
  (∀ a p b : ℝ, 1 < p → 1 < a → a < conj p → conj p < b → ∀ T : HilbertForest,
      T.toNormed.TransferLE 2 →
        MatrixBoundFun (T.toNormed.wDual p) a b (cRPS (conj b) p (conj a))) ∧
  (∀ T : NormedForest, T.TransferLE 2 → ∀ n : ℕ, 1 ≤ n → ∀ F : Fin n → T.Family,
      T.tensorW 2 2 n F ≤
        500 * Real.sqrt (Real.logb 2 (n + 1)) * Real.sqrt (∑ i, T.wNorm 2 (F i) ^ 2) ∧
      Real.sqrt (∑ i, T.wNorm 2 (F i) ^ 2) ≤
        46100 * Real.sqrt (Real.logb 2 (n + 1)) * T.tensorW 2 2 n F) ∧
  (∀ T : HilbertForest, T.toNormed.TransferLE 2 → ∀ n : ℕ, 1 ≤ n →
      OrthoBoundFun (T.toNormed.wNorm 2) n (2.31e7 * Real.logb 2 (n + 1)) ∧
      ∀ K : ℝ, OrthoBoundFun (T.toNormed.wNorm 2) n K ↔ OrthoBoundFun (T.toNormed.wDual 2) n K) ∧
  (∀ T : HilbertForest, T.toNormed.TransferLE 2 →
      SubquotientEuclideanLE (T.toNormed.wNorm 2) (fun d => 4.62e7 * Real.logb 2 (d + 1)) ∧
      SubquotientEuclideanLE (T.toNormed.wDual 2) (fun d => 4.62e7 * Real.logb 2 (d + 1)))

end

end B0206.Statements
