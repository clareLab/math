module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section

namespace B0189.Statements

open Matrix
open scoped ComplexOrder

structure Graph where
  n : ℕ
  rel : Fin n → Fin n → Prop
  refl : ∀ i, rel i i
  symm : ∀ i j, rel i j → rel j i

def edgeless (m : ℕ) : Graph := ⟨m, Eq, fun _ => rfl, fun _ _ h => h.symm⟩

def ofRelation {ι : Type} [Fintype ι] (R : ι → ι → Prop)
    (hr : ∀ i, R i i) (hs : ∀ i j, R i j → R j i) : Graph :=
  ⟨Fintype.card ι, fun i j => R ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm j),
    fun _ => hr _, fun _ _ => hs _ _⟩

def sumRel (G H : Graph) : Fin G.n ⊕ Fin H.n → Fin G.n ⊕ Fin H.n → Prop
  | .inl x, .inl y => G.rel x y
  | .inr x, .inr y => H.rel x y
  | _, _ => False

def disjointUnion (G H : Graph) : Graph :=
  ofRelation (sumRel G H)
    (fun x => by cases x <;> simp only [sumRel] <;> first | exact G.refl _ | exact H.refl _)
    (fun x y => by
      cases x <;> cases y <;> simp only [sumRel] <;>
        first | exact G.symm _ _ | exact H.symm _ _ | exact id)

def strongProduct (G H : Graph) : Graph :=
  ofRelation (fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2)
    (fun _ => ⟨G.refl _, H.refl _⟩) (fun _ _ h => ⟨G.symm _ _ h.1, H.symm _ _ h.2⟩)

def strongPower (G : Graph) : ℕ → Graph
  | 0 => edgeless 1
  | k + 1 => strongProduct (strongPower G k) G

def EntanglementAssisted (G H : Graph) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ W : Matrix (Fin d) (Fin d) ℂ, W.PosDef ∧
    ∃ E : Fin G.n → Fin H.n → Matrix (Fin d) (Fin d) ℂ,
      (∀ v y, (E v y).PosSemidef) ∧ (∀ v, ∑ y, E v y = W) ∧
      ∀ v w y z, ¬ G.rel v w → H.rel y z → E v y * E w z = 0

def SubspaceCohomomorphism (G H : Graph) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ L : Fin G.n → Fin H.n → Submodule ℂ (EuclideanSpace ℂ (Fin m)),
    (∀ v, (⨆ y, L v y) = ⊤) ∧ ∀ v w y z, ¬ G.rel v w → H.rel y z → L v y ⟂ L w z

def asymptoticSpectrum (R : Graph → Graph → Prop) : Set (Graph → ℝ) :=
  {φ | φ (edgeless 1) = 1 ∧ (∀ G H, φ (disjointUnion G H) = φ G + φ H) ∧
    (∀ G H, φ (strongProduct G H) = φ G * φ H) ∧ ∀ G H, R G H → φ G ≤ φ H}

def complementProjectiveRank (G : Graph) : ℝ :=
  sInf {c | ∃ (d r : ℕ) (P : Fin G.n → Matrix (Fin d) (Fin d) ℂ), 0 < r ∧
    (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧
    (∀ v w, ¬ G.rel v w → P v * P w = 0) ∧ c = (d : ℝ) / r}

structure TracialState (A : Type) [CStarAlgebra A] where
  toLinearMap : A →ₗ[ℂ] ℂ
  map_one : toLinearMap 1 = 1
  nonneg : ∀ a, 0 ≤ toLinearMap (star a * a)
  map_mul_comm : ∀ a b, toLinearMap (a * b) = toLinearMap (b * a)

def complementTracialRank (G : Graph) : ℝ :=
  sInf {c | 0 < c ∧ ∃ (A : Type) (_ : CStarAlgebra A) (τ : TracialState A) (P : Fin G.n → A),
    (∀ v, IsStarProjection (P v) ∧ τ.toLinearMap (P v) = ((c⁻¹ : ℝ) : ℂ)) ∧
    ∀ v w, ¬ G.rel v w → P v * P w = 0}

def IsTriangleFree (G : Graph) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → G.rel i j → G.rel j k → ¬ G.rel i k

def HasPerfectMatching (G : Graph) : Prop :=
  ∃ u : Fin G.n → Fin G.n, Function.Involutive u ∧ ∀ i, u i ≠ i ∧ G.rel i (u i)

def IsSignConflictGraph (G : Graph) (m n : ℕ) : Prop :=
  ∃ (D : Fin m → Fin n → ℤˣ)
    (e : Fin G.n ≃ {t : Fin m × Fin n × ℤˣ × ℤˣ // t.2.2.1 * t.2.2.2 = D t.1 t.2.1}),
    ∀ i j, G.rel i j ↔ i = j ∨
      ((e i).1.1 = (e j).1.1 ∧ (e i).1.2.2.1 ≠ (e j).1.2.2.1) ∨
      ((e i).1.2.1 = (e j).1.2.1 ∧ (e i).1.2.2.2 ≠ (e j).1.2.2.2)

open Filter Topology

def expPetzRenyiDivergence {d : ℕ} (a : ℝ) (T S : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (cfc (fun r : ℝ => r ^ a) T * cfc (fun r : ℝ => r ^ (1 - a)) S).trace.re ^ (a - 1)⁻¹

def informationRadius (D : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ → ℝ)
    (G : Graph) : ℝ :=
  sInf {b | 0 ≤ b ∧ ∃ (d : ℕ) (S : Matrix (Fin d) (Fin d) ℂ)
    (T : Fin G.n → Matrix (Fin d) (Fin d) ℂ), S.PosDef ∧ S.trace = 1 ∧
    (∀ v, (T v).PosSemidef ∧ (T v).trace = 1) ∧ (∀ v w, ¬ G.rel v w → T v * T w = 0) ∧
    ∀ v, D d (T v) S ≤ b}

def petzRenyiRadius (a : ℝ) : Graph → ℝ :=
  informationRadius fun _ T S => expPetzRenyiDivergence a T S

def petzRenyiLimitRadius : Graph → ℝ :=
  informationRadius fun _ T S => limUnder atTop fun a : ℝ => expPetzRenyiDivergence a T S

def approximateValues (G : Graph) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ ε : ℝ, 0 < ε → ∃ (d r : ℕ) (P : Fin G.n → Matrix (Fin d) (Fin d) ℂ),
    0 < r ∧ (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧ (d : ℝ) / r ≤ c + ε ∧
    ∀ v w, ¬ G.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ ε}

def traceApproximateValues (G : Graph) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ ε : ℝ, 0 < ε → ∃ (d r : ℕ) (P : Fin G.n → Matrix (Fin d) (Fin d) ℂ),
    0 < r ∧ (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧ (d : ℝ) / r ≤ c + ε ∧
    ∀ v w, ¬ G.rel v w → (P v * P w).trace.re / d ≤ ε}

def complementApproximateProjectiveRank (G : Graph) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ ε : ℝ, 0 < ε → ∃ (d r : ℕ) (P : Fin G.n → Matrix (Fin d) (Fin d) ℂ),
    0 < r ∧ (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧ (d : ℝ) / r ≤ c + ε ∧
    ∀ v w, ¬ G.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ ε}

def complementApproximateProjectiveRankNormalizedTrace (G : Graph) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ ε : ℝ, 0 < ε → ∃ (d r : ℕ) (P : Fin G.n → Matrix (Fin d) (Fin d) ℂ),
    0 < r ∧ (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧ (d : ℝ) / r ≤ c + ε ∧
    ∀ v w, ¬ G.rel v w → (P v * P w).trace.re / d ≤ ε}

end B0189.Statements

end

noncomputable section

namespace B0189.Statements

open Matrix Filter Topology
open scoped ComplexOrder

def ClassicalCohomomorphism (G H : Graph) : Prop :=
  ∃ f : Fin G.n → Fin H.n, ∀ v w, ¬ G.rel v w → ¬ H.rel (f v) (f w)

def IsResolution {A : Type} [Ring A] (G H : Graph) (P : Fin G.n → Fin H.n → A) : Prop :=
  (∀ v, ∑ y, P v y = 1) ∧ (∀ v y z, P v y * P v z = if y = z then P v y else 0) ∧
    ∀ v w y z, ¬ G.rel v w → H.rel y z → P v y * P w z = 0

def IdempotentCohomomorphism (G H : Graph) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ P : Fin G.n → Fin H.n → Matrix (Fin d) (Fin d) ℂ, IsResolution G H P

def QuantumCohomomorphism (G H : Graph) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ P : Fin G.n → Fin H.n → Matrix (Fin d) (Fin d) ℂ,
    IsResolution G H P ∧ ∀ v y, IsSelfAdjoint (P v y)

def CommutingQuantumCohomomorphism (G H : Graph) : Prop :=
  ∃ (A : Type) (_ : CStarAlgebra A) (_ : TracialState A) (P : Fin G.n → Fin H.n → A),
    IsResolution G H P ∧ ∀ v y, IsSelfAdjoint (P v y)

def IsMeasurementFamily (G H : Graph) {d : ℕ}
    (P : Fin G.n → Fin H.n → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ v y, (P v y).PosSemidef) ∧ (∀ v, ∑ y, P v y = 1) ∧
    ∀ v w y z, ¬ G.rel v w → H.rel y z → P v y * P w z = 0

def MaximallyEntangledInDimension (d : ℕ) (G H : Graph) : Prop :=
  0 < d ∧ ∃ P : Fin G.n → Fin H.n → Matrix (Fin d) (Fin d) ℂ, IsMeasurementFamily G H P

def MaximallyEntangled (G H : Graph) : Prop := ∃ d, MaximallyEntangledInDimension d G H

def HasFourOutcomeMeasurement (G H : Graph) : Prop :=
  ∃ (P : Fin G.n → Fin H.n → Matrix (Fin 6) (Fin 6) ℂ) (x : Fin G.n), IsMeasurementFamily G H P ∧
    (∀ v, v ≠ x → ∀ y, IsIdempotentElem (P v y)) ∧
    ∃ e : Fin 4 ↪ Fin H.n, (∀ y, P x y ≠ 0 ↔ y ∈ Set.range e) ∧
      ∀ i, P x (e i) * P x (e i) = (3 / 4 : ℂ) • P x (e i)

def independenceNumber (R : Graph → Graph → Prop) (G : Graph) : ℕ :=
  sSup {m | R (edgeless m) G}

def shannonCapacity (R : Graph → Graph → Prop) (G : Graph) : ℝ :=
  sSup {x | ∃ n : ℕ, 0 < n ∧ x = (independenceNumber R (strongPower G n) : ℝ) ^ (n : ℝ)⁻¹}

def IsFittingMatrix {K : Type} [Field K] (G : Graph) (t : ℕ)
    (M : Matrix (Fin G.n × Fin t) (Fin G.n × Fin t) K) : Prop :=
  (∀ v i j, M (v, i) (v, j) = if i = j then 1 else 0) ∧
    ∀ v w, ¬ G.rel v w → ∀ i j, M (v, i) (w, j) = 0

def fractionalHaemersBound (K : Type) [Field K] (G : Graph) : ℝ :=
  sInf {c | ∃ t : ℕ, 0 < t ∧ ∃ M : Matrix (Fin G.n × Fin t) (Fin G.n × Fin t) K,
    IsFittingMatrix G t M ∧ c = (M.rank : ℝ) / t}

def haemersBound (G : Graph) : ℝ :=
  sInf {c | ∃ M : Matrix (Fin G.n × Fin 1) (Fin G.n × Fin 1) ℂ,
    IsFittingMatrix G 1 M ∧ c = (M.rank : ℝ)}

def tracialPackingNumber (G : Graph) : ℝ :=
  sSup {r | ∃ (A : Type) (_ : CStarAlgebra A) (τ : TracialState A) (P : Fin G.n → A),
    (∀ v, IsStarProjection (P v)) ∧ (∀ v w, v ≠ w → G.rel v w → P v * P w = 0) ∧
    r = ∑ v, (τ.toLinearMap (P v)).re}

def relativeCapacity (R : Graph → Graph → Prop) (g : Graph → ℝ) (G : Graph) : ℝ :=
  sSup {x | ∃ (n : ℕ) (C : Graph), 0 < n ∧ 0 < C.n ∧
    x = ((independenceNumber R (strongProduct (strongPower G n) C) : ℝ) / g C) ^ (n : ℝ)⁻¹}

def dominatedValues (R : Graph → Graph → Prop) (g : Graph → ℝ) (G : Graph) : Set ℝ :=
  {x | ∃ φ ∈ asymptoticSpectrum R, φ ≤ g ∧ x = φ G}

abbrev SquareOutcome := Fin 6 × Bool × Bool

def squareSign (s : SquareOutcome) (j : ℕ) : Bool :=
  if j = 0 then s.2.1 else if j = 1 then s.2.2
  else xor (xor s.2.1 s.2.2) (decide (s.1.val = 5))

def squareMultiplicity (s : SquareOutcome) : ℕ :=
  if s.1.val = 0 then (if s.2.1 = false ∧ s.2.2 = false then 63 else 59)
  else if s.1.val < 3 then 60 else if s.2.1 then 59 else 61

def squareDisagreement (s t : SquareOutcome) : Prop :=
  s.1.val < 3 ∧ 3 ≤ t.1.val ∧ squareSign s (t.1.val - 3) ≠ squareSign t s.1.val

abbrev SquareCopy := Σ s : SquareOutcome, Fin (squareMultiplicity s)

def IsMagicSquareGraph (G : Graph) : Prop :=
  ∃ e : Fin G.n ≃ SquareCopy, ∀ i j, G.rel i j ↔ i = j ∨
    ((e i).1.1 ≠ (e j).1.1 ∧ ¬ squareDisagreement (e i).1 (e j).1 ∧
      ¬ squareDisagreement (e j).1 (e i).1)

end B0189.Statements

end

noncomputable section

namespace B0189.Statements

open Matrix Polynomial

def IsFittingPencilDegeneration (G : Graph) (n m h : ℕ) : Prop :=
  ∃ (U V : Fin G.n → Fin m → Fin n → ℂ[X]) (W : Matrix (Fin m) (Fin m) ℂ[X]),
    (∀ i j, constantCoeff (W i j) = if i = j then 1 else 0) ∧
    (∀ i j, ∑ v, U v i ⬝ᵥ V v j = X ^ h * W i j) ∧
    ∀ v w, v ≠ w → G.rel v w → ∀ i j, X ^ (h + 1) ∣ U v i ⬝ᵥ V w j

end B0189.Statements

end

noncomputable section

namespace B0189.Statements

open Matrix Filter Topology

structure SylvesterMatrixRank (R : Type) [Ring R] where
  rank : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) R → ℝ
  zero : ∀ m n, rank (0 : Matrix (Fin m) (Fin n) R) = 0
  one : rank (1 : Matrix (Fin 1) (Fin 1) R) = 1
  left : ∀ {m n k} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R),
    rank (A * B) ≤ rank A
  right : ∀ {m n k} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R),
    rank (A * B) ≤ rank B
  add : ∀ {m n l k} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin l) (Fin k) R),
    rank (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)) = rank A + rank B
  triangular : ∀ {m n l k} (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin l) (Fin k) R)
    (C : Matrix (Fin m) (Fin k) R),
    rank A + rank B ≤ rank (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A C 0 B))

def fittingRankRatios (G : Graph) (squareZero : Prop) : Set ℝ :=
  {x | ∃ (R : Type) (_ : Ring R) (_ : Algebra ℂ R) (ρ : SylvesterMatrixRank R)
    (M : Matrix (Fin G.n) (Fin G.n) R) (a : R),
    (∀ v, M v v = a) ∧ (∀ v w, ¬ G.rel v w → M v w = 0) ∧
    (squareZero → ∀ i j k l, M i j * M k l = 0) ∧
    0 < ρ.rank (of fun _ _ : Fin 1 => a) ∧ x = ρ.rank M / ρ.rank (of fun _ _ : Fin 1 => a)}

def fittingRate (G : Graph) (E : Set ℕ) : ℝ :=
  sSup {x : ℝ | x = 0 ∨ ∃ n m h : ℕ, 0 < n ∧ 0 < m ∧ h ∈ E ∧
    IsFittingPencilDegeneration G n m h ∧ x = (m : ℝ) / n}

end B0189.Statements

end

noncomputable section

namespace B0189.Statements

open Matrix

def regularFittingRanks (G : Graph) : Set ℝ :=
  {x | ∃ (R : Type) (_ : Ring R) (_ : Algebra ℂ R) (ρ : SylvesterMatrixRank R)
    (M : Matrix (Fin G.n) (Fin G.n) R),
    (∀ a : R, ∃ b, a * b * a = a) ∧
    (∀ {m n} (A : Matrix (Fin m) (Fin n) R), ρ.rank A = 0 → A = 0) ∧
    (∀ v, M v v = 1) ∧ (∀ v w, ¬ G.rel v w → M v w = 0) ∧ x = ρ.rank M}

open Filter Topology
open scoped ComplexOrder

def FractionalHaemersBounds : Prop :=
  ∀ G, 0 ≤ fractionalHaemersBound ℂ G ∧ fractionalHaemersBound ℂ G ≤ haemersBound G ∧
    fractionalHaemersBound ℂ G ≤ complementProjectiveRank G

def AuxiliaryGraphs : Prop :=
  ∀ (G : Graph) (n m h : ℕ), 0 < n → 0 < m → IsFittingPencilDegeneration G n m h →
    (m : ℝ) / n ≤ relativeCapacity ClassicalCohomomorphism haemersBound G ∧
    ∀ k : ℕ, ∃ C : Graph, C.n = m ^ k ∧ haemersBound C ≤ (h * (k : ℝ) + 1) * (n : ℝ) ^ k ∧
      ClassicalCohomomorphism (edgeless (m ^ k)) (strongProduct (strongPower G k) C) ∧
      ∀ (H : Graph) (d : ℕ), MaximallyEntangledInDimension d G H →
        MaximallyEntangledInDimension (d ^ k) (edgeless (m ^ k))
          (strongProduct (strongPower H k) C)

def CapacitySeparation : Prop :=
  ∃ (Z : Graph) (k s : ℕ), 0 < Z.n ∧ 0 < k ∧ MaximallyEntangledInDimension (6 ^ k) (edgeless s) Z ∧
    shannonCapacity QuantumCohomomorphism Z ≤ shannonCapacity CommutingQuantumCohomomorphism Z ∧
    shannonCapacity CommutingQuantumCohomomorphism Z ≤ fractionalHaemersBound ℂ Z ∧
    fractionalHaemersBound ℂ Z ≤ haemersBound Z ∧ haemersBound Z < (s : ℝ) ∧
    s ≤ independenceNumber MaximallyEntangled Z ∧
    independenceNumber MaximallyEntangled Z ≤ independenceNumber EntanglementAssisted Z ∧
    (independenceNumber EntanglementAssisted Z : ℝ) ≤ shannonCapacity EntanglementAssisted Z ∧
    ∀ l : ℕ,
      ((s : ℝ) / haemersBound Z) ^ l ≤
        (independenceNumber MaximallyEntangled (strongPower Z l) : ℝ) /
          haemersBound (strongPower Z l)
      ∧ ((s : ℝ) / haemersBound Z) ^ l ≤ shannonCapacity EntanglementAssisted (strongPower Z l) /
        shannonCapacity CommutingQuantumCohomomorphism (strongPower Z l)

def CommutingQuantumCapacityBounds : Prop :=
  ∀ G, shannonCapacity QuantumCohomomorphism G ≤ shannonCapacity CommutingQuantumCohomomorphism G ∧
    shannonCapacity CommutingQuantumCohomomorphism G ≤ fractionalHaemersBound ℂ G ∧
    ∀ (m : ℕ) (A : Type) [CStarAlgebra A] (_ : TracialState A)
      (P : Fin (edgeless m).n → Fin G.n → A), IsResolution (edgeless m) G P →
        (m : ℝ) ≤ fractionalHaemersBound ℂ G

def HaemersSeparationWith (Q : Graph → Graph → Prop) : Prop :=
  ∃ G H : Graph, G.n = 9630 ∧ H.n = 27494 ∧ HasFourOutcomeMeasurement G H ∧
    Q G H ∧
    EntanglementAssisted G H ∧ ¬ QuantumCohomomorphism G H ∧
    5 < fittingRate G Set.univ ∧ fittingRate G Set.univ ≤ fractionalHaemersBound ℂ G ∧
    fractionalHaemersBound ℂ H = 5 ∧ haemersBound H = 5 ∧
    independenceNumber ClassicalCohomomorphism H = 5 ∧
    ∀ l j : ℕ, IdempotentCohomomorphism (strongPower G l)
      (strongProduct (strongPower H l) (edgeless j)) →
      (fractionalHaemersBound ℂ G / 5) ^ l ≤ (j : ℝ)

def HaemersSeparation : Prop :=
  HaemersSeparationWith fun G _ => 5 < relativeCapacity ClassicalCohomomorphism haemersBound G

def SpectrumSeparation : Prop :=
  fractionalHaemersBound ℝ = fractionalHaemersBound ℂ ∧
    fractionalHaemersBound ℂ ∈ asymptoticSpectrum QuantumCohomomorphism ∧
    fractionalHaemersBound ℂ ∉ asymptoticSpectrum EntanglementAssisted ∧
    asymptoticSpectrum EntanglementAssisted ⊂ asymptoticSpectrum QuantumCohomomorphism

def FractionalHaemersSpectrum : Prop :=
  (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
    fractionalHaemersBound K = fractionalHaemersBound L) ∧
  fractionalHaemersBound ℂ ∈ asymptoticSpectrum IdempotentCohomomorphism ∧
  fractionalHaemersBound ℂ ∈ asymptoticSpectrum QuantumCohomomorphism

def IndependenceSeparation : Prop :=
  ∃ L : Graph, L.n = 27494 ∧ HasFourOutcomeMeasurement (edgeless 9630) L ∧
    independenceNumber MaximallyEntangled L = 9630 ∧
    independenceNumber EntanglementAssisted L = 9630 ∧
    independenceNumber QuantumCohomomorphism L = 9629 ∧
    independenceNumber CommutingQuantumCohomomorphism L = 9629 ∧
    fractionalHaemersBound ℂ L = 9630 ∧ 9629 ≤ tracialPackingNumber L ∧
    tracialPackingNumber L < 9630 ∧
    ∃ G H : Graph, G.n = 9630 ∧ H.n = 27494 ∧ HasFourOutcomeMeasurement G H ∧
      haemersBound H = 5 ∧ 5 < relativeCapacity ClassicalCohomomorphism haemersBound G ∧
      tracialPackingNumber L ≤ 9629 + 5 / relativeCapacity ClassicalCohomomorphism haemersBound G

def SingleMeasurementBound : Prop :=
  ∀ (G : Graph) (m d : ℕ), 0 < d →
    ∀ P : Fin (edgeless m).n → Fin G.n → Matrix (Fin d) (Fin d) ℂ,
      IsMeasurementFamily (edgeless m) G P →
      (m = 0 ∨ ∃ x, ∀ v, v ≠ x → ∀ y, IsIdempotentElem (P v y)) →
      (m : ℝ) ≤ fractionalHaemersBound ℂ G

def ComplementProjectiveRankSpectrum : Prop :=
  complementProjectiveRank ∈ asymptoticSpectrum EntanglementAssisted ∧
    (∀ G H, EntanglementAssisted G H → SubspaceCohomomorphism G H) ∧
    ∀ G H, SubspaceCohomomorphism G H → complementProjectiveRank G ≤ complementProjectiveRank H

def ComplementTracialRankMonotone : Prop :=
  ∀ G H, SubspaceCohomomorphism G H → complementTracialRank G ≤ complementTracialRank H

def ComplementTracialRankSpectrum : Prop :=
  complementTracialRank ∈ asymptoticSpectrum EntanglementAssisted

def TriangleFreeMatchingRanks : Prop :=
  ∀ G, IsTriangleFree G → HasPerfectMatching G →
    complementProjectiveRank G = (G.n : ℝ) / 2 ∧ complementTracialRank G = (G.n : ℝ) / 2 ∧
    ∀ l : ℕ,
      IsLeast {j : ℕ | EntanglementAssisted (strongPower G l) (edgeless j)} ((G.n / 2) ^ l)

def SignConflictGraphMatching : Prop :=
  ∀ G m n, IsSignConflictGraph G m n → IsTriangleFree G ∧ HasPerfectMatching G ∧ G.n = 2 * m * n

def MatchingApproximateRank : Prop :=
  ∀ G, IsTriangleFree G → HasPerfectMatching G → ∀ l : ℕ,
    complementApproximateProjectiveRank (strongPower G l) = ((G.n : ℝ) / 2) ^ l

def PetzRenyiRadiusSpectrum : Prop :=
  ∀ a : ℝ, 2 ≤ a → petzRenyiRadius a ∈ asymptoticSpectrum EntanglementAssisted

def ApproximateProjectiveRankLimit : Prop :=
  (∀ a b : ℝ, 1 < a → a ≤ b → ∀ G, petzRenyiRadius a G ≤ petzRenyiRadius b G) ∧
    (∀ G, Tendsto (fun a : ℝ => petzRenyiRadius a G) atTop
      (𝓝 (complementApproximateProjectiveRank G))) ∧
    complementApproximateProjectiveRank ∈ asymptoticSpectrum EntanglementAssisted

def ApproximateProjectiveRankBounds : Prop :=
  complementApproximateProjectiveRankNormalizedTrace = complementApproximateProjectiveRank ∧
    (∀ G, complementTracialRank G ≤ complementApproximateProjectiveRank G) ∧
    ∀ G, complementApproximateProjectiveRank G ≤ complementProjectiveRank G

def PetzRenyiLimitRadiusEq : Prop :=
  (∀ (d : ℕ) (T S : Matrix (Fin d) (Fin d) ℂ), T.PosSemidef → T.trace = 1 → S.PosDef →
    ∃ x : ℝ, Tendsto (fun a : ℝ => expPetzRenyiDivergence a T S) atTop (𝓝 x)) ∧
    petzRenyiLimitRadius = complementProjectiveRank

def RelativeSpectrum : Prop :=
  (∀ R, R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism →
    ∀ g ∈ asymptoticSpectrum R, ∀ G, IsLeast (dominatedValues R g G) (relativeCapacity R g G)) ∧
  ∀ φ ∈ asymptoticSpectrum ClassicalCohomomorphism, φ ≤ fractionalHaemersBound ℂ →
    ∃ ψ ∈ asymptoticSpectrum QuantumCohomomorphism, ψ ≤ φ

def RelativeCapacityBounds : Prop :=
  ∀ R, R = ClassicalCohomomorphism ∨ R = QuantumCohomomorphism →
    ∀ g ∈ asymptoticSpectrum R, ∀ G, IsCompact (dominatedValues R g G) ∧
      ∃ c, IsLeast (dominatedValues R g G) c ∧ relativeCapacity R g G ≤ c

open scoped Classical in
def fittingVariableCount (G : Graph) : ℕ :=
  Fintype.card (Option {e : Fin G.n × Fin G.n // e.1 ≠ e.2 ∧ G.rel e.1 e.2})

abbrev fittingAlgebra (G : Graph) : Type :=
  MvPolynomial (Fin (fittingVariableCount G)) ℂ ⧸
    Ideal.span (Set.range
      (MvPolynomial.X : Fin (fittingVariableCount G) →
        MvPolynomial (Fin (fittingVariableCount G)) ℂ))
      ^ 2

def AttainedFittingRatio (G : Graph) : Prop :=
  ∃ (ρ : SylvesterMatrixRank (fittingAlgebra G))
    (M : Matrix (Fin G.n) (Fin G.n) (fittingAlgebra G)) (x : fittingAlgebra G),
    (∀ v, M v v = x) ∧ (∀ v w, ¬ G.rel v w → M v w = 0) ∧
    (∀ i j k l, M i j * M k l = 0) ∧ 0 < ρ.rank (of fun _ _ : Fin 1 => x) ∧
    fittingRate G Set.univ = ρ.rank M / ρ.rank (of fun _ _ : Fin 1 => x)

def FittingRankMinimum : Prop :=
  ∀ G : Graph, 0 < G.n → ∀ s : Prop,
    IsLeast (fittingRankRatios G s) (fittingRate G Set.univ) ∧ AttainedFittingRatio G

def RegularFittingRankMinimum : Prop :=
  ∀ G : Graph, 0 < G.n → IsLeast (regularFittingRanks G) (fittingRate G Set.univ)

def FittingRateLimit : Prop :=
  ∀ G : Graph, 0 < G.n →
    (∀ E : Set ℕ, E.Nonempty → Tendsto (fun k : ℕ => fittingRate (strongPower G k) E ^ (k : ℝ)⁻¹)
      atTop (𝓝 (relativeCapacity ClassicalCohomomorphism haemersBound G))) ∧
    ∀ R g, ClassicalCohomomorphism ≤ R → R ≤ IdempotentCohomomorphism →
      fractionalHaemersBound ℂ ≤ g → g ≤ haemersBound →
      Tendsto (fun k : ℕ => sSup {x : ℝ | ∃ H : Graph, 0 < H.n ∧
        x = (independenceNumber R (strongProduct (strongPower G k) H) : ℝ) / g H} ^ (k : ℝ)⁻¹)
        atTop (𝓝 (relativeCapacity ClassicalCohomomorphism haemersBound G))

def ExceptionalRowBound : Prop :=
  ∀ (G : Graph) (m : ℕ) (A : Type) [CStarAlgebra A] (_ : TracialState A)
    (P : Fin m → Fin G.n → A) (x : Fin m), (∀ v, ∑ y, P v y = 1) →
    (∀ v y z, P v y * P v z = if y = z then P v y else 0) →
    (∀ v w y z, v ≠ x → v ≠ w → G.rel y z → P v y * P w z = 0) →
    (m : ℝ) ≤ fractionalHaemersBound ℂ G

def CodeRatios : Prop :=
  ∀ (Z : Graph) (s d : ℕ), 0 < Z.n → MaximallyEntangledInDimension d (edgeless s) Z →
    ∀ l : ℕ,
      ((s : ℝ) / haemersBound Z) ^ l ≤
        (independenceNumber MaximallyEntangled (strongPower Z l) : ℝ) /
          haemersBound (strongPower Z l)
      ∧ ((s : ℝ) / haemersBound Z) ^ l ≤ shannonCapacity EntanglementAssisted (strongPower Z l) /
        shannonCapacity CommutingQuantumCohomomorphism (strongPower Z l)

def AmplificationBound : Prop :=
  ∀ (G H : Graph) (n m t : ℕ), 0 < n → 5 * n < m → IsFittingPencilDegeneration G n m t →
    0 < H.n → haemersBound H ≤ 5 → MaximallyEntangledInDimension 6 G H →
    let k := 2 * t * (5 * n) ^ 2 + 1
    ∃ C : Graph, C.n = m ^ k ∧
      MaximallyEntangledInDimension (6 ^ k) (edgeless (m ^ k)) (strongProduct (strongPower H k) C) ∧
      haemersBound (strongProduct (strongPower H k) C) < (↑(m ^ k) : ℝ)

/-- R0500 Entanglement-assisted Shannon capacity can exceed commuting quantum capacity: let f be the
  complex fractional Haemers number, h complex minrank and α_ME the maximally entangled independence
  number with arbitrary POVMs. An idempotent resolution G → H has rows (P_vy)_y of pairwise
  annihilating idempotents summing to 1 with P_vy P_wz = 0 for nonconfusable v,w and confusable y,z.
  On every G, Θ_q(G) ≤ Θ_qc(G) ≤ f(G), and m ≤ f(G) for any such resolution from the edgeless
  m-vertex graph to G over a unital complex C*-algebra with a tracial state, even waiving the
  cross-row condition for one designated left row v. Some nonempty Z admits a maximally entangled
  code for s messages in dimension 6^k, k ≥ 1, with f(Z) ≤ h(Z) < s ≤ α_ME(Z) ≤ α_*(Z) ≤ Θ_*(Z). For
  any s-message maximally entangled code on any nonempty Z and integer l ≥ 0, both α_ME(Z^l)/h(Z^l)
  and Θ_*(Z^l)/Θ_qc(Z^l) are at least (s/h(Z))^l. Given a degeneration (n,m,t) of G as in R0506 with
  m > 5n and a six-dimensional maximally entangled cohomomorphism G → H with H nonempty and h(H) ≤
  5, take k = 2t(5n)^2 + 1. For some m^k-vertex C, H^k ⊠ C has minrank below m^k and a maximally
  entangled code for m^k messages in dimension 6^k -/
def CapacityGap : Prop :=
  CommutingQuantumCapacityBounds ∧ CapacitySeparation ∧ ExceptionalRowBound ∧ CodeRatios ∧
    AmplificationBound

/-- R0501 Strict inclusion of the entanglement-assisted graph spectrum in the quantum spectrum: the
  fractional Haemers number f_K is invariant under field extensions of finite degree, and f_K ≤ f_L
  for fields K,L admitting a unital ring homomorphism L → M_d(K), d ≥ 1. The real and complex
  versions agree, giving a quantum spectral point f outside the entanglement-assisted spectrum. This
  point is spectral for idempotent resolutions I of R0500 over M_d(ℂ), d ≥ 1, and satisfies 0 ≤ f ≤
  min{complex minrank, projective rank of the complement}. Some G,H of orders 9630,27494
  respectively admit an entanglement-assisted cohomomorphism G → H with maximal entanglement in
  dimension six, all encoding POVMs projective except one with exactly four nonzero effects, each
  3/4 times a projection. There is no quantum or commuting quantum cohomomorphism G → H. The
  unrestricted fitting pencil rate b of R0506 satisfies 5 < b(G) ≤ f(G), while f(H) = minrank_ℂ(H) =
  α(H) = α_I(H) = b(H) = 5. For integers l,j ≥ 0, G^l ≤_I H^l ⊠ E_j implies j ≥ (f(G)/5)^l, where
  E_j is the edgeless j-vertex graph -/
def StrictSpectrumInclusion : Prop :=
  FractionalHaemersSpectrum ∧ SpectrumSeparation ∧ FractionalHaemersBounds ∧
    (∀ (K L : Type) [Field K] [Field L] (d : ℕ), 0 < d →
      (L →+* Matrix (Fin d) (Fin d) K) → ∀ G, fractionalHaemersBound K G ≤
        fractionalHaemersBound L G) ∧
    HaemersSeparationWith fun G H => ¬ CommutingQuantumCohomomorphism G H ∧
      independenceNumber IdempotentCohomomorphism H = 5 ∧ fittingRate H Set.univ = 5

/-- R0502 One-shot zero-error communication with one nonprojective measurement: every maximally
  entangled code with at most one nonprojective encoding POVM on the Schmidt support has size at
  most the complex fractional Haemers number f. Some graph L of order 27494 has f(L) = α_ME(L) =
  α_*(L) = 9630 and α_q(L) = α_qc(L) = 9629, with ME, *, q and qc denoting maximal entanglement,
  entanglement assistance, quantum and commuting quantum respectively. On L a maximally entangled
  code for 9630 messages in dimension six has projective encoding POVMs except for one with exactly
  four nonzero effects, each 3/4 times a projection. The tracial packing number lies in [9629,9630)
  and is at most 9629 + 5/c(G) for some G,H of orders 9630,27494 with the same type of
  six-dimensional maximally entangled cohomomorphism G → H, minrank_ℂ(H) = 5 and c(G) =
  c(classical,minrank_ℂ,G) of R0506 greater than 5 -/
def OneShotSeparation : Prop :=
  SingleMeasurementBound ∧ IndependenceSeparation

def projectiveRatios (G : Graph) : Set ℝ :=
  {c | ∃ (d r : ℕ) (U : Fin G.n → Submodule ℂ (EuclideanSpace ℂ (Fin d))), 0 < r ∧
    (∀ v, Module.finrank ℂ (U v) = r) ∧ (∀ v w, ¬ G.rel v w → U v ⟂ U w) ∧ c = (d : ℝ) / r}

def tracialRatios (G : Graph) : Set ℝ :=
  {c | 0 < c ∧ ∃ (A : Type) (_ : CStarAlgebra A) (τ : TracialState A) (P : Fin G.n → A),
    (∀ v, IsStarProjection (P v) ∧ τ.toLinearMap (P v) = ((c⁻¹ : ℝ) : ℂ)) ∧
    ∀ v w, ¬ G.rel v w → P v * P w = 0}

def TriangleFreeBounds : Prop :=
  ∀ G, IsTriangleFree G → ∀ l : ℕ,
    ((G.n : ℝ) / 2) ^ l ≤ complementTracialRank (strongPower G l) ∧
    ((G.n : ℝ) / 2) ^ l ≤ complementApproximateProjectiveRank (strongPower G l) ∧
    ((G.n : ℝ) / 2) ^ l ≤ complementProjectiveRank (strongPower G l)

/-- R0503 Projective and tracial ranks of complements: both are entanglement-assisted spectral
  points and monotone under subspace cohomomorphisms G → H (subspaces L_vy of a common ℂ^d, d > 0,
  spanning in each row and orthogonal for nonconfusable v,w and confusable y,z). Every feasible
  ratio for either rank on H is feasible on G. Every entanglement-assisted cohomomorphism yields a
  subspace cohomomorphism. For triangle-free G and integer l ≥ 0 both ranks and the approximate
  projective rank of R0504 on the complement of G^l are at least (|G|/2)^l. With a perfect matching
  all three ranks equal this bound, also the least j with an entanglement-assisted cohomomorphism
  from G^l to the edgeless j-vertex graph. The conflict graphs of m × n sign matrices in R0267 are
  triangle-free with a perfect matching and have 2mn vertices -/
def ComplementRanks : Prop :=
  ComplementProjectiveRankSpectrum ∧ ComplementTracialRankSpectrum ∧
    ComplementTracialRankMonotone ∧ TriangleFreeMatchingRanks ∧ MatchingApproximateRank ∧
    (∀ G, IsTriangleFree G → HasPerfectMatching G → ∀ l : ℕ,
      complementProjectiveRank (strongPower G l) = ((G.n : ℝ) / 2) ^ l ∧
      complementTracialRank (strongPower G l) = ((G.n : ℝ) / 2) ^ l) ∧
    SignConflictGraphMatching ∧ TriangleFreeBounds ∧
    ∀ G H, SubspaceCohomomorphism G H →
      projectiveRatios H ⊆ projectiveRatios G ∧ tracialRatios H ⊆ tracialRatios G

open scoped InnerProductSpace in
def DivergenceLimit : Prop :=
  ∀ (d : ℕ) (T S : Matrix (Fin d) (Fin d) ℂ) (hT : T.PosSemidef),
    T.trace = 1 → ∀ hS : S.PosDef,
    ∃ M : ℝ, Tendsto (fun a : ℝ => expPetzRenyiDivergence a T S) atTop (𝓝 M) ∧
      (∀ i j, 0 < hT.1.eigenvalues i *
          ‖⟪hS.1.eigenvectorBasis j, hT.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 →
        hT.1.eigenvalues i / hS.1.eigenvalues j ≤ M) ∧
      ∃ i j, 0 < hT.1.eigenvalues i *
          ‖⟪hS.1.eigenvectorBasis j, hT.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 ∧
        hT.1.eigenvalues i / hS.1.eigenvalues j = M

/-- R0504 Petz–Rényi graph radii above order two: the exponential Petz–Rényi graph radius is
  nondecreasing in the real order a > 1, is an entanglement-assisted spectral point for a ≥ 2 and
  converges as a → ∞ to such a point, the approximate projective rank of the complement, between its
  tracial and projective ranks. This approximate rank is the least c ≥ 0 such that for every ε > 0
  there are projections P_v of common rank r > 0 on ℂ^d with d/r ≤ c + ε and ‖P_v P_w‖op ≤ ε for
  nonconfusable v,w. The feasible c form the same closed ray with Tr(P_v P_w)/d in place of the
  operator norm. For each density matrix T and positive definite S of the same size the exponential
  Petz–Rényi divergence converges as a → ∞ to the maximum λ/μ over positive eigenvalues of T,S
  respectively with nonorthogonal eigenspaces. The graph radius formed with this limit equals the
  projective rank of the complement -/
def RadiusLimits : Prop :=
  PetzRenyiRadiusSpectrum ∧ ApproximateProjectiveRankLimit ∧ ApproximateProjectiveRankBounds ∧
    PetzRenyiLimitRadiusEq ∧ DivergenceLimit ∧ ∀ G,
      approximateValues G = traceApproximateValues G ∧
      approximateValues G = Set.Ici (complementApproximateProjectiveRank G)

/-- R0505 Growth of Petz–Rényi radii on a magic square graph: take the 3 × 3 magic square with sign
  products +1 except −1 in the last column, joining outcome copies exactly when their contexts
  differ and they agree on every shared cell. Use 63 copies of the +++ first-row outcome, 59 of each
  other first-row outcome, 60 of each remaining row outcome and 61 or 59 of each column outcome
  according as its top sign is + or −. On this 1440-vertex graph the exponential Petz–Rényi graph
  radius ϑ_a satisfies ϑ₂ ≤ 215940/899 < 14172/59 ≤ the tracial rank of the complement. Put B =
  14172/(59+10⁻⁶). For real a > 1, ϑ_a ≥ B(1/8500000)^(2/(a−1)) and ϑ_a ≥ B(1−32/(a−1)), with ϑ_a >
  215940/899 for a ≥ 2429911 and ϑ_a ≥ B(1−10⁻⁶) for a ≥ 32000001. Projections P_v of common rank r
  > 0 on ℂ^d with ‖P_v P_w‖op ≤ 4/8500000² for nonconfusable v,w satisfy d/r ≥ B -/
def PetzSeparation : Prop :=
  ∃ G, IsMagicSquareGraph G ∧ G.n = 1440 ∧ petzRenyiRadius 2 G ≤ 215940 / 899 ∧
    (215940 : ℝ) / 899 < 14172 / 59 ∧ 14172 / 59 ≤ complementTracialRank G ∧
    (∀ a : ℝ, 1 < a →
      (1 - 32 / (a - 1)) * 14172 / (59 + 1 / 1000000) ≤ petzRenyiRadius a G) ∧
    (∀ a : ℝ, 1 < a →
      14172 / (59 + 1 / 1000000) * ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ ≤ petzRenyiRadius a G) ∧
    (∀ (m r : ℕ) (P : Fin G.n → Matrix (Fin m) (Fin m) ℂ), 0 < r →
      (∀ i, IsStarProjection (P i) ∧ (P i).rank = r) →
      (∀ i j, ¬ G.rel i j → ‖toEuclideanCLM (𝕜 := ℂ) (P i * P j)‖ ≤ 4 * (1 / 8500000) ^ 2) →
      14172 / (59 + 1 / 1000000) ≤ (m : ℝ) / r) ∧
    (∀ a : ℝ, 2429911 ≤ a → 215940 / 899 < petzRenyiRadius a G) ∧
    ∀ a : ℝ, 32000001 ≤ a →
      (1 - 1 / 1000000) * 14172 / (59 + 1 / 1000000) ≤ petzRenyiRadius a G ∧
      215940 / 899 < petzRenyiRadius a G

def FittingProductBounds : Prop :=
  (∀ G H (E F : Set ℕ), fittingRate G E * fittingRate H F ≤
    fittingRate (strongProduct G H) (Set.image2 (· + ·) E F)) ∧
  ∀ E : Set ℕ, E.Nonempty →
    (∀ G, (independenceNumber IdempotentCohomomorphism G : ℝ) ≤ fittingRate G E) ∧
    (∀ G, fittingRate G E ≤ fractionalHaemersBound ℂ G) ∧
    ∀ G H, (independenceNumber IdempotentCohomomorphism (strongProduct G H) : ℝ) ≤
      fittingRate G E * fractionalHaemersBound ℂ H

def ZeroExponentRate : Prop :=
  ∀ G, fittingRate G {0} = sSup {x : ℝ | ∃ H : Graph, 0 < H.n ∧
    x = (independenceNumber ClassicalCohomomorphism (strongProduct G H) : ℝ) / haemersBound H}

/-- R0506 Relative Shannon capacity and fitting pencils: write f for the complex fractional Haemers
  number, h for complex minrank and I for idempotent resolutions of R0500 over M_d(ℂ), d ≥ 1. Put
  α_R(G) = max{m | the edgeless m-vertex graph is R-related to G} and c(R,g,G) = sup_{k≥1,C
  nonempty} (α_R(G^k ⊠ C)/g(C))^(1/k). For classical or quantum cohomomorphisms R and a spectral
  point g for R, spectral points for R dominated by g take on each G a compact set of values with
  minimum c(R,g,G). Every classical spectral point dominated by f dominates a quantum spectral
  point. For each G, c(R,g,G) is constant over all relations classical ≤ R ≤ I and real graph
  functions f ≤ g ≤ h. A degeneration (n,m,t) of G has integers n,m ≥ 1, t ≥ 0 and m × n matrices
  U_v,V_v over ℂ[X] satisfying ∑_v U_v V_vᵀ ≡ X^t I_m and U_v V_wᵀ ≡ 0 for every ordered edge vw,
  modulo X^(t+1). Then m/n is at most the common value and for each integer k ≥ 0 there is an
  m^k-vertex C with h(C) ≤ (tk+1)n^k and m^k classical messages on G^k ⊠ C, transferable to H^k ⊠ C
  with maximal entanglement in dimension d^k for every maximally entangled cohomomorphism G → H in
  dimension d. Let b_E(G) be the supremum of 0 and all such m/n with t ∈ E ⊆ ℕ. For nonempty G the
  common value is the limit as k → ∞ taking the supremum over C first, and both the limit and
  supremum over k ≥ 1 of b_E(G^k)^(1/k) for every nonempty E. For all graphs, b_{0}(G) = sup_{C
  nonempty} α(G ⊠ C)/h(C), b_E(G)b_F(H) ≤ b_{E+F}(G ⊠ H) for all E,F ⊆ ℕ, and α_I ≤ b_E ≤ f and
  α_I(G ⊠ H) ≤ b_E(G)f(H) for nonempty E. The unrestricted rate b = b_ℕ is supermultiplicative. For
  nonempty G, b(G) is the minimum of ρ(M)/ρ([x]) over unital complex algebras with a Sylvester
  matrix rank ρ and matrices M indexed by V(G) vanishing on nonconfusable pairs with common diagonal
  entry x of positive rank, even requiring all products of two entries to vanish. It is attained
  over the commutative polynomial algebra on one variable per ordered edge and one diagonal variable
  modulo the square of the variable ideal. It also equals the minimum faithful Sylvester matrix rank
  of a unit-diagonal fitting matrix over a von Neumann regular complex algebra -/
def RelativeCapacityFormula : Prop :=
  RelativeSpectrum ∧ RelativeCapacityBounds ∧
    (∀ G R g, ClassicalCohomomorphism ≤ R → R ≤ IdempotentCohomomorphism →
      fractionalHaemersBound ℂ ≤ g → g ≤ haemersBound →
      relativeCapacity R g G = relativeCapacity ClassicalCohomomorphism haemersBound G) ∧
    (∀ G H, fittingRate G Set.univ * fittingRate H Set.univ ≤
      fittingRate (strongProduct G H) Set.univ) ∧
    (∀ G, (independenceNumber IdempotentCohomomorphism G : ℝ) ≤ fittingRate G Set.univ) ∧
    (∀ G, fittingRate G Set.univ ≤ fractionalHaemersBound ℂ G) ∧
    (∀ G H, (independenceNumber IdempotentCohomomorphism (strongProduct G H) : ℝ) ≤
      fittingRate G Set.univ * fractionalHaemersBound ℂ H) ∧
    FittingProductBounds ∧ ZeroExponentRate ∧ AuxiliaryGraphs ∧
    FittingRankMinimum ∧ RegularFittingRankMinimum ∧ FittingRateLimit ∧
    ∀ G : Graph, 0 < G.n → ∀ E : Set ℕ, E.Nonempty →
      IsLUB {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = fittingRate (strongPower G k) E ^ (k : ℝ)⁻¹}
        (relativeCapacity ClassicalCohomomorphism haemersBound G)

end B0189.Statements

end
