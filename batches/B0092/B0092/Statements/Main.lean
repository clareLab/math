module

public import B0034.Statements.Main
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace B0092.Statements

open Finset Matrix B0034.Statements

universe u v

def IsSofic (G : Type*) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (m : ℕ) (σ : G → Equiv.Perm (Fin m)), 0 < m ∧ σ 1 = 1 ∧
    (∀ g ∈ F, ∀ h ∈ F,
      ((Finset.univ.filter fun x => σ (g * h) x ≠ σ g (σ h x)).card : ℝ) ≤ ε * m) ∧
    ∀ g ∈ F, g ≠ 1 → ((Finset.univ.filter fun x => σ g x = x).card : ℝ) ≤ ε * m

noncomputable def hsNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt ((∑ i, ∑ j, X i j ^ 2) / n)

noncomputable def hsNormC {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt ((∑ i, ∑ j, ‖X i j‖ ^ 2) / n)

def IsHyperlinear (G : Type*) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Matrix (Fin n) (Fin n) ℂ),
    0 < n ∧ (∀ g, θ g ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧ θ 1 = 1 ∧
    (∀ g ∈ F, ∀ h ∈ F, hsNormC (θ (g * h) - θ g * θ h) ≤ ε) ∧
    ∀ g ∈ F, g ≠ 1 → Real.sqrt 2 - ε ≤ hsNormC (θ g - 1)

def latticePreimage {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : AddSubgroup (Fin n → ℤ) :=
  ((Int.castAddHom ℚ).compLeft (Fin n)).range.comap
    ((Matrix.mulVecLin A).toAddMonoidHom.comp ((Int.castAddHom ℚ).compLeft (Fin n)))

/-- R0212 Over a number field, square matrices have nearly full rank and nearly minimal graph height
  exactly when they are close in graph height to monomial matrices with roots of unity as nonzero
  entries: for every number field K and every ε > 0 there is δ > 0 such that for every n and every
  n × n matrix A over K of rank r, with h(A) the graph height of R0078 and Θ(A) = (n − r) + h(A) −
  (r/2)·log 2, we have Θ(A) ≥ 0; if Θ(A) ≤ δn, then there is a monomial n × n matrix P over K whose
  nonzero entries are roots of unity with h(A − P) ≤ εn and rank(A − P) ≤ 2εn/log 2; and every
  monomial n × n matrix P over K whose nonzero entries are roots of unity with h(A − P) ≤ δn has
  Θ(A) ≤ εn -/
def NearMinimalHeight : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      0 ≤ ((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) ∧
      (((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) ≤ δ * n →
        ∃ P : Matrix (Fin n) (Fin n) K, IsMonomial P ∧
          (∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) ∧
          graphHeight (A - P) ≤ ε * n ∧ ((A - P).rank : ℝ) ≤ 2 * ε * n / Real.log 2) ∧
      ∀ P : Matrix (Fin n) (Fin n) K, IsMonomial P →
        (∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) →
        graphHeight (A - P) ≤ δ * n →
          ((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) ≤ ε * n

/-- R0213 A group is sofic exactly when it has rank-metric matrix models with few nonzero minors,
  and exactly when it has such models over number fields with nearly minimal graph height: for every
  group G, with m(A) the number of nonzero minors of a matrix A as in R0077 and h(A) its graph
  height as in R0078, the following are equivalent: (1) G is sofic; (2) for every field k, every
  finite F ⊆ G and every ε > 0 there are n ≥ 1 and a map g ↦ A_g from G to the n × n matrices over
  k with A_1 = I, rank(A_(gh) − A_g A_h) ≤ εn for all g, h ∈ F, rank(A_g − I) ≥ n/4 for every g ≠
  1 in F and log₂ m(A_g) ≤ (1 + ε)n for every g ∈ F; (3) there are real numbers c_g > 0 (g ≠ 1) such
  that for every finite F ⊆ G and every ε > 0 there are a field k, n ≥ 1 and a map g ↦ A_g from G
  to the n × n matrices over k with A_1 = I, rank(A_(gh) − A_g A_h) ≤ εn for all g, h ∈ F, rank(A_g
  − I) ≥ c_g·n for every g ≠ 1 in F and log₂ m(A_g) ≤ (1 + ε)n for every g ∈ F; (4) for every number
  field K, every finite F ⊆ G and every ε > 0 there are n ≥ 1 and a map g ↦ A_g from G to the n × n
  matrices over K with A_1 = I, rank(A_(gh) − A_g A_h) ≤ εn for all g, h ∈ F, rank(A_g − I) ≥ n/4
  for every g ≠ 1 in F and h(A_g) = (n/2)·log 2 for every g ∈ G; (5) there are real numbers c_g > 0
  (g ≠ 1) such that for every finite F ⊆ G and every ε > 0 there are a number field K, n ≥ 1 and a
  map g ↦ A_g from G to the n × n matrices over K with A_1 = I, rank(A_(gh) − A_g A_h) ≤ εn for all
  g, h ∈ F, rank(A_g − I) ≥ c_g·n for every g ≠ 1 in F and h(A_g) ≤ ((log 2)/2 + ε)n for every g ∈
  F -/
def SoficRankModels : Prop :=
  ∀ (G : Type u) [Group G],
    (IsSofic G ↔ ∀ (k : Type v) [Field k] (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) k), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g ∈ F, Real.logb 2 (minorCount (A g)) ≤ (1 + ε) * n) ∧
    (IsSofic G ↔ ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (k : Type v) (_ : Field k) (n : ℕ) (A : G → Matrix (Fin n) (Fin n) k), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → c g * n ≤ (A g - 1).rank) ∧
        ∀ g ∈ F, Real.logb 2 (minorCount (A g)) ≤ (1 + ε) * n) ∧
    (IsSofic G ↔ ∀ (K : Type v) [Field K] [NumberField K] (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) K), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → (n : ℝ) / 4 ≤ (A g - 1).rank) ∧
        ∀ g, graphHeight (A g) = n / 2 * Real.log 2) ∧
    (IsSofic G ↔ ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (K : Type v) (_ : Field K) (_ : NumberField K) (n : ℕ)
        (A : G → Matrix (Fin n) (Fin n) K), 0 < n ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, ((A (g * h) - A g * A h).rank : ℝ) ≤ ε * n) ∧
        (∀ g ∈ F, g ≠ 1 → c g * n ≤ (A g - 1).rank) ∧
        ∀ g ∈ F, graphHeight (A g) ≤ (Real.log 2 / 2 + ε) * n)

/-- R0214 Rational orthogonal matrices mapping a sublattice of small index of ℤ^n into ℤ^n are close
  to signed permutation matrices: for every n ≥ 1 and every n × n orthogonal matrix A with rational
  entries, with ι(A) the index in ℤ^n of the subgroup of the x ∈ ℤ^n with Ax ∈ ℤ^n and ‖·‖₂ the
  normalised Hilbert–Schmidt norm, there is an n × n signed permutation matrix P with ‖A − P‖₂² ≤
  128π²·(log ι(A)/(2n))^(1/4) -/
def OrthogonalNearSignedPerm : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), 0 < n → A ∈ Matrix.orthogonalGroup (Fin n) ℚ →
    ∃ P : Matrix (Fin n) (Fin n) ℤ, IsMonomial P ∧ (∀ i j, P i j = 0 ∨ P i j = 1 ∨ P i j = -1) ∧
      hsNorm (A.map ((↑) : ℚ → ℝ) - P.map ((↑) : ℤ → ℝ)) ^ 2 ≤
        128 * Real.pi ^ 2 *
          (Real.log ((latticePreimage A).index : ℝ) / (2 * n)) ^ ((1 : ℝ) / 4)

/-- R0215 A group is sofic exactly when it has models by rational orthogonal matrices mapping a
  sublattice of subexponential index of ℤ^n into ℤ^n, while every hyperlinear group has models by
  rational orthogonal matrices: for every group G, with ‖·‖₂ the normalised Hilbert–Schmidt norm and
  ι as in R0214, the following are equivalent: (1) G is sofic; (2) for every finite F ⊆ G and every
  ε > 0 there are n ≥ 1 and a map g ↦ A_g from G to the n × n orthogonal matrices with rational
  entries with A_1 = I, ‖A_(gh) − A_g A_h‖₂ ≤ ε for all g, h ∈ F, ‖A_g − I‖₂ ≥ 1 for every g ≠ 1 in
  F and ι(A_g) = 1 for every g ∈ G; (3) there are real numbers c_g > 0 (g ≠ 1) such that for every
  finite F ⊆ G and every ε > 0 there are n ≥ 1 and a map g ↦ A_g from G to the n × n orthogonal
  matrices with rational entries with ‖A_(gh) − A_g A_h‖₂ ≤ ε for all g, h ∈ F, ‖A_g − I‖₂ ≥ c_g for
  every g ≠ 1 in F and log ι(A_g) ≤ εn for every g ∈ F; and if G is hyperlinear, then for every
  finite F ⊆ G and every ε > 0 there are n ≥ 1 and a map g ↦ A_g from G to the n × n orthogonal
  matrices with rational entries with A_1 = I, ‖A_(gh) − A_g A_h‖₂ ≤ ε for all g, h ∈ F and ‖A_g −
  I‖₂ ≥ √2 − ε for every g ≠ 1 in F -/
def SoficRationalOrthogonal : Prop :=
  ∀ (G : Type u) [Group G],
    (IsSofic G ↔ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
        (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
        (∀ g ∈ F, g ≠ 1 → 1 ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ))) ∧
        ∀ g, (latticePreimage (A g)).index = 1) ∧
    (IsSofic G ↔ ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
        (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧
        (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
        (∀ g ∈ F, g ≠ 1 → c g ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ))) ∧
        ∀ g ∈ F, Real.log ((latticePreimage (A g)).index : ℝ) ≤ ε * n) ∧
    (IsHyperlinear G → ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
        (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
        ∀ g ∈ F, g ≠ 1 → Real.sqrt 2 - ε ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ)))

end B0092.Statements
