module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0165

open Finset Real Filter Topology

def IsLaw {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) : Prop := (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1

open Classical in
noncomputable def law {Ω S : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) (s : S) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => f ω = s), μ ω

open Classical in
noncomputable def entropy {Ω S : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) : ℝ :=
  ∑ s ∈ univ.image f, negMulLog (law μ f s)

noncomputable def condEntropy {Ω S T : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) :
    ℝ :=
  entropy μ (fun ω => (f ω, g ω)) - entropy μ g

noncomputable def mutualInfo {Ω S T : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S) (g : Ω → T) :
    ℝ :=
  entropy μ f + entropy μ g - entropy μ (fun ω => (f ω, g ω))

noncomputable def condMutualInfo {Ω S T W : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → S)
    (g : Ω → T) (h : Ω → W) : ℝ :=
  entropy μ (fun ω => (f ω, h ω)) + entropy μ (fun ω => (g ω, h ω)) - entropy μ h -
    entropy μ (fun ω => (f ω, g ω, h ω))

noncomputable def ingletonDeficit {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] (μ : Ω → ℝ)
    (X : Ω → S₁) (Y : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) : ℝ :=
  mutualInfo μ X Y - condMutualInfo μ X Y A - condMutualInfo μ X Y B - mutualInfo μ A B

noncomputable def shapeValue {Ω S T W : Type} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → S) (Y : Ω → T)
    (Z : Ω → W) (α β : ℝ) : ℝ :=
  α * condEntropy μ X Z + β * condEntropy μ Y Z - condMutualInfo μ X Y Z

noncomputable def minimalShape {Ω S T : Type} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → S) (Y : Ω → T)
    (α β : ℝ) : ℝ :=
  max (α * entropy μ X + β * entropy μ Y - mutualInfo μ X Y)
    (max (α * condEntropy μ X Y) (β * condEntropy μ Y X))

open Classical in
def IsBiregular {L R : Type} [Fintype L] [Fintype R] (E : L → R → Prop) (d₁ d₂ : ℕ) : Prop :=
  (∀ x, (univ.filter (E x)).card = d₁) ∧ ∀ y, (univ.filter (fun x => E x y)).card = d₂

open Classical in
noncomputable def edgeCount {L R : Type} [Fintype L] [Fintype R] (E : L → R → Prop) : ℕ :=
  (univ.filter (fun p : L × R => E p.1 p.2)).card

open Classical in
def IsUniformEdge {Ω L R : Type} [Fintype Ω] [Fintype L] [Fintype R] (E : L → R → Prop)
    (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) : Prop :=
  ∀ x y, law μ (fun ω => (X ω, Y ω)) (x, y) = if E x y then 1 / (edgeCount E : ℝ) else 0

open Classical in
noncomputable def biadjacency {L R : Type} (E : L → R → Prop) : Matrix L R ℝ :=
  fun x y => if E x y then 1 else 0

open Classical in
noncomputable def singularValue {L R : Type} [Fintype L] [Fintype R] (E : L → R → Prop)
    (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin (biadjacency E).transpose).singularValues i

def linePoint {K : Type} [Field K] (l : Option K × K) (t : K) : K × K :=
  match l.1 with
  | none => (l.2, t)
  | some a => (t, a * t + l.2)

abbrev IsBinaryForm {K : Type} [Field K] (φ : K → ZMod 2) : Prop :=
  (∀ a b, φ (a + b) = φ a + φ b) ∧ φ ≠ 0

abbrev LineHyperplane (K : Type) [Field K] : Type :=
  (Option K × K) × {φ : K → ZMod 2 // IsBinaryForm φ} × ZMod 2

def lineIncidence {K : Type} [Field K] (p : K × K) (r : LineHyperplane K) : Prop :=
  ∃ t, linePoint r.1 t = p ∧ r.2.1.1 t = r.2.2

/-- R0409 Spectral Ingleton inequality with constant error: for every finite biregular bipartite
  graph whose biadjacency matrix has singular values λ₁ ≥ λ₂ ≥ ⋯ (counted with multiplicity and
  padded with zeros), every uniformly random edge (X, Y) and all finite random variables A, B
  jointly distributed with (X, Y), with natural logarithms,
  I(X;Y) − I(X;Y|A) − I(X;Y|B) − I(A;B) ≤ log(max{1, λ₂²/λ₁}) + 64 -/
def SpectralIngletonConstantError : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] (E : L → R → Prop) (d₁ d₂ : ℕ), IsBiregular E d₁ d₂ →
    ∀ {Ω S T : Type} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (A : Ω → S) (B : Ω → T),
      IsLaw μ → IsUniformEdge E μ X Y →
        ingletonDeficit μ X Y A B ≤ log (max 1 (singularValue E 1 ^ 2 / singularValue E 0)) + 64

/-- R0410 Failure of the spectral Ingleton bound with the larger degree: use natural logarithms and
  let λ₁ ≥ λ₂ be the two largest singular values of each biadjacency matrix, counted with
  multiplicity. As k → ∞ through positive integers, (4^k − 3^k)/(4^k − 1) → 1. For every integer
  k ≥ 1 there are a finite biregular bipartite graph with degrees d₁, d₂ and
  λ₂²/max(d₁, d₂) = (4^k − 3^k)/(4^k − 1), a uniformly random edge (X, Y) and finite random
  variables A, B jointly distributed with (X, Y) such that I(X;Y|A) = I(X;Y|B) = 0,
  I(X;Y) = k log(4/3), I(X;Y) − I(A;B) ≥ k log(4/3) + log ∏_{i=1}^{k} (1 − 2^{−i})/(1 − 2^{−(k+i)})
  and H(X,Y,A,B) ≤ 9k² log 2. For every ε > 0 and all reals C, D there are a finite biregular
  bipartite graph with degrees d₁, d₂, a uniformly random edge (X, Y) and finite random variables
  A, B jointly distributed with (X, Y) such that I(X;Y) ≥ ε and
  I(X;Y) − I(X;Y|A) − I(X;Y|B) − I(A;B) > log(λ₂²/max(d₁, d₂)) + C log H(X,Y,A,B) + D -/
def LargerDegreeIngletonFails : Prop :=
  Tendsto (fun k : ℕ => ((4 : ℝ) ^ k - 3 ^ k) / (4 ^ k - 1)) atTop (𝓝 1) ∧
  (∀ k : ℕ, 1 ≤ k → ∃ (L R Ω S T : Type) (_ : Fintype L) (_ : Fintype R) (_ : Fintype Ω)
    (E : L → R → Prop) (d₁ d₂ : ℕ) (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (A : Ω → S)
    (B : Ω → T),
      IsBiregular E d₁ d₂ ∧ IsLaw μ ∧ IsUniformEdge E μ X Y ∧
      singularValue E 1 ^ 2 / max d₁ d₂ = ((4 : ℝ) ^ k - 3 ^ k) / (4 ^ k - 1) ∧
      condMutualInfo μ X Y A = 0 ∧ condMutualInfo μ X Y B = 0 ∧
      mutualInfo μ X Y = k * log (4 / 3) ∧
      k * log (4 / 3) +
          log (∏ i ∈ range k, (1 - (1 / 2 : ℝ) ^ (i + 1)) / (1 - (1 / 2) ^ (k + i + 1))) ≤
        mutualInfo μ X Y - mutualInfo μ A B ∧
      entropy μ (fun ω => (X ω, Y ω, A ω, B ω)) ≤ 9 * k ^ 2 * log 2) ∧
  ∀ ε C D : ℝ, 0 < ε → ∃ (L R Ω S T : Type) (_ : Fintype L) (_ : Fintype R) (_ : Fintype Ω)
    (E : L → R → Prop) (d₁ d₂ : ℕ) (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (A : Ω → S)
    (B : Ω → T),
      IsBiregular E d₁ d₂ ∧ IsLaw μ ∧ IsUniformEdge E μ X Y ∧ ε ≤ mutualInfo μ X Y ∧
      log (singularValue E 1 ^ 2 / max d₁ d₂) +
          C * log (entropy μ (fun ω => (X ω, Y ω, A ω, B ω))) + D < ingletonDeficit μ X Y A B

/-- R0411 Spectral entanglement bound with constant error: for every finite biregular bipartite
  graph whose biadjacency matrix has singular values λ₁ ≥ λ₂ ≥ ⋯ (counted with multiplicity and
  padded with zeros), every uniformly random edge (X, Y) and every finite random variable W jointly
  distributed with (X, Y), with natural logarithms,
  I(X;Y|W) + I(W;X|Y) + I(W;Y|X) ≥ −3 log(e^{−I(X;Y)/3} + (λ₂/λ₁)^{2/3}), and, if λ₂ > 0,
  I(X;Y|W) + I(W;X|Y) + I(W;Y|X) ≥ min{I(X;Y), 2 log(λ₁/λ₂)} − 3 log 2 -/
def SpectralEntanglementBound : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] (E : L → R → Prop) (d₁ d₂ : ℕ), IsBiregular E d₁ d₂ →
    ∀ {Ω S : Type} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (W : Ω → S),
      IsLaw μ → IsUniformEdge E μ X Y →
        -3 * log (exp (-mutualInfo μ X Y / 3) +
            (singularValue E 1 / singularValue E 0) ^ (2 / 3 : ℝ)) ≤
          condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X ∧
        (0 < singularValue E 1 →
          min (mutualInfo μ X Y) (2 * log (singularValue E 0 / singularValue E 1)) - 3 * log 2 ≤
            condMutualInfo μ X Y W + condMutualInfo μ W X Y + condMutualInfo μ W Y X)

/-- R0412 Extension shape of an unbalanced expander above the minimal shape: for every finite
  field K of characteristic 2 with Q = |K| ≥ 4, the incidence graph between the points of K² and
  the affine 𝔽₂-hyperplanes of its affine K-lines is biregular with degrees Q² − 1 and Q/2, its
  biadjacency matrix has second singular value λ₂ (counted with multiplicity) with
  λ₂² = Q² − Q/2 ≤ Q² − 1, and every uniformly random edge (X, Y) satisfies, with natural
  logarithms and W the K-line containing Y, I(X;Y) = log(2Q), H(X,Y) = log(Q²(Q² − 1)) and
  (2/5)H(X|W) + (1/5)H(Y|W) − I(X;Y|W) =
  max{(2/5)H(X) + (1/5)H(Y) − I(X;Y), (2/5)H(X|Y), (1/5)H(Y|X)} + (1/5) log(Q²/(16(Q + 1)));
  and for all reals C, D some such field K and uniformly random edge (X, Y) have
  (2/5)H(X|W) + (1/5)H(Y|W) − I(X;Y|W) greater than that maximum plus C log H(X,Y) + D -/
def UnbalancedExpanderShapeGap : Prop :=
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2], 4 ≤ Fintype.card K →
    let q : ℝ := Fintype.card K
    IsBiregular (lineIncidence (K := K)) (Fintype.card K ^ 2 - 1) (Fintype.card K / 2) ∧
    singularValue (lineIncidence (K := K)) 1 ^ 2 = q ^ 2 - q / 2 ∧
    singularValue (lineIncidence (K := K)) 1 ^ 2 ≤ q ^ 2 - 1 ∧
    ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → K × K) (Y : Ω → LineHyperplane K),
      IsLaw μ → IsUniformEdge lineIncidence μ X Y →
        mutualInfo μ X Y = log (2 * q) ∧
        entropy μ (fun ω => (X ω, Y ω)) = log (q ^ 2 * (q ^ 2 - 1)) ∧
        shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5) =
          minimalShape μ X Y (2 / 5) (1 / 5) + log (q ^ 2 / (16 * (q + 1))) / 5) ∧
  ∀ C D : ℝ, ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : CharP K 2),
    4 ≤ Fintype.card K ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (X : Ω → K × K) (Y : Ω → LineHyperplane K),
      IsLaw μ ∧ IsUniformEdge lineIncidence μ X Y ∧
        minimalShape μ X Y (2 / 5) (1 / 5) + C * log (entropy μ (fun ω => (X ω, Y ω))) + D <
          shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5)

end B0165
