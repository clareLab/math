module

public import B0118.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace B0167

open Finset Real Matrix
open B0118 (IsWeight)

def IsConnectedWeight {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (SimpleGraph.fromRel fun i j => w i j ≠ 0).Connected

noncomputable def edgeEnergy {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, if x < y then w x y * (g x - g y) ^ 2 else 0

noncomputable def ent {Ω : Type} [Fintype Ω] (p h : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * (h ω * log (h ω)) - (∑ ω, p ω * h ω) * log (∑ ω, p ω * h ω)

noncomputable def logSobolevConstant {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (E : (Ω → ℝ) → ℝ) : ℝ :=
  sInf ((fun f => E f / ent p (fun ω => f ω ^ 2)) '' {f | 0 < ent p (fun ω => f ω ^ 2)})

def colourings {n s : ℕ} (k : Fin s → ℕ) : Finset (Fin n → Fin s) :=
  univ.filter fun σ => ∀ a, (univ.filter fun x => σ x = a).card = k a

noncomputable def fieldLaw {n s : ℕ} (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ)
    (σ : Fin n → Fin s) : ℝ :=
  if σ ∈ colourings k then (∏ x, A x (σ x)) / ∑ τ ∈ colourings k, ∏ x, A x (τ x) else 0

noncomputable def fieldDirichletForm {n s : ℕ} (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ)
    (w : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → Fin s) → ℝ) : ℝ :=
  ∑ x, ∑ y, if x < y then w x y *
    ((∑ σ, fieldLaw k A σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 / (A x (σ x) * A y (σ y))) / 2)
    else 0

noncomputable def exchangeConstant {n s : ℕ} (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ)
    (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  logSobolevConstant (fieldLaw k A) (fieldDirichletForm k A w)

noncomputable def interchangeConstant {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  exchangeConstant (fun _ : Fin n => 1) (fun _ _ => 1) w

noncomputable def oneParticleConstant {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  logSobolevConstant (fun _ : Fin n => (n : ℝ)⁻¹) (fun g => edgeEnergy w g / n)

noncomputable def dirichletEigenvalue {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    (U : Finset (Fin n)) : ℝ :=
  sInf ((fun g => edgeEnergy w g / ∑ x, g x ^ 2) '' {g | g ≠ 0 ∧ ∀ x ∉ U, g x = 0})

noncomputable def truncatedProfile {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : ℝ :=
  sSup ((fun U : Finset (Fin n) =>
      log ((n : ℝ) / max (m : ℝ) (U.card : ℝ)) / dirichletEigenvalue w U) ''
    {U | 1 ≤ U.card ∧ 2 * U.card ≤ n})

noncomputable def minCount {s : ℕ} (k : Fin s → ℕ) : ℕ := ⨅ a, k a

noncomputable def relEntropy {Ω : Type} [Fintype Ω] (ν μ : Ω → ℝ) : ℝ :=
  ∑ ω, ν ω * log (ν ω / μ ω)

def IsLaw {Ω : Type} [Fintype Ω] (ν : Ω → ℝ) : Prop := (∀ ω, 0 ≤ ν ω) ∧ ∑ ω, ν ω = 1

noncomputable def siteMarginal {n s : ℕ} (ν : (Fin n → Fin s) → ℝ) (x : Fin n) (a : Fin s) : ℝ :=
  ∑ σ, if σ x = a then ν σ else 0

noncomputable def permanentLaw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  (∏ i, A i (σ i)) / ∑ τ : Equiv.Perm (Fin n), ∏ i, A i (τ i)

noncomputable def rowMarginal {n : ℕ} (ν : Equiv.Perm (Fin n) → ℝ) (i j : Fin n) : ℝ :=
  ∑ σ, if σ i = j then ν σ else 0

noncomputable def condLaw {Ω : Type} [Fintype Ω] [DecidableEq Ω] (μ : Ω → ℝ) (E : Finset Ω)
    (ω : Ω) : ℝ :=
  if ω ∈ E then μ ω / ∑ ω' ∈ E, μ ω' else 0

noncomputable def spectralGap {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun F : ι → ℝ => (F ⬝ᵥ M *ᵥ F) / (F ⬝ᵥ F)) '' {F | F ≠ 0 ∧ ∑ i, F i = 0})

noncomputable def hyperedgeWalk {n : ℕ} (w : Finset (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ B, w B • (1 - Matrix.of fun i j =>
    if i ∈ B ∧ j ∈ B then ((B.card : ℝ))⁻¹ else if i = j then 1 else 0)

noncomputable def hyperedgeShuffle {n : ℕ} (w : Finset (Fin n) → ℝ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ :=
  ∑ B, w B • (1 - Matrix.of fun σ τ =>
    if ∀ x ∉ B, (σ⁻¹ * τ) x = x then ((B.card.factorial : ℝ))⁻¹ else 0)

namespace Statements

/-- R0417 Log-Sobolev constants of interchange and one random walk: for all n ≥ 2 and symmetric
  nonnegative rates w_xy (1 ≤ x, y ≤ n) with zero diagonal and connected support, the log-Sobolev
  constants ρ_IP of the interchange process and ρ₁ of one random walk with these rates, each given
  by inf_{Ent(f²) > 0} E(f, f)/Ent(f²) under the uniform law, satisfy 10⁻²¹ρ₁ ≤ ρ_IP ≤ ρ₁ -/
def InterchangeVersusOneParticle : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ w : Matrix (Fin n) (Fin n) ℝ, IsWeight w → IsConnectedWeight w →
    (10 : ℝ) ^ (-21 : ℤ) * oneParticleConstant w ≤ interchangeConstant w ∧
      interchangeConstant w ≤ oneParticleConstant w

/-- R0418 Log-Sobolev constants of exchange chains in bounded fields: for all K ≥ 1, s ≥ 2 and
  colour counts k₁, …, k_s ≥ 1 with Σ k_a = n, symmetric nonnegative rates w_xy (1 ≤ x, y ≤ n) with
  zero diagonal and connected support and every field A : [n] × [s] → [1, K], the chain on the
  colourings σ of [n] with these counts that exchanges the colours at x and y at rate
  w_xy/(A_{x,σ(x)} A_{y,σ(y)}), reversible for μ(σ) ∝ Π_x A_{x,σ(x)}, has log-Sobolev constant ρ =
  inf_{Ent_μ(f²) > 0} E(f, f)/Ent_μ(f²) with R/max(98304K⁴, 16384K¹²) ≤ 1/ρ ≤ 10²¹ · 511200^⌈256K⁶
  log K⌉ · R, where R is the maximum over 1 ≤ |U| ≤ n/2 of log(n/max(min_a k_a, |U|))/λ(U) and λ(U)
  is the least eigenvalue of the principal submatrix on U of the Laplacian of w; for K = 1 this is
  the multi-colour exclusion process -/
def BoundedFieldTruncatedProfile : Prop :=
  ∀ (K : ℝ), 1 ≤ K → ∀ (n s : ℕ) (k : Fin s → ℕ), 2 ≤ s → (∀ a, 1 ≤ k a) → ∑ a, k a = n →
    ∀ w : Matrix (Fin n) (Fin n) ℝ, IsWeight w → IsConnectedWeight w →
    ∀ A : Fin n → Fin s → ℝ, (∀ x a, 1 ≤ A x a ∧ A x a ≤ K) →
      truncatedProfile w (minCount k) * exchangeConstant k A w ≤
          max (98304 * K ^ 4) (16384 * K ^ 12) ∧
        1 ≤ 10 ^ 21 * (511200 : ℝ) ^ ⌈256 * K ^ 6 * log K⌉₊ *
          truncatedProfile w (minCount k) * exchangeConstant k A w

/-- R0419 Marginal relative entropy for permanent and colouring laws: for every K ≥ 1, with C_K =
  2K² + 16 log K + 4 and ν_x, μ_x the laws of σ(x), (i) for every n × n matrix A with entries in [1,
  K], the law μ(σ) ∝ Π_i A_{i,σ(i)} on the permutations σ of [n] satisfies Σ_i D(ν_i ‖ μ_i) ≤ C_K
  D(ν ‖ μ) for every law ν, and (ii) for all colour counts k : [s] → ℕ, every field A : [n] × [s] →
  [1, K], every set Q ⊆ [n] and every τ : [n] → [s] such that some colouring of [n] with counts k
  agrees with τ on Q, the law μ ∝ Π_x A_{x,σ(x)} on the colourings σ with counts k conditioned on σ
  = τ on Q satisfies Σ_{x ∉ Q} D(ν_x ‖ μ_x) ≤ C_K D(ν ‖ μ) for every law ν carried by the support of
  μ -/
def MarginalEntropyPermanentColouring : Prop :=
  (∀ (K : ℝ), 1 ≤ K → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 1 ≤ A i j ∧ A i j ≤ K) →
    ∀ ν : Equiv.Perm (Fin n) → ℝ, IsLaw ν →
      ∑ i, relEntropy (rowMarginal ν i) (rowMarginal (permanentLaw A) i) ≤
        (2 * K ^ 2 + 16 * log K + 4) * relEntropy ν (permanentLaw A)) ∧
  ∀ (K : ℝ), 1 ≤ K → ∀ (n s : ℕ) (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ),
    (∀ x a, 1 ≤ A x a ∧ A x a ≤ K) → ∀ (Q : Finset (Fin n)) (τ : Fin n → Fin s),
      let E := (colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x
      E.Nonempty → ∀ ν : (Fin n → Fin s) → ℝ, IsLaw ν → (∀ σ ∉ E, ν σ = 0) →
        ∑ x ∈ univ \ Q,
            relEntropy (siteMarginal ν x) (siteMarginal (condLaw (fieldLaw k A) E) x) ≤
          (2 * K ^ 2 + 16 * log K + 4) * relEntropy ν (condLaw (fieldLaw k A) E)

/-- R0420 Spectral gaps of the hypergraph shuffle and its one-particle walk: for every n ≥ 2 and
  nonnegative weights w_B on the subsets B of [n], the spectral gap Γ of the shuffle that at rate
  w_B applies a uniform random permutation to the positions in B and the spectral gap γ of the walk
  that at rate w_B moves a particle in B to a uniform position of B, each the least eigenvalue of
  minus the generator on the orthogonal complement of the constants, satisfy γ/146 ≤ Γ ≤ γ -/
def HypergraphShuffleGap : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ w : Finset (Fin n) → ℝ, (∀ B, 0 ≤ w B) →
    spectralGap (hyperedgeWalk w) / 146 ≤ spectralGap (hyperedgeShuffle w) ∧
      spectralGap (hyperedgeShuffle w) ≤ spectralGap (hyperedgeWalk w)

end Statements

end B0167
