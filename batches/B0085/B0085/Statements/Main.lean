module

public import B0031.Statements.Main
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Topology.Defs.Filter

@[expose] public section

namespace B0085.Statements

open Matrix B0031.Statements
open scoped ComplexOrder Kronecker Topology

noncomputable def fidelity {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (cfc Real.sqrt (cfc Real.sqrt ρ * σ * cfc Real.sqrt ρ)).trace.re

noncomputable def purifiedDistance {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    ℝ :=
  Real.sqrt (1 - (fidelity ρ σ + Real.sqrt ((1 - ρ.trace.re) * (1 - σ.trace.re))) ^ 2)

noncomputable def condMinEntropy {E X : Type} [Fintype E] [DecidableEq E] [Fintype X]
    [DecidableEq X] (M : Matrix (E × X) (E × X) ℂ) : EReal :=
  sSup ((fun l : ℝ => (l : EReal)) '' {l : ℝ | ∃ μ : Matrix E E ℂ, μ.PosSemidef ∧
    μ.trace.re ≤ 1 ∧ (Real.exp (-l) • (μ ⊗ₖ (1 : Matrix X X ℂ)) - M).PosSemidef})

def SmoothingBall {ι : Type} [Fintype ι] [DecidableEq ι] (normalized : Bool) (ε : ℝ)
    (M M' : Matrix ι ι ℂ) : Prop :=
  M'.PosSemidef ∧ (if normalized then M'.trace.re = 1 else M'.trace.re ≤ 1) ∧
    purifiedDistance M M' ≤ ε

noncomputable def smoothMinEntropy {E X : Type} [Fintype E] [DecidableEq E] [Fintype X]
    [DecidableEq X] (normalized : Bool) (ε : ℝ) (M : Matrix (E × X) (E × X) ℂ) : EReal :=
  sSup {h : EReal | ∃ M', SmoothingBall normalized ε M M' ∧ h = condMinEntropy M'}

abbrev Bits (n : ℕ) : Type := Fin n → Fin 2

abbrev BitTriple (n : ℕ) : Type := Bits n × (Bits n × Bits n)

def word {n : ℕ} (a b c d : Bits n) : Fin n → Word := fun i => (a i, b i, c i, d i)

noncomputable def rhoPow (n : ℕ) : Matrix (BitTriple n) (BitTriple n) ℂ :=
  fun x y => ∑ d : Bits n, statePow n (word x.1 x.2.1 x.2.2 d) *
    star (statePow n (word y.1 y.2.1 y.2.2 d))

def marginalAB {n : ℕ} (σ : Matrix (BitTriple n) (BitTriple n) ℂ) :
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  fun x y => ∑ c : Bits n, σ (x.1, (x.2, c)) (y.1, (y.2, c))

def marginalAC {n : ℕ} (σ : Matrix (BitTriple n) (BitTriple n) ℂ) :
    Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  fun x y => ∑ b : Bits n, σ (x.1, (b, x.2)) (y.1, (b, y.2))

abbrev Idx {κ : Type} (d : κ → ℕ) : Type := (i : κ) → Fin (d i)

abbrev IdxIn {κ : Type} (d : κ → ℕ) (S : Finset κ) : Type := (i : {i // i ∈ S}) → Fin (d i.1)

abbrev IdxOut {κ : Type} (d : κ → ℕ) (S : Finset κ) : Type := (i : {i // i ∉ S}) → Fin (d i.1)

def join {κ : Type} [DecidableEq κ] {d : κ → ℕ} (S : Finset κ) (u : IdxIn d S) (v : IdxOut d S) :
    Idx d :=
  fun i => if h : i ∈ S then u ⟨i, h⟩ else v ⟨i, h⟩

def marginalOn {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {E : Type} (S : Finset κ)
    (ρ : Matrix (E × Idx d) (E × Idx d) ℂ) : Matrix (E × IdxIn d S) (E × IdxIn d S) ℂ :=
  fun x y => ∑ v : IdxOut d S, ρ (x.1, join S x.2 v) (y.1, join S y.2 v)

def SimultaneousSmoothing (κ : Type) [Fintype κ] [DecidableEq κ] (F : Finset (Finset κ))
    (normalized : Bool) : Prop :=
  ∃ g L : ℝ → ℝ, Filter.Tendsto g (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (d : κ → ℕ) (dE : ℕ)
      (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
      ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
        purifiedDistance ρ σ ≤ g ε ∧ ∀ S ∈ F,
          smoothMinEntropy normalized ε (marginalOn S ρ) - (L ε : EReal) ≤
            condMinEntropy (marginalOn S σ)

def WeakSimultaneousSmoothing (κ : Type) [Fintype κ] [DecidableEq κ] (F : Finset (Finset κ))
    (normalized : Bool) : Prop :=
  ∃ ε γ L : ℝ, 0 < ε ∧ ε < 1 ∧ γ < 1 ∧ ∀ (d : κ → ℕ) (dE : ℕ)
      (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ), ρ.PosSemidef → ρ.trace.re = 1 →
      ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
        purifiedDistance ρ σ ≤ γ ∧ ∀ S ∈ F,
          smoothMinEntropy normalized ε (marginalOn S ρ) - (L : EReal) ≤
            condMinEntropy (marginalOn S σ)

noncomputable def chainSlack (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => chainSlack ε j + Real.sqrt (2 * Real.sqrt 2 * ε + 2 * chainSlack ε j)

/-- R0189 Two conditional min-entropies with a common conditioning system cannot be smoothed
  together with a loss of at most n/2000 − log 2: with Ω on four qubits A, B, C and D as in R0072, ρ
  its marginal on A, B and C, natural logarithms, F the root fidelity, H_min(X|A) the conditional
  min-entropy and H^ε_min(X|A) the smooth min-entropy for the purified distance, smoothed over
  subnormalized states or, alternatively, over normalized states, let 0 < ε < 1, L real, L′ = L in
  the first and L′ = L + log 2 in the second case, and n ≥ 2·10^6 (log 3)² log(2/ε²) with n ≥
  2000L′; then every subnormalized state σ on A^nB^nC^n with H_min(B|A)_σ ≥ H^ε_min(B|A)_{ρ^{⊗n}} −
  L and H_min(C|A)_σ ≥ H^ε_min(C|A)_{ρ^{⊗n}} − L satisfies F(ρ^{⊗n}, σ) ≤ e^{−n/4000000} -/
def FidelityBoundOfSmoothedEntropies : Prop :=
  ∀ (normalized : Bool) (ε L : ℝ) (n : ℕ), 0 < ε → ε < 1 →
    2000000 * Real.log 3 ^ 2 * Real.log (2 / ε ^ 2) ≤ n →
    2000 * (L + if normalized then Real.log 2 else 0) ≤ n →
    ∀ σ : Matrix (BitTriple n) (BitTriple n) ℂ, σ.PosSemidef → σ.trace.re ≤ 1 →
      smoothMinEntropy normalized ε (marginalAB (rhoPow n)) - (L : EReal) ≤
        condMinEntropy (marginalAB σ) →
      smoothMinEntropy normalized ε (marginalAC (rhoPow n)) - (L : EReal) ≤
        condMinEntropy (marginalAC σ) →
      fidelity (rhoPow n) σ ≤ Real.exp (-(n : ℝ) / 4000000)

/-- R0190 Conditional min-entropies of nested subsystems with a common conditioning system can be
  smoothed together with an explicit loss: with natural logarithms, P the purified distance and
  H_min the conditional min-entropy, let ρ be a state on E ⊗ ⨂_{i∈κ} A_i with κ finite,
  S_1 ⊇ … ⊇ S_k subsets of κ, ε ≥ 0, and for each j let ρ_j be a subnormalized state on E A_{S_j}
  with P(ρ_{EA_{S_j}}, ρ_j) ≤ ε, μ_j a subnormalized state on E and h_j real with ρ_j ≤ e^{−h_j}
  μ_j ⊗ 1; with e_0 = 0 and e_{j+1} = e_j + (2√2 ε + 2e_j)^{1/2}, if e_k < 1 there is a state σ with
  P(ρ, σ) ≤ (2e_k − e_k²)^{1/2} and H_min(A_{S_j}|E)_σ ≥ h_j − log k + 2 log(1 − e_k) for every j -/
def ChainSmoothing : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (dE k : ℕ) (S : Fin k → Finset κ)
    (ε : ℝ) (ρ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ)
    (ρ' : (j : Fin k) → Matrix (Fin dE × IdxIn d (S j)) (Fin dE × IdxIn d (S j)) ℂ)
    (μ : Fin k → Matrix (Fin dE) (Fin dE) ℂ) (h : Fin k → ℝ),
    Antitone S → 0 ≤ ε → ρ.PosSemidef → ρ.trace.re = 1 →
    (∀ j, (ρ' j).PosSemidef ∧ (ρ' j).trace.re ≤ 1 ∧
      purifiedDistance (marginalOn (S j) ρ) (ρ' j) ≤ ε) →
    (∀ j, (μ j).PosSemidef ∧ (μ j).trace.re ≤ 1 ∧
      (Real.exp (-(h j)) • (μ j ⊗ₖ (1 : Matrix (IdxIn d (S j)) (IdxIn d (S j)) ℂ)) -
        ρ' j).PosSemidef) →
    chainSlack ε k < 1 →
    ∃ σ : Matrix (Fin dE × Idx d) (Fin dE × Idx d) ℂ, σ.PosSemidef ∧ σ.trace.re = 1 ∧
      purifiedDistance ρ σ ≤ Real.sqrt (2 * chainSlack ε k - chainSlack ε k ^ 2) ∧
      ∀ j, ((h j - Real.log k + 2 * Real.log (1 - chainSlack ε k) : ℝ) : EReal) ≤
        condMinEntropy (marginalOn (S j) σ)

/-- R0191 Simultaneous smoothing of conditional min-entropies with a common conditioning system
  holds exactly for chains of subsets: with P the purified distance and H_min, H^ε_min and the two
  smoothing conventions as in R0189, for either convention, a finite set κ and a finite family 𝓕
  of subsets of κ, the following are equivalent: (i) 𝓕 is a chain under inclusion; (ii) there are
  functions g and L with g(ε) → 0 as ε → 0⁺ such that for every ε in (0, 1) every state ρ on
  E ⊗ ⨂_{i∈κ} A_i of finite dimensions has a state σ with P(ρ, σ) ≤ g(ε) and H_min(A_S|E)_σ ≥
  H^ε_min(A_S|E)_ρ − L(ε) for all S in 𝓕; (iii) for some ε in (0, 1), γ < 1 and real L every
  such ρ has a state σ with P(ρ, σ) ≤ γ and these inequalities with L in place of L(ε) -/
def ChainClassification : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (F : Finset (Finset κ)) (normalized : Bool),
    (IsChain (· ⊆ ·) (F : Set (Finset κ)) ↔ SimultaneousSmoothing κ F normalized) ∧
      (IsChain (· ⊆ ·) (F : Set (Finset κ)) ↔ WeakSimultaneousSmoothing κ F normalized)

end B0085.Statements
