module

public import B0034.Statements.Main
public import B0061.Statements.Main
public import B0062.Statements.Main
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace B0139.Statements

open Finset Matrix Filter Topology

universe u v

noncomputable def frobeniusNormSq {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ a, ∑ b, ‖T a b‖ ^ 2

noncomputable def subspaceDist {N : ℕ} (W Y : Submodule ℂ (Fin N → ℂ)) : ℝ :=
  (Module.finrank ℂ W : ℝ) + Module.finrank ℂ Y - 2 * Module.finrank ℂ ↥(W ⊓ Y)

def IsInvariantSubspace {N h : ℕ} (U : Fin h → Matrix (Fin N) (Fin N) ℂ)
    (Y : Submodule ℂ (Fin N → ℂ)) : Prop :=
  ∀ j, Y.map (Matrix.toLin' (U j)) ≤ Y

noncomputable def entropy {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] (b : ℝ)
    (P : Ω → ℝ) (f : Ω → β) : ℝ :=
  (∑ y, Real.negMulLog (∑ ω ∈ univ.filter (fun ω => f ω = y), P ω)) / Real.log b

noncomputable def condEntropy {Ω β γ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (b : ℝ) (P : Ω → ℝ) (f : Ω → β) (g : Ω → γ) : ℝ :=
  entropy b P (fun ω => (f ω, g ω)) - entropy b P g

def IsProbability {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1

def IsUniformCoupling (q n : ℕ) (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ) : Prop :=
  (∀ ω, 0 ≤ P ω) ∧ (∀ x, ∑ y, P (x, y) = 1 / (q : ℝ) ^ n) ∧
    ∀ y, ∑ x, P (x, y) = 1 / (q : ℝ) ^ n

noncomputable def variationOfInformation {q n : ℕ} (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ)
    (I J : Finset (Fin n)) : ℝ :=
  condEntropy 2 P (fun ω => fun i : I => ω.1 i) (fun ω => fun j : J => ω.2 j) +
    condEntropy 2 P (fun ω => fun j : J => ω.2 j) (fun ω => fun i : I => ω.1 i)

noncomputable def meanMinVariationOfInformation {q n : ℕ}
    (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ) : ℝ :=
  (∑ I : Finset (Fin n), univ.inf' univ_nonempty (fun J => variationOfInformation P I J)) / 2 ^ n

noncomputable def bernoulliWeight {N : ℕ} (s : ℝ) (S : Finset (Fin N)) : ℝ :=
  s ^ S.card * (1 - s) ^ (N - S.card)

noncomputable def meanOutputEntropy (p : ℕ) [NeZero p] {d : ℕ} {𝒴 : Type*} [Fintype 𝒴]
    [DecidableEq 𝒴] (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ) (k : ℕ)
    (s : ℝ) : ℝ :=
  (∑ S : Finset (Fin (d ^ k)), bernoulliWeight s S *
    condEntropy p (fun ω : Fin (d ^ k) → ZMod p × 𝒴 => ∏ x, μ (ω x))
      (fun ω => fun x : S => (B0061.Statements.kronPow A k *ᵥ fun y => (ω y).1) x)
      (fun ω => fun y => (ω y).2)) / (d : ℝ) ^ k

noncomputable def meanConditionalOutputEntropy (p : ℕ) [NeZero p] {d : ℕ} {𝒴 : Type*}
    [Fintype 𝒴] [DecidableEq 𝒴] (A : Matrix (Fin d) (Fin d) (ZMod p)) (μ : ZMod p × 𝒴 → ℝ)
    (k : ℕ) (s : ℝ) : ℝ :=
  (∑ S : Finset (Fin (d ^ k)), bernoulliWeight s S * ∑ x : Fin (d ^ k),
    condEntropy p (fun ω : Fin (d ^ k) → ZMod p × 𝒴 => ∏ x, μ (ω x))
      (fun ω => (B0061.Statements.kronPow A k *ᵥ fun y => (ω y).1) x)
      (fun ω => ((fun y : S.erase x => (B0061.Statements.kronPow A k *ᵥ fun y => (ω y).1) y),
        fun y => (ω y).2))) / (d : ℝ) ^ k

structure BinaryInputSymmetricChannel (𝒴 : Type*) [Fintype 𝒴] where
  W : ZMod 2 → 𝒴 → ℝ
  nonneg : ∀ x y, 0 ≤ W x y
  sum_eq_one : ∀ x, ∑ y, W x y = 1
  ι : Equiv.Perm 𝒴
  involutive : ∀ y, ι (ι y) = y
  symm : ∀ x y, W (x + 1) (ι y) = W x y

noncomputable def mutualInformation {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (C : BinaryInputSymmetricChannel 𝒴) (π : ZMod 2 → ℝ) : ℝ :=
  entropy 2 (fun ω : ZMod 2 × 𝒴 => π ω.1 * C.W ω.1 ω.2) Prod.fst +
    entropy 2 (fun ω : ZMod 2 × 𝒴 => π ω.1 * C.W ω.1 ω.2) Prod.snd -
    entropy 2 (fun ω : ZMod 2 × 𝒴 => π ω.1 * C.W ω.1 ω.2) id

noncomputable def capacity {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (C : BinaryInputSymmetricChannel 𝒴) : ℝ :=
  sSup (Set.range fun π : {π : ZMod 2 → ℝ // IsProbability π} => mutualInformation C π)

noncomputable def bitMAPError {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (C : BinaryInputSymmetricChannel 𝒴) (k : ℕ) (F : Finset (Fin (2 ^ k))) (i : Fin (2 ^ k)) :
    ℝ :=
  ∑ y : Fin (2 ^ k) → 𝒴, min
    (∑ x ∈ univ.filter (fun x : Fin (2 ^ k) → ZMod 2 =>
        (∀ l ∈ F, (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k *ᵥ x) l = 0) ∧
          (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k *ᵥ x) i = 0),
      (∏ l, C.W (x l) (y l)) /
        (univ.filter (fun x : Fin (2 ^ k) → ZMod 2 =>
          ∀ l ∈ F, (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k *ᵥ x) l = 0)).card)
    (∑ x ∈ univ.filter (fun x : Fin (2 ^ k) → ZMod 2 =>
        (∀ l ∈ F, (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k *ᵥ x) l = 0) ∧
          (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k *ᵥ x) i = 1),
      (∏ l, C.W (x l) (y l)) /
        (univ.filter (fun x : Fin (2 ^ k) → ZMod 2 =>
          ∀ l ∈ F, (B0061.Statements.kronPow !![(1 : ZMod 2), 0; 1, 1] k *ᵥ x) l = 0)).card)

def RankModelsNeedManyMinors (G : Type u) [Group G] (S : Set G) : Prop :=
  ∀ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) →
    ∃ (F : Finset G) (η : ℝ), 0 < η ∧ ∀ (k : Type v) [Field k] (n : ℕ) (θ : G → GL (Fin n) k),
      0 < n → θ 1 = 1 →
      (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
        (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤ η * n) →
      (∀ g ∈ F, g ≠ 1 → c g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) →
      ∃ s ∈ S, (1 + η) * n ≤
        Real.logb 2 (B0034.Statements.minorCount (θ s : Matrix (Fin n) (Fin n) k))

open B0062.Statements in
def generatorsV : Set V :=
  Set.range (fun i : Fin 3 =>
      SemidirectProduct.inl (SemidirectProduct.inl (⟨Pi.single i 1, 0, 0⟩ : Heis)) : Fin 3 → V) ∪
    {SemidirectProduct.inl (SemidirectProduct.inl (⟨0, 1, 0⟩ : Heis)),
      SemidirectProduct.inl (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))} ∪
    Set.range (fun i : Fin 4 => (SemidirectProduct.inr (FreeGroup.of i) : V))

open B0062.Statements in
def elementaryGenerators (R : Type*) [Ring R] : Set (EL 4 (MonoidAlgebra R V)) :=
  {g | ∃ (i j : Fin 4) (r : MonoidAlgebra R V), i ≠ j ∧
    (r = 1 ∨ r = -1 ∨ ∃ w ∈ generatorsV, r = MonoidAlgebra.of R V w ∨
      r = -MonoidAlgebra.of R V w ∨ r = MonoidAlgebra.of R V w⁻¹ ∨
      r = -MonoidAlgebra.of R V w⁻¹) ∧
    ((g : GL (Fin 4) (MonoidAlgebra R V)) : Matrix (Fin 4) (Fin 4) (MonoidAlgebra R V)) =
      1 + Matrix.single i j r}

open B0062.Statements in
noncomputable def blockSubstitution (k : Type*) [Field k] {m : ℕ} (σ : V → Equiv.Perm (Fin m))
    (M : Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ V)) : Matrix (Fin (4 * m)) (Fin (4 * m)) k :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.of fun a b : Fin 4 × Fin m =>
    (M a.1 b.1).coeff.sum fun w c => (c : k) * if σ w b.2 = a.2 then 1 else 0)

def IsDoublyStochasticKernel {n : ℕ} (K : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ) : Prop :=
  (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧ ∀ y, ∑ x, K x y = 1

def identityKernel (n : ℕ) : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ :=
  fun x y => if y = x then 1 else 0

def kernelComp {n : ℕ} (K L : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ) :
    (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ :=
  fun x z => ∑ y, L x y * K y z

noncomputable def kernelLaw {n : ℕ} (K : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ) :
    (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ :=
  fun ω => K ω.1 ω.2 / 2 ^ n

def IsKernelCoupling {n : ℕ} (K L : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (C : (Fin n → Fin 2) → (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ) : Prop :=
  (∀ x p, 0 ≤ C x p) ∧ (∀ x y, ∑ y', C x (y, y') = K x y) ∧ ∀ x y', ∑ y, C x (y, y') = L x y'

noncomputable def kernelDistance {n : ℕ} (K L : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ) : ℝ :=
  (⨅ C : {C // IsKernelCoupling K L C},
    entropy 2 (fun ω : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2) => C.1 ω.1 ω.2 / 2 ^ n)
      (fun ω => ω.2.1 + ω.2.2)) / n

/-- R0336 A spectral gap makes commutants of unitary matrices stable in rank: for all natural
  numbers N and h ≥ 1, all unitary N × N complex matrices U_1, …, U_h with commutant C and every κ >
  0 such that every N × N complex matrix T has Z in C with κ·‖T − Z‖² ≤ (1/h)·Σ_j ‖U_jT − TU_j‖²,
  ‖·‖ the Frobenius norm, and with d(W, Y) = dim W + dim Y − 2·dim(W ∩ Y) for subspaces of ℂ^N:
  every subspace W of ℂ^N has a subspace Y invariant under every U_j with d(W, Y) ≤ (2/(κh))·Σ_j
  d(W, U_jW); every N × N complex matrix X has Z in C with rank(X − Z) ≤ (4/(κh))·Σ_j rank(U_jX −
  XU_j); and every subspace W with N·dim(W ∩ Y) ≤ dim W·dim Y for every subspace Y invariant under
  every U_j has κh·dim W·(N − dim W) ≤ N·Σ_j d(W, U_jW) -/
def CommutantRankStability : Prop :=
  ∀ (N h : ℕ) (U : Fin h → Matrix (Fin N) (Fin N) ℂ) (κ : ℝ), 0 < h → 0 < κ →
    (∀ j, U j ∈ Matrix.unitaryGroup (Fin N) ℂ) →
    (∀ T, ∃ Z, (∀ j, U j * Z = Z * U j) ∧
      κ * frobeniusNormSq (T - Z) ≤ (1 / h) * ∑ j, frobeniusNormSq (U j * T - T * U j)) →
    (∀ W, ∃ Y, IsInvariantSubspace U Y ∧
      subspaceDist W Y ≤ 2 / (κ * h) * ∑ j, subspaceDist W (W.map (Matrix.toLin' (U j)))) ∧
    (∀ X, ∃ Z, (∀ j, U j * Z = Z * U j) ∧
      ((X - Z).rank : ℝ) ≤ 4 / (κ * h) * ∑ j, ((U j * X - X * U j).rank : ℝ)) ∧
    ∀ W, (∀ Y, IsInvariantSubspace U Y →
        N * Module.finrank ℂ ↥(W ⊓ Y) ≤ Module.finrank ℂ W * Module.finrank ℂ Y) →
      κ * h * Module.finrank ℂ W * ((N : ℝ) - Module.finrank ℂ W) ≤
        N * ∑ j, subspaceDist W (W.map (Matrix.toLin' (U j)))

/-- R0337 Couplings of two uniform distributions on words are close to a coordinate permutation
  exactly when tables of letter permutations along it predict one word from the other, and on bit
  strings exactly when the coordinatewise sum along it has small entropy: with H the Shannon entropy
  in bits, d(U, V) = H(U | V) + H(V | U) the variation of information and e = 2^(−n)·Σ_I min_J
  d(X_I, Y_J) over subsets I, J of {1, …, n} for a random pair (X, Y) of words of length n: for
  every n and every random pair (X, Y) of bit strings of length n, each of X and Y uniform, with Z^σ
  = (X_i + Y_σ(i))_i mod 2 and h_σ = 2^(−n)·Σ_S H(Y_σ(S) | X_S) for a permutation σ of {1, …, n}:
  h_σ ≤ H(Z^σ) ≤ 12·h_σ and e ≤ 2·H(Z^σ) for every σ, and some permutation π has d(X_I, Y_π(I)) ≤
  312·e for every I ⊆ {1, …, n} and H(Z^π) ≤ 1872·e; and for all n and q ≥ 2 and every random pair
  (X, Y) of words of length n over {1, …, q}, each of X and Y uniform, with L(π, Q) = −Σ_{x,y} P(X =
  x, Y = y)·log₂ Q{τ : τ_i(x_i) = y_π(i) for all i} for a permutation π of {1, …, n} and a
  probability Q on n-tuples τ of permutations of {1, …, q}, e/2 ≤ L(π, Q) for all π and Q such that
  this probability under Q is positive whenever P(X = x, Y = y) > 0, and some π and Q with this
  property have L(π, Q) ≤ 1872·e -/
def UniformCouplingsNearPermutations : Prop :=
  (∀ (n : ℕ) (P : (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ), IsUniformCoupling 2 n P →
      (∀ σ : Equiv.Perm (Fin n),
        let hσ := (∑ S : Finset (Fin n), condEntropy 2 P (fun ω => fun i : S => ω.2 (σ i))
          (fun ω => fun i : S => ω.1 i)) / 2 ^ n
        hσ ≤ entropy 2 P (fun ω i => ω.1 i + ω.2 (σ i)) ∧
          entropy 2 P (fun ω i => ω.1 i + ω.2 (σ i)) ≤ 12 * hσ ∧
          meanMinVariationOfInformation P ≤ 2 * entropy 2 P (fun ω i => ω.1 i + ω.2 (σ i))) ∧
      ∃ π : Equiv.Perm (Fin n),
        (∀ I, variationOfInformation P I (I.map π.toEmbedding) ≤
          312 * meanMinVariationOfInformation P) ∧
        entropy 2 P (fun ω i => ω.1 i + ω.2 (π i)) ≤ 1872 * meanMinVariationOfInformation P) ∧
  (∀ (n q : ℕ) (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ), 2 ≤ q → IsUniformCoupling q n P →
      let matchMass := fun (π : Equiv.Perm (Fin n)) (Q : (Fin n → Equiv.Perm (Fin q)) → ℝ)
        (x y : Fin n → Fin q) => ∑ τ ∈ univ.filter (fun τ => ∀ i, τ i (x i) = y (π i)), Q τ
      let L := fun π Q => ∑ x, ∑ y, P (x, y) * -Real.logb 2 (matchMass π Q x y)
      (∀ π Q, IsProbability Q → (∀ x y, 0 < P (x, y) → 0 < matchMass π Q x y) →
        meanMinVariationOfInformation P / 2 ≤ L π Q) ∧
      ∃ π Q, IsProbability Q ∧ (∀ x y, 0 < P (x, y) → 0 < matchMass π Q x y) ∧
        L π Q ≤ 1872 * meanMinVariationOfInformation P)

/-- R0338 Random sets of outputs of a triangular Kronecker transform of a memoryless source carry
  entropy min(s, H) per symbol in the limit: for every prime p, every invertible d × d matrix A over
  F_p that is not monomial and is upper triangular after a permutation of its rows and a permutation
  of its columns, every finite set 𝒴 and every random pair (X, Y) with X in F_p and Y in 𝒴, let H =
  H_p(X | Y) be the conditional entropy to base p; with N = d^k let (X_x, Y_x), x < N, be
  independent copies of (X, Y), Z = A^⊗k·(X_x)_x with the Kronecker power A^⊗k as in R0129, and for
  s ∈ [0, 1] let E_s be the average over a random subset S of {0, …, N − 1} containing each element
  independently with probability s; then N^(−1)·E_s H_p(Z_S | (Y_x)_x) → min(s, H) as k → ∞,
  uniformly in s ∈ [0, 1], and N^(−1)·Σ_x E_s H_p(Z_x | Z_{S∖{x}}, (Y_y)_y) tends to 1 for 0 ≤ s < H
  and to 0 for H < s ≤ 1 -/
def TriangularKroneckerOutputs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (A : Matrix (Fin d) (Fin d) (ZMod p)) (𝒴 : Type u)
    [Fintype 𝒴] [DecidableEq 𝒴] (μ : ZMod p × 𝒴 → ℝ), IsUnit A →
    ¬ B0034.Statements.IsMonomial A →
    (∃ σ τ : Equiv.Perm (Fin d), (A.submatrix σ τ).BlockTriangular id) → IsProbability μ →
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      |meanOutputEntropy p A μ k s - min s (condEntropy p μ Prod.fst Prod.snd)| ≤ ε) ∧
    (∀ s : ℝ, 0 ≤ s → s < condEntropy p μ Prod.fst Prod.snd →
      Tendsto (fun k => meanConditionalOutputEntropy p A μ k s) atTop (𝓝 1)) ∧
    ∀ s : ℝ, condEntropy p μ Prod.fst Prod.snd < s → s ≤ 1 →
      Tendsto (fun k => meanConditionalOutputEntropy p A μ k s) atTop (𝓝 0)

/-- R0339 Random frozen sets of the binary polar transform give vanishing average bit error
  probability below capacity: for every binary-input memoryless symmetric channel W with finitely
  many outputs (kernels W(· | 0), W(· | 1) and an involution ι of the outputs with W(ι(y) | x + 1) =
  W(y | x)) and capacity C, every s with 1 − C < s < 1 and every ε > 0, with N = 2^k, B the k-th
  Kronecker power of the 2 × 2 matrix with rows (1, 0) and (1, 1) over F_2 and, for F ⊆ {0, …, N −
  1}, the code of all x ∈ F_2^N with (Bx)_i = 0 for every i ∈ F, used with a uniformly random
  codeword over N independent uses of W, and e_i(F) the bit-MAP error probability of (Bx)_i given
  the channel output: the fraction of the sets F of size ⌈sN⌉ whose average of e_i(F) over i ∉ F
  exceeds ε tends to 0 as k → ∞ -/
def RandomFrozenSetsBitError : Prop :=
  ∀ (𝒴 : Type u) [Fintype 𝒴] [DecidableEq 𝒴] (C : BinaryInputSymmetricChannel 𝒴) (s ε : ℝ),
    1 - capacity C < s → s < 1 → 0 < ε →
    Tendsto (fun k : ℕ =>
      ((univ.filter (fun F : Finset (Fin (2 ^ k)) => F.card = ⌈s * 2 ^ k⌉₊ ∧
        ε < (∑ i ∈ Fᶜ, bitMAPError C k F i) / (Fᶜ.card : ℝ))).card : ℝ) /
        ((2 ^ k).choose ⌈s * 2 ^ k⌉₊ : ℝ)) atTop (𝓝 0)

/-- R0340 Rank models of groups that are not sofic, such as EL_4(ℤ[V]) and EL_4(F_ℓ[V]) of R0131 and
  R0132, need exponentially more than 2^n nonzero minors at a generator, and the elementary
  generators of EL_4(ℤ[V]) have 20^m nonzero minors in every permutation model: with m(A) the number
  of nonzero minors of a matrix A as in R0077, for every group G generated by a finite set S and not
  sofic and every function c on G positive off the identity there are a finite set F ⊆ G and η > 0
  such that for every field k, every n ≥ 1 and every map θ from G to the invertible n × n matrices
  over k with θ(1) = 1, rank(θ(gh) − θ(g)θ(h)) ≤ ηn for all g, h ∈ F and rank(θ(g) − 1) ≥ c(g)·n for
  all g ∈ F ∖ {1}, some s ∈ S has log₂ m(θ(s)) ≥ (1 + η)·n; with V and H as in R0131, Σ the nine
  elements (e_0, 0, 0), (e_1, 0, 0), (e_2, 0, 0) and (0, 1, 0) of H, the generator of the factor ℤ
  of V and the four free generators, and S_R the set of the matrices 1 + rE_ij of EL_4(R[V]) with i
  ≠ j and r ∈ {±1} ∪ {±u : u ∈ Σ ∪ Σ^(−1)}, S_ℤ is a finite set generating EL_4(ℤ[V]) and S_{F_ℓ} a
  finite set generating EL_4(F_ℓ[V]) for every prime ℓ, both with the property just stated of S; and
  for every field k, every m and every map σ from V to the permutations of {1, …, m} with σ(1) = 1,
  the 4m × 4m matrix obtained from each element of S_ℤ by replacing each entry Σ_g a_g·g by Σ_g
  a_g·P_σ(g), P_σ(g) the permutation matrix of σ(g), has exactly 20^m nonzero minors, each equal to
  1 or −1 -/
def RankModelsManyMinorsAtGenerators : Prop :=
  (∀ (G : Type u) [Group G] (S : Set G), S.Finite → Subgroup.closure S = ⊤ →
      ¬ B0062.Statements.IsSofic G → RankModelsNeedManyMinors.{u, v} G S) ∧
  ((elementaryGenerators ℤ).Finite ∧ Subgroup.closure (elementaryGenerators ℤ) = ⊤ ∧
      RankModelsNeedManyMinors.{0, v} _ (elementaryGenerators ℤ) ∧
      (∀ ℓ : ℕ, ℓ.Prime → (elementaryGenerators (ZMod ℓ)).Finite ∧
        Subgroup.closure (elementaryGenerators (ZMod ℓ)) = ⊤ ∧
        RankModelsNeedManyMinors.{0, v} _ (elementaryGenerators (ZMod ℓ))) ∧
      ∀ (k : Type v) [Field k] (m : ℕ) (σ : B0062.Statements.V → Equiv.Perm (Fin m)), σ 1 = 1 →
        ∀ g ∈ elementaryGenerators ℤ,
          B0034.Statements.minorCount (blockSubstitution k σ
            ((g : GL (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V)) :
              Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V))) = 20 ^ m ∧
          ∀ I J, B0034.Statements.minor (blockSubstitution k σ
              ((g : GL (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V)) :
                Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V))) I J ≠ 0 →
            B0034.Statements.minor (blockSubstitution k σ
              ((g : GL (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V)) :
                Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V))) I J = 1 ∨
            B0034.Statements.minor (blockSubstitution k σ
              ((g : GL (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V)) :
                Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ B0062.Statements.V))) I J = -1)

/-- R0341 Sofic groups are the groups with approximate actions by doubly stochastic Markov kernels
  on bit strings close to coordinate permutations, at every element or at the generators: for every
  group G, with Ω_n = {0, 1}^n, ⊕ the coordinatewise sum mod 2, H the Shannon entropy in bits, for
  Markov kernels K, L on Ω_n that are doubly stochastic, KL the kernel that runs L and then K, Id
  the identity kernel, e(K) as in R0337 for X uniform on Ω_n and Y drawn from K(X, ·), and δ(K, L) =
  (1/n)·inf_C H(Y ⊕ Y′) over all joint kernels C of K and L (C(x; ·, ·) a law on Ω_n × Ω_n with
  marginals K(x, ·) and L(x, ·)), X uniform and (Y, Y′) drawn from C(X; ·, ·): G is sofic if and
  only if for every finite F ⊆ G and every ε > 0 there are n ≥ 1 and doubly stochastic kernels K_g
  (g ∈ G) on Ω_n with K_1 = Id, δ(K_gK_h, K_gh) ≤ ε for all g, h ∈ F, δ(K_g, Id) ≥ 1/4 for all g ∈ F
  ∖ {1} and e(K_g) = 0 for all g ∈ G; G is sofic if and only if there is c : G → ℝ with c(g) > 0 for
  g ≠ 1 such that for every finite F ⊆ G and every ε > 0 there are n ≥ 1 and doubly stochastic
  kernels K_g (g ∈ G) on Ω_n with K_1 = Id, δ(K_gK_h, K_gh) ≤ ε for all g, h ∈ F, δ(K_g, Id) ≥ c(g)
  for all g ∈ F ∖ {1} and e(K_g) ≤ εn for all g ∈ F; and for every finite S ⊆ G whose products
  generate G as a monoid the same holds with e(K_s) ≤ εn for all s ∈ S in place of e(K_g) ≤ εn for
  all g ∈ F -/
def SoficIffDoublyStochasticKernelModels : Prop :=
  (∀ (G : Type u) [Group G],
      (B0062.Statements.IsSofic G ↔
        ∀ (F : Finset G) (ε : ℝ), 0 < ε →
          ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
            (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
            (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
            (∀ g ∈ F, g ≠ 1 → 1 / 4 ≤ kernelDistance (K g) (identityKernel n)) ∧
            ∀ g, meanMinVariationOfInformation (kernelLaw (K g)) = 0) ∧
      (B0062.Statements.IsSofic G ↔
        ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
          ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
            (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
            (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
            (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
            ∀ g ∈ F, meanMinVariationOfInformation (kernelLaw (K g)) ≤ ε * n)) ∧
  (∀ (G : Type u) [Group G] (S : Finset G), Submonoid.closure (S : Set G) = ⊤ →
      (B0062.Statements.IsSofic G ↔
        ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
          ∃ (n : ℕ) (K : G → (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ), 0 < n ∧
            (∀ g, IsDoublyStochasticKernel (K g)) ∧ K 1 = identityKernel n ∧
            (∀ g ∈ F, ∀ h ∈ F, kernelDistance (kernelComp (K g) (K h)) (K (g * h)) ≤ ε) ∧
            (∀ g ∈ F, g ≠ 1 → c g ≤ kernelDistance (K g) (identityKernel n)) ∧
            ∀ s ∈ S, meanMinVariationOfInformation (kernelLaw (K s)) ≤ ε * n))

end B0139.Statements
