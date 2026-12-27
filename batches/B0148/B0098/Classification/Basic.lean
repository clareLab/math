module

public import B0098.Basic
public import B0031.Data
public import B0031.Analytic.Moebius
public import B0036.Marginal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace B0098

open Matrix Filter Topology Complex Statements B0036.Statements
open B0031.Statements hiding marginal
open scoped ComplexOrder MatrixOrder

noncomputable def rhoPow (n : ℕ) : Matrix (Fin n → Word) (Fin n → Word) ℂ :=
  vecMulVec (statePow n) (star (statePow n))

abbrev pairMarginal (e : Pair → Pair → Word) {n : ℕ}
    (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) : Matrix (Fin n → Pair) (Fin n → Pair) ℂ :=
  B0031.Statements.marginal e σ

noncomputable def threshold (ε : ℝ) : ℕ :=
  ⌈2000000 * Real.log 3 ^ 2 * max (2 * Real.log (1 / ε)) (Real.log 2)⌉₊

noncomputable def vonNeumannEntropy {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (hM.eigenvalues i)

def MarginalSpectra : Prop :=
  ∀ n : ℕ,
    (∀ J K : Fin n → Fin 4, star (B0031.uJ J) ⬝ᵥ B0031.uJ K = if J = K then 1 else 0) ∧
    pairMarginal cutAB (rhoPow n) =
      ∑ J : Fin n → Fin 4, ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ) •
        vecMulVec (B0031.uJ J) (star (B0031.uJ J)) ∧
    pairMarginal cutAC (rhoPow n) =
      ∑ J : Fin n → Fin 4, ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ) •
        vecMulVec (B0031.uJ J) (star (B0031.uJ J))

def MarginalEntropy : Prop :=
  ∀ h : (pairMarginal cutAB (rhoPow 1)).IsHermitian,
    vonNeumannEntropy (pairMarginal cutAB (rhoPow 1)) h = Real.log 2 + Real.log 3 / 2

def WitnessSmoothEntropy : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, threshold ε ≤ n →
    ∀ M ∈ ({pairMarginal cutAB (rhoPow n), pairMarginal cutAC (rhoPow n)} :
        Set (Matrix (Fin n → Pair) (Fin n → Pair) ℂ)),
      ((n * rate : ℝ) : EReal) ≤ smoothMinEntropyNormalised ε M ∧
        ((n * rate : ℝ) : EReal) ≤ smoothMinEntropy ε M ∧
        ((n * rate : ℝ) : EReal) ≤ smoothMinEntropyTrace ε M

def TypicalWeight : Prop :=
  ∀ (n : ℕ) (θ : ℝ), 0 ≤ θ →
    ∑ J : Fin n → Fin 4,
        (if Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - θ))) <
            ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6)
          then ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) else 0) ≤
      Real.exp (-(2 * n * θ ^ 2 / Real.log 3 ^ 2))

def RankOneFidelity : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ), star ψ ⬝ᵥ ψ = 1 →
    (∀ σ : Matrix ι ι ℂ, Subnormalised σ →
      fidelity (vecMulVec ψ (star ψ)) σ ^ 2 = (star ψ ⬝ᵥ (σ *ᵥ ψ)).re ∧
        purifiedDistance (vecMulVec ψ (star ψ)) σ ^ 2 = 1 - (star ψ ⬝ᵥ (σ *ᵥ ψ)).re ∧
        1 - (star ψ ⬝ᵥ (σ *ᵥ ψ)).re ≤ traceDistance (vecMulVec ψ (star ψ)) σ) ∧
    ∀ Ψ : Matrix ι ι ℂ, Ψ.PosSemidef →
      1 - (star ψ ⬝ᵥ (Ψ *ᵥ ψ)).re ≤ traceNorm (Ψ - vecMulVec ψ (star ψ)) ∧
        |Ψ.trace.re - 1| ≤ traceNorm (Ψ - vecMulVec ψ (star ψ))

def PurificationLift : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (ψ : ι × κ → ℂ) (σ : Matrix ι ι ℂ), σ.PosSemidef →
    ∃ σ' : Matrix (ι × κ) (ι × κ) ℂ, σ'.PosSemidef ∧
      (fun i i' => ∑ k, σ' (i, k) (i', k)) = σ ∧
      traceNorm (CFC.sqrt (Matrix.of fun i i' => ∑ k, ψ (i, k) * star (ψ (i', k))) *
          CFC.sqrt σ) ^ 2 ≤
        (star ψ ⬝ᵥ (σ' *ᵥ ψ)).re

def ComplementSmoothing : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (X : Λ → Type) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (ψ : Cfg X → ℂ) (S : Finset Λ) (ε : ℝ), (star ψ ⬝ᵥ ψ).re ≤ 1 →
    lamMax (marginal X S (vecMulVec ψ (star ψ))) = lamMax (marginal X Sᶜ (vecMulVec ψ (star ψ))) ∧
      smoothMinEntropy ε (marginal X S (vecMulVec ψ (star ψ))) =
        smoothMinEntropy ε (marginal X Sᶜ (vecMulVec ψ (star ψ))) ∧
      smoothMinEntropyTrace ε (marginal X S (vecMulVec ψ (star ψ))) =
        smoothMinEntropyTrace ε (marginal X Sᶜ (vecMulVec ψ (star ψ)))

def reroot {Λ : Type} [Fintype Λ] [DecidableEq Λ] (r : Λ) (S : Finset Λ) : Finset Λ :=
  if r ∈ S ∧ S ≠ Finset.univ then Finset.univ \ S else S

def RerootLaminar : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (r : Λ) (F : Finset (Finset Λ)),
    ((∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) →
      Laminar (F.image (reroot r)) ∧ (F.image (reroot r)).card ≤ F.card) ∧
    ∀ c : Finset Λ → Bool,
      Laminar (F.image fun S => if c S then Finset.univ \ S else S) →
        ∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T

def AllSubsetsSmoothingCard : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ],
    (Fintype.card Λ ≤ 2 → Laminar ((Finset.univ : Finset (Finset Λ)).filter Finset.Nonempty)) ∧
    (3 ≤ Fintype.card Λ →
      ¬ SimultaneousSmoothing Λ ((Finset.univ : Finset (Finset Λ)).filter Finset.Nonempty))

def ThreePartyPure : Prop :=
  (∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], Fintype.card Λ ≤ 3 →
    ∀ S T : Finset Λ, ¬ Crossing S T) ∧
  SimultaneousSmoothingPure (Fin 3) {{0, 1}, {1, 2}} ∧
    ¬ SimultaneousSmoothing (Fin 3) {{0, 1}, {1, 2}}

def WitnessFourParties : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, threshold ε ≤ n →
    ∀ σ : Matrix (Fin n → Word) (Fin n → Word) ℂ, Subnormalised σ →
      smoothMinEntropyNormalised ε (pairMarginal cutAB (rhoPow n)) ≤
        minEntropy (pairMarginal cutAB σ) →
      smoothMinEntropyNormalised ε (pairMarginal cutAC (rhoPow n)) ≤
        minEntropy (pairMarginal cutAC σ) →
      fidelity (rhoPow n) σ ^ 2 ≤ Real.exp (-(n : ℝ) / 2000000) ∧
        Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (rhoPow n) σ ∧
        1 - Real.exp (-(n : ℝ) / 2000000) ≤ traceDistance (rhoPow n) σ

abbrev Config3 : Type := Fin 2 × Fin 2 × Fin 2

def traceD {n : ℕ} (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ) :
    Matrix (Fin n → Config3) (Fin n → Config3) ℂ :=
  fun x y => ∑ d : Fin n → Fin 2,
    σ (fun i => ((x i).1, (x i).2.1, (x i).2.2, d i))
      (fun i => ((y i).1, (y i).2.1, (y i).2.2, d i))

def marginal3 (e : Pair → Fin 2 → Config3) {n : ℕ}
    (σ : Matrix (Fin n → Config3) (Fin n → Config3) ℂ) : Matrix (Fin n → Pair) (Fin n → Pair) ℂ :=
  fun a a' => ∑ c : Fin n → Fin 2, σ (fun i => e (a i) (c i)) (fun i => e (a' i) (c i))

def cut3AB (a : Pair) (c : Fin 2) : Config3 := (a.1, a.2, c)

def cut3AC (a : Pair) (b : Fin 2) : Config3 := (a.1, b, a.2)

def WitnessThreeParties : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, threshold ε ≤ n →
    ∀ σ : Matrix (Fin n → Config3) (Fin n → Config3) ℂ, Subnormalised σ →
      smoothMinEntropyNormalised ε (marginal3 cut3AB (traceD (rhoPow n))) ≤
        minEntropy (marginal3 cut3AB σ) →
      smoothMinEntropyNormalised ε (marginal3 cut3AC (traceD (rhoPow n))) ≤
        minEntropy (marginal3 cut3AC σ) →
      fidelity (traceD (rhoPow n)) σ ≤ Real.exp (-(n : ℝ) / 4000000) ∧
        Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (traceD (rhoPow n)) σ ∧
        1 - Real.exp (-(n : ℝ) / 4000000) ≤ traceDistance (traceD (rhoPow n)) σ

def SmoothingWithSlackFails : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 ≤ δ → δ < 1 / 1000 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ σ : Matrix (Fin n → Word) (Fin n → Word) ℂ, Subnormalised σ →
      smoothMinEntropy ε (pairMarginal cutAB (rhoPow n)) - ((n * δ : ℝ) : EReal) ≤
        minEntropy (pairMarginal cutAB σ) →
      smoothMinEntropy ε (pairMarginal cutAC (rhoPow n)) - ((n * δ : ℝ) : EReal) ≤
        minEntropy (pairMarginal cutAC σ) →
      Real.sqrt (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ purifiedDistance (rhoPow n) σ

def PurityBits {n : ℕ} (M : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) (μ δ : ℝ) : Prop :=
  (M * M).trace.re ≤
    (1 - μ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(n * ((Real.log 2 + Real.log 3 / 2) / Real.log 2 - δ)))

def PurityTraceNormBound : Prop :=
  ∀ μ δ : ℝ, μ < 1 → 0 ≤ δ → δ * Real.log 2 ≤ 1 / 2000 → ∀ n : ℕ,
    4000 * Real.log (1 / (1 - μ)) ≤ n →
    ∀ Ψ : Matrix (Fin n → Word) (Fin n → Word) ℂ, Ψ.PosSemidef →
      PurityBits (pairMarginal cutAB Ψ) μ δ → PurityBits (pairMarginal cutAC Ψ) μ δ →
      1 - max 1 Ψ.trace.re * Real.exp (-(n : ℝ) / 2000000) ≤ traceNorm (Ψ - rhoPow n)

def TypicalityFails : Prop :=
  ¬ ∃ ν μ : ℝ → ℝ, Tendsto ν (𝓝[>] 0) (𝓝 0) ∧ Tendsto μ (𝓝[>] 0) (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Ψ : Matrix (Fin n → Word) (Fin n → Word) ℂ, Ψ.PosSemidef ∧
        traceNorm (Ψ - rhoPow n) ≤ ν ε ∧ PurityBits (pairMarginal cutAB Ψ) (μ ε) δ ∧
        PurityBits (pairMarginal cutAC Ψ) (μ ε) δ

def PurityTraceNormBoundNormalised : Prop :=
  ∀ μ δ : ℝ, μ < 1 → 0 ≤ δ → δ * Real.log 2 ≤ 1 / 2000 → ∀ n : ℕ,
    4000 * Real.log (1 / (1 - μ)) ≤ n →
    ∀ Ψ : Matrix (Fin n → Word) (Fin n → Word) ℂ, Ψ.PosSemidef → Ψ.trace = 1 →
      PurityBits (pairMarginal cutAB Ψ) μ δ → PurityBits (pairMarginal cutAC Ψ) μ δ →
      2 * (1 - Real.exp (-(n : ℝ) / 2000000)) ≤ traceNorm (Ψ - rhoPow n)

def ExtendDotProduct : Prop :=
  ∀ (V V' : Type) [Fintype V] [Fintype V'] (f : V' → V), Function.Injective f →
    ∀ (σ : Matrix V V ℂ) (u u' : V' → ℂ),
      star (Function.extend f u 0) ⬝ᵥ (σ *ᵥ Function.extend f u' 0) =
        star u ⬝ᵥ (σ.submatrix f f *ᵥ u')

def LoewnerTransitivity : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ) (l : ℝ),
    (N - M).PosSemidef → (l • (1 : Matrix ι ι ℂ) - N).PosSemidef →
    (l • (1 : Matrix ι ι ℂ) - M).PosSemidef

def CrossingPointsDistinct : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (a b c d : κ) (S T : Finset κ),
    a ∈ S → a ∈ T → b ∈ S → b ∉ T → c ∈ T → c ∉ S → d ∉ S → d ∉ T →
    B0036.Distinct a b c d ∧ Function.Injective (B0036.place a b c d)

def CutMarginals : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (a b c d : κ) (S T : Finset κ),
    a ∈ S → a ∈ T → b ∈ S → b ∉ T → c ∈ T → c ∉ S → d ∉ S → d ∉ T →
    ∀ (n : ℕ) (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ), σ.PosSemidef →
      (pairMarginal cutAB (σ.submatrix (B0036.placeN a b c d) (B0036.placeN a b c d))).PosSemidef ∧
      ((marginalOn S σ).submatrix (B0036.inN S a b) (B0036.inN S a b) -
        pairMarginal cutAB (σ.submatrix (B0036.placeN a b c d) (B0036.placeN a b c d))).PosSemidef ∧
      (pairMarginal cutAC (σ.submatrix (B0036.placeN a b c d) (B0036.placeN a b c d))).PosSemidef ∧
      ((marginalOn T σ).submatrix (B0036.inN T a c) (B0036.inN T a c) -
        pairMarginal cutAC (σ.submatrix (B0036.placeN a b c d) (B0036.placeN a b c d))).PosSemidef

def PurityLeOfLeSmulOne : Prop :=
  ∀ (n : ℕ) (σ : Matrix (Fin n → Word) (Fin n → Word) ℂ), σ.PosSemidef → σ.trace.re ≤ 1 →
    ∀ e ∈ ({cutAB, cutAC} : Set (Pair → Pair → Word)),
      (Real.exp (-(n * rate)) • (1 : Matrix (Fin n → Pair) (Fin n → Pair) ℂ) -
          pairMarginal e σ).PosSemidef →
        (pairMarginal e σ * pairMarginal e σ).trace.re ≤ Real.exp (-(n * rate))

def swapCopies {κ : Type} (n : ℕ) (x : Cfg (fun _ : κ => Fin n → Fin 2)) : Fin n → Config κ :=
  fun k i => x i k

def MarginalSwapCopies : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (S : Finset κ) (n : ℕ)
    (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ),
    marginal (fun _ : κ => Fin n → Fin 2) S (σ.submatrix (swapCopies n) (swapCopies n)) =
        (marginalOn S σ).submatrix (fun u k i => u i k) (fun u k i => u i k) ∧
      (marginalOn S σ).trace = σ.trace ∧
      Function.Bijective (fun p : (Fin n → {i // i ∈ S} → Fin 2) × (Fin n → {i // i ∉ S} → Fin 2) =>
        fun k => glue S (p.1 k) (p.2 k))

def ReindexInvariance : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (M : Matrix ι ι ℂ),
    ((M.submatrix e e).PosSemidef ↔ M.PosSemidef) ∧ (M.submatrix e e).trace = M.trace ∧
      ((1 : Matrix ι ι ℂ).submatrix e e = 1) ∧ lamMax (M.submatrix e e) = lamMax M ∧
      (M.submatrix e e * M.submatrix e e).trace = (M * M).trace

def NormalisationVariants : Prop :=
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)),
    ((∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ρ : Matrix (Cfg X) (Cfg X) ℂ), ρ.PosSemidef → ρ.trace = 1 → ∀ ε : ℝ, 0 < ε →
        ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
          purifiedDistance ρ σ ≤ g ε ∧
          ∀ S ∈ F, smoothMinEntropyNormalised ε (marginal X S ρ) ≤ minEntropy (marginal X S σ)) →
      Laminar F) ∧
    ¬ ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ρ : Matrix (Cfg X) (Cfg X) ℂ), Subnormalised ρ → ∀ ε : ℝ, 0 < ε →
        ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
          purifiedDistance ρ σ ≤ g ε ∧
          ∀ S ∈ F, smoothMinEntropy ε (marginal X S ρ) ≤ minEntropy (marginal X S σ)

end B0098
