module

public import SelbergDefinitions.Statement.Basic

@[expose] public section

noncomputable section

open Filter Finset Topology
open scoped ComplexConjugate

namespace Selberg

def tau (d : ℕ) : ℝ := 1 / (100 * (d : ℝ) * ((d : ℝ) - 1))

def rangeSet (d N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  closedConvexHull ℝ {M | ∃ w : Fin N → ℂ, (∀ j, ‖w j‖ ≤ d) ∧ M = Matrix.vecMulVec w (star w)}

def realRangeSet (d N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  closedConvexHull ℝ {M | ∃ w : Fin N → ℝ, (∀ j, |w j| ≤ d) ∧
    M = Matrix.vecMulVec (fun j => (w j : ℂ)) (fun j => (w j : ℂ))}

def Realizes (d N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (F : Fin N → Coeff) : Prop :=
  Function.Injective F ∧ (∀ j, PrimitiveFunction (F j)) ∧ (∀ j, HasDegree (F j) d) ∧
    (∀ j, ∃ α, UnitEuler d (F j) α) ∧ ∀ j l, SumAsymp (F j) (F l) (M j l) loglog

def RangeConstruction (extra : ℕ → Coeff → Prop) : Prop :=
  ∀ d N : ℕ, 5 ≤ d → 1 ≤ N → ∀ M : Matrix (Fin N) (Fin N) ℂ, M.IsHermitian →
    (M ∈ rangeSet d N → ∃ F, Realizes d N M F ∧ SameEntireFE d F ∧ ∀ j, extra d (F j)) ∧
    (M ∈ realRangeSet d N → ∃ F, Realizes d N M F ∧ SameEntireFE d F ∧
      (∀ j, RealCoeff (F j)) ∧ ∀ j, extra d (F j))

def RangeTheorem : Prop :=
  (∀ d N : ℕ, 5 ≤ d → 1 ≤ N → ∀ M : Matrix (Fin N) (Fin N) ℂ, M.IsHermitian →
    ((∃ F, Realizes d N M F) → M ∈ rangeSet d N) ∧
    ((∃ F, Realizes d N M F ∧ ∀ j, RealCoeff (F j)) → M ∈ realRangeSet d N)) ∧
  RangeConstruction fun _ _ => True

def PrescriptionFamily (d N : ℕ) (t : Fin N → ℕ → ℂ) (F : Fin N → Coeff) : Prop :=
  Function.Injective F ∧ (∀ j, PrimitiveFunction (F j)) ∧ SameEntireFE d F ∧
    (∀ j, ∃ α, UnitEuler d (F j) α) ∧
    ∀ j l, Summable fun p : Nat.Primes =>
      ‖F j p * conj (F l p) - t j p * conj (t l p)‖ / (p : ℝ)

def PrescriptionTheorem : Prop :=
  ∀ d N : ℕ, 5 ≤ d → 1 ≤ N → ∀ t : Fin N → ℕ → ℂ, (∀ j p, p.Prime → ‖t j p‖ ≤ d) →
    (∃ F, PrescriptionFamily d N t F) ∧
    ((∀ j p, p.Prime → (t j p).im = 0) → ∃ F, PrescriptionFamily d N t F ∧ ∀ j, RealCoeff (F j))

structure LocalData where
  A0 : ℕ → PowerSeries ℂ
  Q : ℤˣ → ℕ → ℂ → PowerSeries ℂ

def signed (ε : ℤˣ) (A : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale (((ε : ℤ) : ℂ)) A

def logSeries (A : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else PowerSeries.coeff (n - 1) (A⁻¹ * PowerSeries.derivative A) / n

def eta0 (d : ℕ) : ℝ := tau d / 400

def thetaMain (d : ℕ) : ℝ := 1 / (800 * (d : ℝ) * ((d : ℝ) - 1))

def CoeffBound (d : ℕ) (C₀ : ℝ) (p : ℕ) (B : PowerSeries ℂ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ‖PowerSeries.coeff l B‖ ≤
    C₀ * (1 + (l : ℝ)) ^ C₀ * min ((1 + Real.log p) ^ (C₀ * l)) ((p : ℝ) ^ (eta0 d * l))

def InverseBound (C₀ : ℝ) (p : ℕ) (B : PowerSeries ℂ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ‖PowerSeries.coeff l B‖ ≤ C₀ * ((1 + (l : ℝ)) * (1 + Real.log p)) ^ C₀

def Admissible (p : ℕ) (c : ℂ) : Prop := ‖c‖ ≤ 1 / Real.log p

structure IsLocalData (d : ℕ) (S : LocalData) (C₀ : ℝ) (L₀ : ℕ) : Prop where
  constA : ∀ p : ℕ, p.Prime → PowerSeries.constantCoeff (S.A0 p) = 1
  constQ : ∀ ε p c, p.Prime → L₀ ≤ p → Admissible p c → PowerSeries.constantCoeff (S.Q ε p c) = 1
  zero : ∀ ε p, p.Prime → L₀ ≤ p → S.Q ε p 0 = signed ε (S.A0 p)
  boundA : ∀ ε p, p.Prime →
    CoeffBound d C₀ p (S.A0 p) ∧ CoeffBound d C₀ p (signed ε (S.A0 p)) ∧
    CoeffBound d C₀ p (logSeries (signed ε (S.A0 p))) ∧
    InverseBound C₀ p (S.A0 p)⁻¹ ∧ InverseBound C₀ p (signed ε (S.A0 p))⁻¹
  boundQ : ∀ ε p c, p.Prime → L₀ ≤ p → Admissible p c →
    CoeffBound d C₀ p (S.Q ε p c) ∧ CoeffBound d C₀ p (logSeries (S.Q ε p c)) ∧
    InverseBound C₀ p (S.Q ε p c)⁻¹
  linear : ∀ ε p c, p.Prime → L₀ ≤ p → Admissible p c →
    PowerSeries.coeff 1 (signed ε (S.A0 p) * (S.Q ε p c)⁻¹) = c
  lipschitz : ∀ ε p c c', p.Prime → L₀ ≤ p → Admissible p c → Admissible p c' →
    ∀ l : ℕ, 2 ≤ l →
      ‖PowerSeries.coeff l (signed ε (S.A0 p) * (S.Q ε p c)⁻¹) -
          PowerSeries.coeff l (signed ε (S.A0 p) * (S.Q ε p c')⁻¹)‖ ≤
        (C₀ * (1 + Real.log p) ^ C₀) ^ l * ‖c - c'‖

def RealData (S : LocalData) (L₀ : ℕ) : Prop :=
  (∀ p n, p.Prime → (PowerSeries.coeff n (S.A0 p)).im = 0) ∧
  (∀ ε p n, p.Prime → (PowerSeries.coeff n (signed ε (S.A0 p))).im = 0) ∧
  ∀ ε p c n, p.Prime → L₀ ≤ p → Admissible p c →
    PowerSeries.coeff n (S.Q ε p (conj c)) = conj (PowerSeries.coeff n (S.Q ε p c))

def localCoeff (S : LocalData) (L : ℕ) (ε : ℕ → ℤˣ) (c : ℕ → ℂ) : Coeff :=
  eulerCoeff fun p => if p < L then (signed (ε p) (S.A0 p))⁻¹ else (S.Q (ε p) p (c p))⁻¹

def baseArch (d L : ℕ) : Archimedean where
  Q := Real.pi ^ (-((d % 2 : ℕ) : ℝ) / 2) * (2 * Real.pi) ^ (-((d / 2 : ℕ) : ℝ))
  hQ := by positivity
  r := d % 2 + d / 2
  weight := Fin.append (fun _ : Fin (d % 2) => (1 / 2 : ℝ)) fun _ : Fin (d / 2) => 1
  shift := Fin.append (fun _ : Fin (d % 2) => (((twistE d PrimChar.one : ℝ) / 2 : ℝ) : ℂ))
    fun j : Fin (d / 2) => ((((weightK d L ((j : ℕ) + 1) : ℝ) - 1) / 2 : ℝ) : ℂ)
  hw := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  hs := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left, Complex.ofReal_re]
      positivity
    · simp only [Fin.append_right, Complex.ofReal_re]
      have : (1 : ℝ) ≤ weightK d L ((i : ℕ) + 1) := by
        unfold weightK
        norm_cast
        omega
      linarith
  root := twistRoot d L PrimChar.one
  hr := by
    have hg : charGaussSum PrimChar.one = 1 := by
      unfold charGaussSum PrimChar.one
      dsimp only
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
        mul_zero, zero_div, Complex.exp_zero, mul_one]
      exact MulChar.one_apply (isUnit_of_subsingleton _)
    have hq : PrimChar.one.q = 1 := rfl
    simp [twistRoot, hg, hq, norm_zpow]

def BaseConclusion (d L : ℕ) (a : Coeff) : Prop :=
  PrimitiveFunction a ∧ HasDegree a d ∧ (∃ g : ℂ → ℂ, Continuation a (baseArch d L) 0 g) ∧
    ∃ Λ, TwistCompletion d L PrimChar.one a Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ

def MainTheorem (extra : Coeff → Prop) : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ (n : ℕ) (S : Fin n → LocalData) (C₀ : ℝ) (L₀ : ℕ),
    (∀ i, IsLocalData d (S i) C₀ L₀) →
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → ∃ (ε : ℕ → ℤˣ) (c : Fin n → ℕ → ℂ), ∀ i,
      (∀ p : ℕ, p.Prime → L ≤ p →
        ‖c i p‖ ≤ (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ)) ∧
      BaseConclusion d L (localCoeff (S i) L ε (c i)) ∧
      (RealData (S i) L₀ → RealCoeff (localCoeff (S i) L ε (c i))) ∧
      extra (localCoeff (S i) L ε (c i))

def NaturalBoundary (b : Coeff) : Prop :=
  ∀ s₀ : ℂ, s₀.re = 1 → ∀ r : ℝ, 0 < r → ¬ ∃ f : ℂ → ℂ,
    MeromorphicOn f (Metric.ball s₀ r) ∧ ∀ s ∈ Metric.ball s₀ r, 1 < s.re → f s = LSeries b s

def rankinSelberg {d : ℕ} (α β : ℕ → Fin d → ℂ) : Coeff :=
  eulerCoeff fun p =>
    (∏ k, ∏ l, (1 - PowerSeries.C (α p k * conj (β p l)) * PowerSeries.X))⁻¹

def pointwise (a b : Coeff) : Coeff := ⟨fun n => a n * conj (b n), by simp⟩

def BoundaryConstruction (extra : ℕ → Coeff → Prop) : Prop :=
  ∀ d N : ℕ, 5 ≤ d → 1 ≤ N → ∃ (F : Fin N → Coeff) (α : Fin N → ℕ → Fin d → ℂ),
    Function.Injective F ∧ (∀ i, PrimitiveFunction (F i)) ∧ SameEntireFE d F ∧
    (∀ i, RealCoeff (F i)) ∧ (∀ i, UnitEuler d (F i) (α i)) ∧
    (∀ i j, ∃ c : ℂ, Tendsto (fun x => corr (F i) (F j) x -
      (if i = j then 1 else 0) * loglog x) atTop (𝓝 c)) ∧
    (∀ i j, NaturalBoundary (rankinSelberg (α i) (α j)) ∧
      NaturalBoundary (pointwise (F i) (F j))) ∧
    ∀ i, extra d (F i)

def BoundaryTheorem : Prop := BoundaryConstruction fun _ _ => True

def LargeConstruction (extra : ℕ → Coeff → Prop) : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∃ Fp Fm : Coeff, Fp ≠ Fm ∧ PrimitiveFunction Fp ∧ PrimitiveFunction Fm ∧
    SameEntireFE d ![Fp, Fm] ∧ RealCoeff Fp ∧ RealCoeff Fm ∧ LinearEuler Fp ∧ LinearEuler Fm ∧
    SumAsymp Fp Fp 1 Real.log ∧ SumAsymp Fm Fm 1 Real.log ∧ SumAsymp Fp Fm (-1) Real.log ∧
    ¬ PolynomialEuler Fp ∧ ¬ PolynomialEuler Fm ∧
    (¬ ∃ C : ℝ, ∀ p : ℕ, p.Prime → ‖Fp p‖ ≤ C) ∧ (¬ ∃ C : ℝ, ∀ p : ℕ, p.Prime → ‖Fm p‖ ≤ C) ∧
    extra d Fp ∧ extra d Fm

def LargeTheorem : Prop := LargeConstruction fun _ _ => True

def DensityZeros (d : ℕ) (a : Coeff) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s)) ∧
    (∀ b : ℝ, 1 / 2 ≤ b → b < 1 - 1 / d - tau d → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ T : ℝ in atTop,
        c * T ^ (1 - d * tau d - ε) * Real.log T ≤ zeroCount g b T - zeroCount g 1 T) ∧
    (∀ b : ℝ, b < 1 - 1 / d - tau d → {ρ : ℂ | g ρ = 0 ∧ b < ρ.re ∧ ρ.re < 1}.Infinite) ∧
    ¬ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      zeroCount g (1 - 2 / d) T ≤ C * T ^ (2 * (1 - (1 - 2 / (d : ℝ))) + ε)

def DensityTheorem : Prop :=
  RangeConstruction DensityZeros ∧ LargeConstruction DensityZeros ∧
    BoundaryConstruction DensityZeros

def RHDiagTheorem : Prop :=
  ∀ a : Coeff, SelbergClass a → ∀ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g →
    (∃ T₀ : ℝ, ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → T₀ < s.im → g s ≠ 0) →
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ‖corr a a x‖ ≤ C * loglog x

def SULocal (d : ℕ) (a : Coeff) : Prop :=
  ∃ U : ℕ → Matrix (Fin d) (Fin d) ℂ, (∀ p : ℕ, p.Prime → U p ∈ Matrix.specialUnitaryGroup (Fin d) ℂ) ∧
    a = eulerCoeff fun p => ((U p).charpolyRev : PowerSeries ℂ)⁻¹

def NearFE (d : ℕ) (Q : ℝ) (m : ℕ) (g : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    (Q : ℂ) ^ s * Complex.Gammaℝ s ^ d * (g s / (s - 1) ^ m) =
      (Q : ℂ) ^ (1 - s) * Complex.Gammaℝ (1 - s) ^ d * (g (1 - s) / ((1 - s) - 1) ^ m)

def NearSetting (d : ℕ) (Q : ℝ) (a : Coeff) (m : ℕ) (g : ℂ → ℂ) : Prop :=
  PrimitiveFunction a ∧ RealCoeff a ∧ SULocal d a ∧ (∃ A : Archimedean, Continuation a A m g) ∧
    NearFE d Q m g

def LogCoeff (a b : Coeff) : Prop :=
  (∀ n : ℕ, ¬ IsPrimePow n → b n = 0) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ LSeries a s = Complex.exp (LSeries b s)

def Positivity (a : Coeff) : Prop :=
  (∀ n : ℕ, 0 < n → (a n).im = 0 ∧ 0 < (a n).re) ∧
    ∃ b : Coeff, LogCoeff a b ∧ ∀ p k : ℕ, p.Prime → 0 < k → (b (p ^ k)).im = 0 ∧ 0 < (b (p ^ k)).re

def NearOneTheorem : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x : ℝ, 0 < x → x < a₀ →
      (∃ (F : Coeff) (g : ℂ → ℂ), NearSetting d ((ℓ : ℝ) ^ n) F 2 g ∧ g 1 ≠ 0 ∧
        analyticOrderAt g (1 - x) = 1 ∧ Positivity F) ∧
      ∃ (F : Coeff) (g : ℂ → ℂ), NearSetting d ((ℓ : ℝ) ^ n) F 0 g ∧
        analyticOrderAt g (1 - x) = 1

def OneTheorem : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ℓ : ℕ, ℓ.Prime → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (F : Coeff) (g : ℂ → ℂ) (b : Coeff), NearSetting d ((ℓ : ℝ) ^ n) F 0 g ∧
      analyticOrderAt g 1 = 1 ∧ (∀ s : ℂ, 1 ≤ s.re → g s = 0 → s = 1) ∧ LogCoeff F b ∧
      (fun x : ℝ => (∑ k ∈ Icc 1 ⌊x⌋₊, b k * Real.log k) + x) =o[atTop] fun x : ℝ => (x : ℂ)

def CompletelyMultiplicative (a : Coeff) : Prop :=
  a 1 = 1 ∧ ∀ m n : ℕ, a (m * n) = a m * a n

def OurFE (d Q : ℝ) (a : Coeff) (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧
    (∀ s : ℂ, 1 < s.re → Λ s = ((Q * Real.pi ^ (-(d / 2)) : ℝ) : ℂ) ^ s *
      Complex.Gamma ((d / 2 : ℝ) * s) * LSeries a s) ∧
    ∀ s : ℂ, Λ s = Λ (1 - s)

def RHDegreeTheorem : Prop :=
  ∀ d : ℝ, 4 < d → ∃ Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q → ∃ (F : Coeff) (Λ : ℂ → ℂ),
    SelbergClass F ∧ IsEntire F ∧ HasDegree F d ∧ OurFE d Q F Λ ∧ RealCoeff F ∧
    CompletelyMultiplicative F ∧ Summable (fun p : Nat.Primes => ‖F p‖ / (p : ℝ)) ∧
    ∀ s : ℂ, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0

def DividesIn (M : Coeff → Prop) (P F : Coeff) : Prop := ∃ H : Coeff, M H ∧ F = P * H

def NoPrimeIn (M : Coeff → Prop) : Prop :=
  ∀ P : Coeff, M P → P ≠ 1 → ∃ F G : Coeff, M F ∧ M G ∧
    DividesIn M P (F * G) ∧ ¬ DividesIn M P F ∧ ¬ DividesIn M P G

def NoPrimeTheorem : Prop :=
  NoPrimeIn SelbergClass ∧ NoPrimeIn fun a => SelbergClass a ∧ RiemannHypothesis a

def dirichletCoeff {N : ℕ} (χ : DirichletCharacter ℂ N) : Coeff :=
  ⟨fun n => if n = 0 then 0 else χ n, by simp⟩

def UFDTheorem : Prop :=
  ∃ χ₃ : DirichletCharacter ℂ 3, χ₃.IsPrimitive ∧ χ₃.Odd ∧ χ₃ ^ 2 = 1 ∧
  ∃ χ₄ : DirichletCharacter ℂ 4, χ₄.IsPrimitive ∧ χ₄.Odd ∧ χ₄ ^ 2 = 1 ∧
    ∃ U₃ U₄ : Coeff, SelbergClass U₃ ∧ SelbergClass U₄ ∧ IsEntire U₃ ∧ IsEntire U₄ ∧
      HasDegree U₃ 6 ∧ HasDegree U₄ 6 ∧ U₃ * dirichletCoeff χ₄ = U₄ * dirichletCoeff χ₃ ∧
      RiemannHypothesis U₃ ∧ RiemannHypothesis U₄ ∧
      ¬ DividesIn SelbergClass (dirichletCoeff χ₃) U₃ ∧
      ¬ DividesIn SelbergClass (dirichletCoeff χ₄) U₄ ∧
      HasDegree (U₃ * dirichletCoeff χ₄) 7 ∧ RiemannHypothesis (U₃ * dirichletCoeff χ₄) ∧
      ∃ l₁ l₂ : List Coeff, (∀ P ∈ l₁, PrimitiveFunction P) ∧ (∀ P ∈ l₂, PrimitiveFunction P) ∧
        l₁.prod = U₃ * dirichletCoeff χ₄ ∧ l₂.prod = U₃ * dirichletCoeff χ₄ ∧
        dirichletCoeff χ₃ ∈ l₁ ∧ dirichletCoeff χ₃ ∉ l₂

def DensityUpperTheorem : Prop :=
  ∀ a : Coeff, SelbergClass a → ∀ d : ℝ, HasDegree a d →
    ∀ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g →
    ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      zeroCount g σ T ≤ C * T ^ (min 1 (max 3 d * (1 - σ)) + ε)

def weightW (c ϑ x : ℝ) : ℝ := Real.exp (-c * Real.log x ^ ϑ)

def badZeroCount (d : ℝ) (Λ : ℂ → ℂ) (e T : ℝ) : ℝ :=
  ∑ᶠ (ρ : ℂ) (_ : Λ ρ = 0 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T ∧
      ¬ (analyticOrderAt Λ ρ = 1 ∧ min |ρ.re - 1 / d| |ρ.re - (1 - 1 / d)| ≤ e)),
    (analyticOrderNatAt Λ ρ : ℝ)

def CombinedTheorem (extra : Coeff → Prop) : Prop :=
  ∀ c ϑ : ℝ, 0 < c → 0 < ϑ → ϑ < 1 → ∀ d : ℝ, 3 < d → ∀ b : ℝ,
    max (1 / d) (1 / (2 * (d - 2))) < b → b < 1 / 2 →
    ∃ Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q → ∃ (F : Coeff) (g Λ : ℂ → ℂ),
      PrimitiveFunction F ∧ IsEntire F ∧ HasDegree F d ∧ OurFE d Q F Λ ∧
      Differentiable ℂ g ∧ (∀ s : ℂ, 1 < s.re → LSeriesHasSum F s (g s)) ∧
      RealCoeff F ∧ CompletelyMultiplicative F ∧
      (∀ p : ℕ, p.Prime → ‖F p‖ ≤ weightW c ϑ p) ∧
      (∀ s : ℂ, b ≤ s.re → s.re ≤ 1 - b → Λ s ≠ 0) ∧
      (∀ t : ℝ, (Λ (1 / 2 + t * Complex.I)).im = 0 ∧ 0 < (Λ (1 / 2 + t * Complex.I)).re) ∧
      (∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
        (fun T => badZeroCount d Λ (e T) T) =o[atTop] fun T => T * Real.log T) ∧
      (∀ σ : ℝ, 1 / 2 ≤ σ → σ < 1 →
        Tendsto (fun T => Real.log (1 + simpleZeroCount g σ T) / Real.log T) atTop
          (𝓝 (min 1 (d * (1 - σ)))) ∧
        Tendsto (fun T => Real.log (1 + zeroCount g σ T) / Real.log T) atTop
          (𝓝 (min 1 (d * (1 - σ))))) ∧
      extra F

end Selberg
