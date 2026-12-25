module

public import B0077.Statements.Main
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

@[expose] public section

namespace B0122

open B0077
open Matrix
open scoped Matrix.Norms.L2Operator

abbrev Site := ℤ × ℤ

def latticeDist (x y : Site) : ℕ := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

abbrev Qubit (k : ℕ) (Λ : Finset Site) := Λ × Fin k

abbrev Configuration (k : ℕ) (Λ : Finset Site) := Qubit k Λ → Fin 2

def qubitsOn (k : ℕ) (Λ X : Finset Site) : Finset (Qubit k Λ) :=
  Finset.univ.filter fun q => q.1.1 ∈ X

noncomputable abbrev siteReducedState {k : ℕ} {Λ : Finset Site} (ψ : Configuration k Λ → ℂ)
    (X : Finset Site) :=
  reducedState (D := fun _ => 2) ψ (qubitsOn k Λ X)

noncomputable def siteEntropy {k : ℕ} {Λ : Finset Site} (ψ : Configuration k Λ → ℂ)
    (X : Finset Site) : ℝ :=
  vonNeumannEntropy (siteReducedState ψ X)

noncomputable def a1Defect {k : ℕ} {Λ : Finset Site} (ψ : Configuration k Λ → ℂ)
    (B C D : Finset Site) : ℝ :=
  siteEntropy ψ (B ∪ C) + siteEntropy ψ (C ∪ D) - siteEntropy ψ B - siteEntropy ψ D

def UniformlyA1Admissible (k : ℕ) (I : Set (Finset Site))
    (ψ : ∀ Λ : Finset Site, Configuration k Λ → ℂ) : Prop :=
  (∀ Λ ∈ I, star (ψ Λ) ⬝ᵥ ψ Λ = 1) ∧
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ p₁ : Polynomial ℝ, ∀ Λ ∈ I, ∀ B C D : Finset Site,
    B ⊆ Λ → C ⊆ Λ → D ⊆ Λ → Disjoint B C → Disjoint B D → Disjoint C D →
    ∀ ℓ : ℝ, 0 ≤ ℓ → (∀ x ∈ C, ∀ y ∈ Λ \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) →
      0 ≤ a1Defect (ψ Λ) B C D ∧
        a1Defect (ψ Λ) B C D ≤ p₁.eval (C.card : ℝ) * Real.exp (-c₀ * ℓ)

noncomputable def ampliation {k : ℕ} {Λ : Finset Site} (X : Finset Site)
    (O : Matrix ({q // q ∈ qubitsOn k Λ X} → Fin 2) ({q // q ∈ qubitsOn k Λ X} → Fin 2) ℂ) :
    Matrix (Configuration k Λ) (Configuration k Λ) ℂ :=
  fun c c' =>
    if (Equiv.piEquivPiSubtypeProd (· ∈ qubitsOn k Λ X) (fun _ => Fin 2) c).2 =
        (Equiv.piEquivPiSubtypeProd (· ∈ qubitsOn k Λ X) (fun _ => Fin 2) c').2 then
      O (Equiv.piEquivPiSubtypeProd (· ∈ qubitsOn k Λ X) (fun _ => Fin 2) c).1
        (Equiv.piEquivPiSubtypeProd (· ∈ qubitsOn k Λ X) (fun _ => Fin 2) c').1
    else 0

noncomputable def matrixRpow {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (a : ℝ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => x ^ a) ρ

noncomputable def renyiOverlap {k : ℕ} {Λ : Finset Site} (ψ : Configuration k Λ → ℂ)
    (A B C : Finset Site) (a b : ℝ) : ℂ :=
  star ψ ⬝ᵥ (ampliation (A ∪ B) (matrixRpow (siteReducedState ψ (A ∪ B)) a) *ᵥ
    (ampliation (B ∪ C) (matrixRpow (siteReducedState ψ (B ∪ C)) b) *ᵥ ψ))

def SupportedOn {k : ℕ} {Λ : Finset Site} (O : Matrix (Configuration k Λ) (Configuration k Λ) ℂ)
    (Z : Finset Site) : Prop :=
  ∃ O', O = ampliation Z O'

abbrev Interaction (k : ℕ) :=
  ∀ Λ : Finset Site, ℝ → Finset Site → Matrix (Configuration k Λ) (Configuration k Λ) ℂ

noncomputable def restrictedGenerator {k : ℕ} (Φ : Interaction k) (Λ D : Finset Site) (s : ℝ) :
    Matrix (Configuration k Λ) (Configuration k Λ) ℂ :=
  ∑ Z ∈ D.powerset, Φ Λ s Z

def IsPropagator {k : ℕ} {Λ : Finset Site}
    (G : ℝ → Matrix (Configuration k Λ) (Configuration k Λ) ℂ)
    (U : ℝ → Matrix (Configuration k Λ) (Configuration k Λ) ℂ) : Prop :=
  U 0 = 1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt U (-Complex.I • (G s * U s)) (Set.Icc 0 1) s

def IsQuasiLocal {k : ℕ} (Φ : Interaction k) : Prop :=
  (∀ Λ s Z, (Φ Λ s Z).IsHermitian ∧ SupportedOn (Φ Λ s Z) Z) ∧
  (∀ Λ Z, Continuous fun s => Φ Λ s Z) ∧
  ∀ p : ℝ, 2 < p → ∃ M : ℝ, ∀ (Λ : Finset Site) (σ : Finset Site → ℝ),
    (∀ Z, σ Z ∈ Set.Icc (0 : ℝ) 1) → ∀ x ∈ Λ, ∀ y ∈ Λ,
      (1 + (latticeDist x y : ℝ)) ^ p * ∑ Z ∈ Λ.powerset with x ∈ Z ∧ y ∈ Z, ‖Φ Λ (σ Z) Z‖ ≤ M

def IsA1Preserving {k : ℕ} (Φ : Interaction k) : Prop :=
  ∀ (I : Set (Finset Site)) (ψ : ∀ Λ : Finset Site, Configuration k Λ → ℂ),
    UniformlyA1Admissible k I ψ →
  ∀ D : Finset Site → Finset Site, (∀ Λ, D Λ ⊆ Λ) →
  ∀ V : ∀ Λ : Finset Site, ℝ → Matrix (Configuration k Λ) (Configuration k Λ) ℂ,
    (∀ Λ, IsPropagator (restrictedGenerator Φ Λ (D Λ)) (V Λ)) →
  ∀ s ∈ Set.Icc (0 : ℝ) 1,
    UniformlyA1Admissible k I (fun Λ => V Λ s *ᵥ ψ Λ) ∧
    UniformlyA1Admissible k I (fun Λ => (V Λ s)ᴴ *ᵥ ψ Λ)

def SamePhase (k : ℕ) (I : Set (Finset Site))
    (ψ φ : ∀ Λ : Finset Site, Configuration k Λ → ℂ) : Prop :=
  UniformlyA1Admissible k I ψ ∧ UniformlyA1Admissible k I φ ∧
  ∃ Φ : Interaction k, IsQuasiLocal Φ ∧ IsA1Preserving Φ ∧
    (∀ Λ, ∃ U, IsPropagator (restrictedGenerator Φ Λ Λ) U) ∧
    ∀ U : ∀ Λ : Finset Site, ℝ → Matrix (Configuration k Λ) (Configuration k Λ) ℂ,
      (∀ Λ, IsPropagator (restrictedGenerator Φ Λ Λ) (U Λ)) →
      ∀ Λ ∈ I, vecMulVec (U Λ 1 *ᵥ ψ Λ) (star (U Λ 1 *ᵥ ψ Λ)) = vecMulVec (φ Λ) (star (φ Λ))

def box (L : ℕ) : Finset Site :=
  Finset.Ico (0 : ℤ) (100 * L) ×ˢ Finset.Ico (0 : ℤ) (100 * L)

def centralSquare (L : ℕ) : Finset Site :=
  (box L).filter fun x =>
    45 * (L : ℤ) ≤ x.1 ∧ x.1 < 55 * L ∧ 45 * (L : ℤ) ≤ x.2 ∧ x.2 < 55 * L

def leftHalf (L : ℕ) : Finset Site :=
  (centralSquare L).filter fun x => x.1 < 50 * L

def lowerRightQuarter (L : ℕ) : Finset Site :=
  (centralSquare L).filter fun x => 50 * (L : ℤ) ≤ x.1 ∧ x.2 < 50 * L

def upperRightQuarter (L : ℕ) : Finset Site :=
  (centralSquare L).filter fun x => 50 * (L : ℤ) ≤ x.1 ∧ 50 * (L : ℤ) ≤ x.2

def leftEdgeNeighbour (L : ℕ) : Site := (45 * L - 1, 50 * L)

noncomputable def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

noncomputable def qubitsPerSite (η : ℝ) : ℕ :=
  let r := ((1 - (3 : ℝ) ^ (-η)) / (1 + (3 : ℝ) ^ (-η))) ^ 2
  2 * (⌊Real.pi / Real.sqrt (3 / 4 * r ^ 2 / (1 - r + r ^ 2))⌋₊ + 1)

namespace Statements

/-- R0296 Within one phase of uniformly A1-admissible states on ℤ², the finite-replica phases
  Z_{a,b}/|Z_{a,b}| approximate any continuous function and return to 1 when one site is added: for
  every real η > 0, with r = ((1 − 3^(−η))/(1 + 3^(−η)))², θ = √(3r²/(4(1 − r + r²))) and k = 2⌊π/θ⌋
  + 2, which is 28 for η = 1, and for every continuous map f from [η, ∞)² to the unit circle there
  are unit vectors R_L and Ψ_L (L ≥ 1) of k qubits per site on the boxes Λ_L = {0, …, 100L − 1}²
  with the following properties, where ρ_X is the marginal on the qubits of the sites in X, ρ^a is
  defined by functional calculus, S is the von Neumann entropy, d is the ℓ¹ distance, ‖·‖ the
  operator norm, A_L, B_L and C_L are the left half, the lower right quarter and the upper right
  quarter of the square {45L, …, 55L − 1}², P_L = (45L − 1, 50L) and Z_{a,b}(ψ; A, B, C) = ⟨ψ,
  (ρ_{AB}^a ⊗ 1)(ρ_{BC}^b ⊗ 1)ψ⟩: both families are uniformly A1-admissible, that is, there are c >
  0 and a real polynomial p with 0 ≤ S(ρ_{BC}) + S(ρ_{CD}) − S(ρ_B) − S(ρ_D) ≤ p(|C|)e^{−cℓ} for
  every L ≥ 1, all pairwise disjoint B, C, D ⊆ Λ_L and every real ℓ ≥ 0 with d(x, y) ≥ ℓ for all x ∈
  C and y ∈ Λ_L ∖ (B ∪ C ∪ D); they are in the same phase, that is, there are Hermitian operators
  Φ_Λ(s, Z) on the qubits of every finite Λ ⊂ ℤ², supported on Z ⊆ Λ and continuous in s ∈ [0, 1],
  such that for every q > 2 the numbers (1 + d(x, y))^q Σ_{Z ⊆ Λ, Z ∋ x, y} ‖Φ_Λ(s_Z, Z)‖ are
  bounded uniformly in Λ, x, y ∈ Λ and s_Z ∈ [0, 1], the equation U′(s) = −i Σ_{Z ⊆ Λ} Φ_Λ(s, Z)
  U(s) on [0, 1] with U(0) = 1 has a solution for every Λ, every solution maps R_L to Ψ_L up to a
  phase at s = 1, and for every uniformly A1-admissible family of unit vectors ψ_Λ indexed by any
  set of finite volumes, every choice of D(Λ) ⊆ Λ and all solutions V_Λ of the same equation with
  the sum restricted to Z ⊆ D(Λ), the families V_Λ(s)ψ_Λ and V_Λ(s)*ψ_Λ are uniformly A1-admissible
  for every s ∈ [0, 1]; Z_{a,b}(R_L; A_L, B_L, C_L) is a positive real for all L ≥ 1 and a, b > 0;
  for every compact K ⊆ [η, ∞)² and ε > 0 there is L₀ such that Z_{a,b}(Ψ_L; A_L, B_L, C_L) ≠ 0 and
  |Z_{a,b}(Ψ_L; A_L, B_L, C_L)/|Z_{a,b}(Ψ_L; A_L, B_L, C_L)| − f(a, b)| ≤ ε for all L ≥ L₀ and (a,
  b) ∈ K; and Z_{a,b}(Ψ_L; A_L ∪ {P_L}, B_L, C_L) is a positive real for all L ≥ 1 and a, b > 0 -/
def UniformA1PhaseApproximation : Prop :=
  qubitsPerSite 1 = 28 ∧
  ∀ η : ℝ, 0 < η → ∀ f : ℝ × ℝ → ℂ,
    ContinuousOn f (Set.Ici η ×ˢ Set.Ici η) → (∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) →
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (qubitsPerSite η) Λ → ℂ,
      SamePhase (qubitsPerSite η) (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
      (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
        (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) a b).im = 0 ∧
        0 < (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) a b).re) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ici η ×ˢ Set.Ici η → ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x ∈ K,
          renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
              (upperRightQuarter L) x.1 x.2 ≠ 0 ∧
          ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
              (upperRightQuarter L) x.1 x.2) - f x‖ ≤ ε) ∧
      (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
        (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) a b).im = 0 ∧
        0 < (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) a b).re)

end Statements

end B0122
