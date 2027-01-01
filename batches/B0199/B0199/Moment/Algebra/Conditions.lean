module

public import B0199.Moment.Algebra.Defs
public import B0198.Cohomology.Defs
public import B0198.Sums.Defs
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

noncomputable section

namespace B0199.Moment.Algebra

open Finset Filter Topology B0198.Cohomology

def OperatorCoefficients : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)),
    Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0 → IsZStableLattice Z T →
    T.map Z.toAddMonoidHom = T ∧ Function.Bijective ⇑(Z - 1) ∧
    (∃ u : Module.End ℚ_[p] (SpaceP p n), T.map u.toAddMonoidHom = T ∧
      Function.Bijective ⇑u ∧ Commute u Z ∧ (Z - 1) ^ (p - 1) = (p : ℚ_[p]) • u) ∧
    (p - 1 ∣ n) ∧ ∀ k : ℕ, Nat.card (T ⧸ lamPow Z T k) = p ^ (k * n / (p - 1))

def LevelPairingLaws : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)),
    Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0 → IsZStableLattice Z T →
    (∀ x y, β (Z x) (Z y) = β x y) → (∀ x ∈ T, ∀ y ∈ T, ‖β x y‖ ≤ 1) →
    (∀ i j x y, i ≤ j → levelPairing β Z j (((Z - 1) ^ (j - i)) x) y = levelPairing β Z i x y) ∧
    (∀ j x y x' y', x ∈ T → y ∈ T → x' ∈ lamPowSet Z T j → y' ∈ lamPowSet Z T j →
      levelPairing β Z j (x + x') (y + y') = levelPairing β Z j x y) ∧
    (∀ j x y, levelPairing β Z j (Z x) (Z y) = levelPairing β Z j x y) ∧
    (∀ j, j ≤ p - 1 → ∀ x ∈ T, ∀ y ∈ T, p • levelPairing β Z j x y = 0) ∧
    (∀ x y, levelPairing β Z 2 ((Z - 1) x) y = levelPairing β Z 1 x y) ∧
    ((∃ x ∈ T, ∃ y ∈ T, levelPairing β Z 1 x y ≠ 0) →
      ∃ x ∈ T, ∃ y ∈ T, levelPairing β Z 2 x y ≠ 0) ∧
    ∀ s : ℤ, (∀ x y, β y x = s • β x y) →
      ∀ x ∈ T, ∀ y ∈ T, levelPairing β Z 1 y x = (-s) • levelPairing β Z 1 x y

def AffineLinearization : Prop :=
  ∀ (G : Type) [Group G] (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (ρ ρ₁ : G → M →ₗ[R] M), (∀ g h, ρ (g * h) = ρ g ∘ₗ ρ h) →
    (∀ g h, ρ₁ (g * h) = ρ g ∘ₗ ρ₁ h + ρ₁ g ∘ₗ ρ h) →
    ∀ (v y y₀ : G → M) (χ χ₀ : G → R), (∀ g h, χ (g * h) = χ g + χ h) →
    (∀ g h, χ₀ (g * h) = χ₀ g + χ₀ h) →
    IsLevelTwoCocycle ρ ρ₁ χ v y → IsLevelTwoCocycle ρ ρ₁ χ₀ v y₀ →
    (∀ g h, v (g * h) = v g + ρ g (v h)) ∧
    (∀ g h, y (g * h) - χ (g * h) • v (g * h) =
      (y g - χ g • v g) + ρ g (y h - χ h • v h) + ρ₁ g (v h) - χ h • v g) ∧
    IsCocycleFor (affineAction ρ v)
      (fun g => (y g - χ g • v g - (y₀ g - χ₀ g • v g), χ g - χ₀ g)) ∧
    ∀ g h x, affineAction ρ v (g * h) x = affineAction ρ v g (affineAction ρ v h x)

def LocalTameCondition : Prop :=
  ∀ (G : Type) [Group G] (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (ρ ρ₁ : G → M →ₗ[R] M) (τ φ : G), Subgroup.closure {τ, φ} = ⊤ →
    (∀ g h, ρ (g * h) = ρ g ∘ₗ ρ h) → ρ 1 = LinearMap.id →
    (∀ g h, ρ₁ (g * h) = ρ g ∘ₗ ρ₁ h + ρ₁ g ∘ₗ ρ h) →
    ρ τ = LinearMap.id → ρ₁ τ = 0 →
    ∀ (v y : G → M) (χ : G → R) (γ : Rˣ), (∀ g h, χ (g * h) = χ g + χ h) → χ τ = γ →
    IsLevelTwoCocycle ρ ρ₁ χ v y → v τ = 0 →
    ((∃ s w : M, ∀ g, v g = ρ g s - s ∧ y g = ρ g w - w + ρ₁ g s + χ g • ρ g s) ↔
      ∃ s : M, v φ = ρ φ s - s ∧
        y φ - χ φ • v φ - ρ₁ φ s - χ φ • s ∈ LinearMap.range (ρ φ - LinearMap.id) ∧
        y τ - χ τ • v τ = (γ : R) • s) ∧
    ∀ x : M, (∀ s, ρ φ s - s ≠ x) ∨
      ∃ s₀, ∀ s, ρ φ s - s = x ↔ s - s₀ ∈ LinearMap.ker (ρ φ - LinearMap.id)

def SquareZeroForm : Prop :=
  ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (P : Type) [Fintype P]
    [DecidableEq P] (b : M →ₗ[R] M →ₗ[R] R) (ρ : M →ₗ[R] M) (κ σ : R) (η : P → R),
    (∀ x y, b (ρ x) (ρ y) = κ * b x y) → (∀ x y, b y x = σ * b x y) →
    ∀ X Y : Finset P → M,
      betaR b (sqAct ρ η X) (sqAct ρ η Y) = κ * betaR b X Y ∧
      betaR b Y X = σ * (-1) ^ Fintype.card P * betaR b X Y

def FormPreservingExtension : Prop :=
  ∀ (G : Type) [Group G] (R : Type) [CommRing R] [Invertible (2 : R)] (M : Type)
    [AddCommGroup M] [Module R M] (β : M →ₗ[R] M →ₗ[R] R) (ρ : G → M →ₗ[R] M) (κ : G → R)
    (F : G → M), (∀ x y, β x y = β y x) → (∀ g x y, β (ρ g x) (ρ g y) = κ g * β x y) →
    (∀ g h, ρ (g * h) = ρ g ∘ₗ ρ h) → ρ 1 = LinearMap.id →
    (∀ g h, κ (g * h) = κ g * κ h) → κ 1 = 1 → (∀ g h, F (g * h) = F g + ρ g (F h)) →
    (∀ g h X, xiAction β (ρ (g * h)) (κ (g * h)) (F (g * h)) X =
      xiAction β (ρ g) (κ g) (F g) (xiAction β (ρ h) (κ h) (F h) X)) ∧
    (∀ X, xiAction β (ρ 1) (κ 1) (F 1) X = X) ∧
    ∀ g X X', xiForm β (xiAction β (ρ g) (κ g) (F g) X) (xiAction β (ρ g) (κ g) (F g) X') =
      κ g * xiForm β X X'

def MergingRules : Prop :=
  ∀ (G : Type) [Group G] (R : Type) [CommRing R] [Invertible (2 : R)] (M : Type)
    [AddCommGroup M] [Module R M] (β : M →ₗ[R] M →ₗ[R] R) (ρ : G → M →ₗ[R] M) (κ : G → R)
    (F Y : G → M) (α u : G → R), (∀ g h, F (g * h) = F g + ρ g (F h)) →
    ((∀ g h, (α (g * h), Y (g * h) - u (g * h) • F (g * h), -u (g * h)) =
        (α g, Y g - u g • F g, -u g) +
          xiAction β (ρ g) (κ g) (F g) (α h, Y h - u h • F h, -u h)) ↔
      ∀ g h, u (g * h) = u g + u h ∧ Y (g * h) = Y g + ρ g (Y h) + u g • ρ g (F h) ∧
        α (g * h) = α g + κ g * α h - β (F g) (ρ g (Y h) - u h • ρ g (F h)) +
          ⅟2 * u h * β (F g) (F g))

def CochainIdentity : Prop :=
  ∀ (R : Type) [CommRing R] [Invertible (2 : R)] (M : Type) [AddCommGroup M] [Module R M]
    (β : M →ₗ[R] M →ₗ[R] R), (∀ x y, β x y = β y x) →
    ∀ (f Y Z : Fin 3 → M) (α u v : Fin 3 → R),
      let dat : Fin 3 → CochainDatum R M := fun i => ⟨f i, Y i, Z i, α i, u i, v i⟩
      H₀ β (dat 1) (dat 2) - H₀ β (merge β (dat 0) (dat 1)) (dat 2) +
          H₀ β (dat 0) (merge β (dat 1) (dat 2)) - H₀ β (dat 0) (dat 1) =
        β (u 0 • Z 1 + v 0 • Y 1 + (u 0 * v 0) • f 1) (f 2)

def BooleanCoefficients : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (S : Type) [Fintype S] [DecidableEq S],
    Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0 → IsZStableLattice Z T →
    (∀ X Y : Cube S → SpaceP p n, (∀ ε, X ε ∈ T) → (∀ ε, Y ε ∈ T) →
      NormalisedB Z T X → NormalisedB Z T Y →
      NormalisedB Z T (X + Y) ∧ residueB Z T (X + Y) = residueB Z T X + residueB Z T Y) ∧
    ∀ (A : Module.End ℚ_[p] (SpaceP p n)) (w : S → Polynomial ℤ),
      (∀ x ∈ T, A x ∈ T) → Commute A Z →
      ∀ X : Cube S → SpaceP p n, (∀ ε, X ε ∈ T) → NormalisedB Z T X →
        (∀ ε, cubeOperator Z A w ε (X ε) ∈ T) ∧
        NormalisedB Z T (fun ε => cubeOperator Z A w ε (X ε)) ∧
        residueB Z T (fun ε => cubeOperator Z A w ε (X ε)) =
          sqAct (residueOp Z T A) (fun s => (w s).eval 1) (residueB Z T X)

def BooleanExpansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)) (S : Type)
    [Fintype S] [DecidableEq S] (m : ℕ),
    Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0 → IsZStableLattice Z T →
    (∀ x y, β (Z x) (Z y) = β x y) → (∀ x ∈ T, ∀ y ∈ T, ‖β x y‖ ≤ 1) →
    3 ≤ m → Fintype.card S = m →
    ∀ X Y : Cube S → SpaceP p n, (∀ ε, X ε ∈ T) → (∀ ε, Y ε ∈ T) →
      (HighB Z T m X → HighB Z T m Y → topPairing β Z m X Y = 0) ∧
      (NormalisedB Z T X → HighB Z T m X → NormalisedB Z T Y →
        topPairing β Z m X Y = betaS β Z T (highPart (m - 1) (residueB Z T X)) (residueB Z T Y))

def ReplacementOdd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)) (S : Type)
    [Fintype S] [DecidableEq S] (m : ℕ) (G : Type) (A₀ B₀ : S),
    Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0 → IsZStableLattice Z T →
    (∀ x y, β (Z x) (Z y) = β x y) → (∀ x ∈ T, ∀ y ∈ T, ‖β x y‖ ≤ 1) →
    3 ≤ m → Fintype.card S = m → A₀ ≠ B₀ →
    ∀ (A : G → Module.End ℚ_[p] (SpaceP p n)) (w : G → S → Polynomial ℤ)
      (C C' Cl : G → Cube S → SpaceP p n),
      (∀ g, ∀ x ∈ T, A g x ∈ T) → (∀ g, Commute (A g) Z) →
      (∀ g ε, C g ε ∈ T ∧ C' g ε ∈ T ∧ Cl g ε ∈ T) →
      (∀ g, NormalisedB Z T (C g) ∧ NormalisedB Z T (C' g) ∧ NormalisedB Z T (Cl g)) →
      (∀ g, HighB Z T m (C g - Cl g) ∧ HighB Z T m (C g - C' g)) →
      (∀ g, residueB Z T (C g) (univ \ {B₀}) = residueB Z T (C' g) (univ \ {B₀}) ∧
        residueB Z T (C g) (univ \ {A₀}) = residueB Z T (C' g) (univ \ {A₀})) →
      (∀ g J, ¬ ({A₀, B₀} ⊆ J) → residueB Z T (C g) J = residueB Z T (C' g) J) ∧
      ∀ g h,
        topPairing β Z m (C g - Cl g) (fun ε => cubeOperator Z (A g) (w g) ε (C h ε)) -
            topPairing β Z m (C' g - Cl g) (fun ε => cubeOperator Z (A g) (w g) ε (C' h ε)) =
          betaS β Z T (residueB Z T (C g) - residueB Z T (C' g))
            (sqAct (residueOp Z T (A g)) (fun s => (w g s).eval 1) (residueB Z T (C h)))

def RelationErrorTame : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [TotallyDisconnectedSpace G] (φ τ : G) (q : ℕ), (q : ZMod p) = 1 →
      φ * τ = τ ^ q * φ → HasTameCoordinatesP p φ τ →
      (∀ c d : G → G → ZMod p,
        relationError φ τ q (c + d) = relationError φ τ q c + relationError φ τ q d) ∧
      (∀ b : G → ZMod p, relationError φ τ q (fun g h => b g + b h - b (g * h)) = 0) ∧
      (∃ u v : G → ZMod p, IsLocallyConstant u ∧ IsLocallyConstant v ∧
        (∀ a b : ℕ, u (τ ^ a * φ ^ b) = b ∧ v (τ ^ a * φ ^ b) = a) ∧
        CentralCocycle (fun g h => u g * v h) ∧
        relationError φ τ q (fun g h => u g * v h) = 1 ∧
        ∀ c : G → G → ZMod p, CentralCocycle c →
          CentralBoundary (fun g h => c g h - relationError φ τ q c * (u g * v h))) ∧
      ∀ c : G → G → ZMod p, CentralCocycle c →
        (CentralBoundary c ↔ relationError φ τ q c = 0)) ∧
    ∀ (G : Type) [Group G] (X Y : Type) [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
      [Module (ZMod p) Y] (ρX : G → X →ₗ[ZMod p] X) (ρY : G → Y →ₗ[ZMod p] Y)
      (P : X →ₗ[ZMod p] Y →ₗ[ZMod p] ZMod p) (φ τ : G) (q : ℕ), (q : ZMod p) = 1 →
      φ * τ = τ ^ q * φ → (∀ g h, ρX (g * h) = ρX g ∘ₗ ρX h) →
      (∀ g h, ρY (g * h) = ρY g ∘ₗ ρY h) → ρX 1 = LinearMap.id → ρY 1 = LinearMap.id →
      ρX τ = LinearMap.id → ρY τ = LinearMap.id →
      ∀ (x : G → X) (y : G → Y), (∀ g h, x (g * h) = x g + ρX g (x h)) →
        (∀ g h, y (g * h) = y g + ρY g (y h)) →
        relationError φ τ q (fun g h => P (x g) (ρY g (y h))) = P (x φ) (y τ) - P (x τ) (y φ)

def EndpointLocalValues : Prop :=
  ∀ (G : Type) [Group G] (R : Type) [CommRing R] [Invertible (2 : R)] (V : Type)
    [AddCommGroup V] [Module R V] (S : Type) [Fintype S] [DecidableEq S]
    (b : V →ₗ[R] V →ₗ[R] R) (A B : S) (c₁ : R) (τ φ : G) (q : ℕ), A ≠ B → (q : R) = 1 →
    ∀ (C : G → Finset S → V) (yl zl : G → V) (η : G → S → R) (α : G → R),
    let P := univ \ {A, B}
    let ω := localTerm b A B c₁ C yl zl η α
    ((∀ g, η g A = 0 ∧ η g B = 0 ∧ α g = 0) →
      (∀ g J, J ⊆ P → C g (insert A J) = 0 ∧ C g (insert B J) = 0) →
      (∀ J, J ⊆ P → C τ J = 0) → (∀ i J, J ⊆ P → C (τ ^ i) (insert A (insert B J)) = 0) →
      relationError φ τ q ω = 0) ∧
    (∀ (e γ : R) (s : V), (∀ g, ∀ x ∈ P, η g x = 0) → (∀ g, η g B = 0) →
      (∀ g J, J ⊆ P → C g J = 0) →
      (∀ J, J ⊆ P → C τ (insert A J) = if J = ∅ then (e * γ) • s else 0) →
      (∀ i J, J ⊆ P → C (τ ^ i) (insert B J) = 0) →
      (∀ i, C (τ ^ i) (univ \ {B}) = 0 ∧ yl (τ ^ i) = 0 ∧ zl (τ ^ i) = 0) →
      zl φ = 0 → relationError φ τ q ω = 0) ∧
    ∀ (σ e γ : R) (s : V), (∀ x y, b y x = σ * b x y) → (-1) ^ (Fintype.card S - 2) * σ = 1 →
      (∀ g, ∀ x ∈ P, η g x = 0) → (∀ g, η g A = 0) → η τ B = e * γ →
      (∀ g J, J ⊆ P → C g J = 0) →
      (∀ J, J ⊆ P → C τ (insert B J) = if J = ∅ then (e * γ) • s else 0) →
      (∀ J, J ⊆ P → C (τ ^ q) (insert B J) = C τ (insert B J)) →
      (∀ i J, J ⊆ P → C (τ ^ i) (insert A J) = 0) → (∀ i, α (τ ^ i) = 0) →
      (∀ i, C (τ ^ i) (univ \ {A}) = 0 ∧ yl (τ ^ i) = 0 ∧ zl (τ ^ i) = 0) →
      yl φ = 0 →
      relationError φ τ q ω = -2 * c₁ * e * xiForm (restrictedPair b P)
        (α φ, faceComponent (C φ) {A} - η φ A • C φ, -η φ A) (0, Pi.single ∅ (γ • s), -γ)

def BoxDivisibilityCore : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (S : Type) [Fintype S] [DecidableEq S] (G : Type) [Mul G]
    (N : ℕ), Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0 → IsZStableLattice Z T →
    (∀ (A : Module.End ℚ_[p] (SpaceP p n)) (w : S → Polynomial ℤ) (X : Cube S → SpaceP p n)
      (J : Finset S),
      mobius (fun ε => cubeOperator Z A w ε (X ε)) J =
        ∑ K ∈ J.powerset, ∑ K' ∈ J.powerset with K ∪ K' = J,
          (A * Polynomial.aeval Z (∏ s ∈ K, (Polynomial.X - 1) * w s)) (mobius X K')) ∧
    ∀ (A : G → Module.End ℚ_[p] (SpaceP p n)) (w : G → S → Polynomial ℤ)
      (c : Cube S → G → SpaceP p n),
      (∀ g, ∀ x ∈ T, A g x ∈ T) → (∀ g, Commute (A g) Z) → (∀ ε g, c ε g ∈ T) →
      (∀ ε g h, c ε (g * h) - c ε g - cubeOperator Z (A g) (w g) ε (c ε h) ∈
        lamPowSet Z T N) →
      (∀ J : Finset S, J.Nonempty → ∀ g, mobius (fun ε => c ε g) J ∈ lamPowSet Z T 1) →
      (∀ (J : Finset S) (j : ℕ), 1 ≤ j → j < J.card → j < N →
        (∀ g, mobius (fun ε => c ε g) J ∈ lamPowSet Z T j) →
        (∀ g h, (lamInv Z ^ j) (mobius (fun ε => c ε (g * h)) J) -
            (lamInv Z ^ j) (mobius (fun ε => c ε g) J) -
            A g ((lamInv Z ^ j) (mobius (fun ε => c ε h) J)) ∈ lamPowSet Z T 1) →
        ∀ g, mobius (fun ε => c ε g) J ∈ lamPowSet Z T (j + 1)) →
      ∀ J : Finset S, J.card ≤ N → ∀ g, mobius (fun ε => c ε g) J ∈ lamPowSet Z T J.card

def DefectDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (S : Type) [Fintype S] [DecidableEq S] (G : Type) [Mul G],
    Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0 → IsZStableLattice Z T →
    ∀ (A : G → Module.End ℚ_[p] (SpaceP p n)) (w : G → S → Polynomial ℤ)
      (c : Cube S → G → SpaceP p n),
      (∀ g, ∀ x ∈ T, A g x ∈ T) → (∀ g, Commute (A g) Z) → (∀ ε g, c ε g ∈ T) →
      (∀ g, mobius (fun ε => c ε g) univ = 0) →
      (∀ J : Finset S, J ≠ univ → ∀ g, mobius (fun ε => c ε g) J ∈ lamPowSet Z T J.card) →
      (∀ g h, mobius (fun ε => c ε (g * h) - c ε g - cubeOperator Z (A g) (w g) ε (c ε h)) univ ∈
        lamPowSet Z T (Fintype.card S)) ∧
      ∀ N, N ≤ Fintype.card S →
        (∀ ε, ε ≠ (fun _ => true) → ∀ g h,
          c ε (g * h) - c ε g - cubeOperator Z (A g) (w g) ε (c ε h) ∈ lamPowSet Z T N) →
        ∀ g h, c (fun _ => true) (g * h) - c (fun _ => true) g -
          cubeOperator Z (A g) (w g) (fun _ => true) (c (fun _ => true) h) ∈ lamPowSet Z T N

def PrefixUniquenessAbstract : Prop :=
  (∀ (G : Type) [Group G] (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]
    (P : Type) [DecidableEq P] (ρ : G → V →ₗ[R] V) (η : G → P → R) (E : Submodule R (G → V)),
    (∀ δ ∈ E, (∀ g h, δ (g * h) = δ g + ρ g (δ h)) → δ = 0) →
    ∀ F F' : G → Finset P → V,
      (∀ g h, F (g * h) = F g + sqAct (ρ g) (η g) (F h)) →
      (∀ g h, F' (g * h) = F' g + sqAct (ρ g) (η g) (F' h)) →
      (∀ g, F g ∅ = F' g ∅) →
      (∀ J : Finset P, J.Nonempty → (fun g => F g J) ∈ E ∧ (fun g => F' g J) ∈ E) → F = F') ∧
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (S : Type) [Fintype S] [DecidableEq S] (G : Type) [Mul G]
    (N : ℕ), Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0 → IsZStableLattice Z T →
    ∀ (A : G → Module.End ℚ_[p] (SpaceP p n)) (w : G → S → Polynomial ℤ)
      (c : Cube S → G → SpaceP p n),
      (∀ g, ∀ x ∈ T, A g x ∈ T) → (∀ g, Commute (A g) Z) → (∀ ε g, c ε g ∈ T) →
      (∀ g, NormalisedB Z T (fun ε => c ε g)) →
      (∀ ε g h, c ε (g * h) - c ε g - cubeOperator Z (A g) (w g) ε (c ε h) ∈
        lamPowSet Z T N) →
      ∀ g h (J : Finset S), J.card < N →
        residueB Z T (fun ε => c ε (g * h)) J = residueB Z T (fun ε => c ε g) J +
          sqAct (residueOp Z T (A g)) (fun s => (w g s).eval 1) (residueB Z T (fun ε => c ε h)) J

def SeparatingElement : Prop :=
  ∀ (R : Type) [CommRing R] [Invertible (2 : R)] (V : Type) [AddCommGroup V] [Module R V]
    (P : Type) [Fintype P] [DecidableEq P] (b : V →ₗ[R] V →ₗ[R] R) (γ : P → R)
    (γA γB : R) (sA sB : V) (L : List P), L ≠ [] → L.Nodup → (∀ i, i ∈ L) →
    let β := restrictedPair b (univ : Finset P)
    let σ : P → R × (Finset P → V) × R → R × (Finset P → V) × R := fun i =>
      xiAction β (sqActLinear LinearMap.id (Pi.single i (γ i))) 1 0
    let prodOp := fun x => L.foldr (fun i y => σ i y - y) x
    prodOp (0, Pi.single ∅ (γA • sA), -γA) = (0, Pi.single univ (((∏ i, γ i) * γA) • sA), 0) ∧
    xiForm β (prodOp (0, Pi.single ∅ (γA • sA), -γA)) (0, Pi.single ∅ (γB • sB), -γB) =
      (∏ i, γ i) * γA * γB * b sA sB ∧
    ∀ f : P → R × (Finset P → V) × R → R × (Finset P → V) × R, (∀ i, f i 0 = 0) →
      ∀ j ∈ L, f j = id → ∀ x, L.foldr (fun i y => f i y - y) x = 0

def MatchingOdd : Prop :=
  ∀ {k I Γ M D : Type} [Field k] [DecidableEq I] [Group Γ] [AddCommGroup M] [Module k M]
    [Fintype D]
    (m : I → M) (ρ : Γ → M → M) (κ : Γ → k) (γ : I → k) (φ : I → D → M →ₗ[k] k)
    (far : I → I → Prop) (Λ : Finset (I → D)),
    (∀ g h, κ (g * h) = κ g * κ h) → κ 1 = 1 → (∀ i, γ i ≠ 0) →
    (∀ i, Function.Injective (φ i)) →
    (∀ a ∈ Λ, ∀ i j, far i j → ∀ g, matchingForm m ρ κ γ φ a i j g = 0) →
    (∀ a i j g, matchingForm m ρ κ γ φ a j i g = κ g * matchingForm m ρ κ γ φ a i j g⁻¹) ∧
    ∀ S : Finset I, orbitSpan (k := k) m ρ S = ⊤ →
      (∀ T : Finset I, orbitSpan (k := k) m ρ T = ⊤ →
        (∀ j, (∀ i ∈ S, far i j) ∨ (∀ i ∈ T, far i j)) →
        (∀ a ∈ Λ, ∀ a' ∈ Λ, (∀ i ∈ S ∪ T, a i = a' i) → a = a') ∧
        Λ.card ≤ Fintype.card D ^ (S.card + T.card)) ∧
      ∀ N : Finset I, (∀ j, j ∉ N → ∀ i ∈ S, far i j) →
        Λ.card ≤ Fintype.card D ^ (S.card + N.card)

def PowerTruncation : Prop :=
  ∀ (p : ℕ), 1 ≤ p → ∀ d n : ℕ, (n = 0 ∨ ∃ i ≤ d, n = p ^ i) →
    indicatorR (0 < n) = 1 - ∏ i : Fin (d + 1), (1 - (n : ℝ) / (p : ℝ) ^ i.val) ∧
    ∀ (T : Type) [Fintype T] (P : T → Prop), Fintype.card T ≤ p ^ d →
      (n : ℝ) = ∑ t, indicatorR (P t) →
      let w := fun (i : Fin (d + 1)) (t : Option T) =>
        t.elim (1 : ℝ) fun _ => -(1 / (p : ℝ) ^ i.val)
      indicatorR (0 < n) = 1 - ∑ f : Fin (d + 1) → Option T,
        ∏ i, w i (f i) * (f i).elim 1 (fun t => indicatorR (P t)) ∧
      (∑ f : Fin (d + 1) → Option T, |∏ i, w i (f i)|) ≤ (1 + (p : ℝ) ^ d) ^ (d + 1)

def StepDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω I : ℝ → Type) [∀ X, Fintype (Ω X)] (P : ∀ X, Ω X → Prop)
    (s : ℕ → ℕ → ∀ X, Finset (I X)) (z : ZMod p → ℕ → ℕ → ∀ X, I X → ℂ) (N : ℝ → ℝ)
    (K C : ℝ),
    (∀ᶠ X in atTop, 0 < N X) →
    (∀ R ≥ 1, ∀ᶠ X in atTop, ((s R 0 X).card : ℝ) ≤ K * (R : ℝ) ^ 2 * N X) →
    (∀ R ≥ 1, ∀ l, upperBoundR (fun X => eventCount P X / N X - (s R l X).card / N X)
      (C / R)) →
    (∀ R l X, s R (l + 1) X ⊆ s R l X) →
    (∀ R l X i c, ‖z c R l X i‖ ≤ 1 ∧ z 0 R l X i = 1 ∧ (i ∈ s R (l + 1) X → z c R l X i = 1)) →
    (∀ R l X i, ∃ w : ℂ, w ^ p = 1 ∧ ∀ c, z c R l X i = w ^ c.val) →
    (∀ R ≥ 1, ∀ l, ∀ c ≠ 0,
      Tendsto (fun X => ‖∑ i ∈ s R l X, z c R l X i‖ / N X) atTop (𝓝 0)) →
    Tendsto (fun X => eventCount P X / N X) atTop (𝓝 0)

def ScaledRestrictedMoments : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω : ℝ → Type) [∀ X, Fintype (Ω X)] (P G : ∀ X, Ω X → Prop)
    (r : ∀ X, Ω X → ℕ) (b N : ℝ → ℝ) (h : ℕ),
    (∀ᶠ X in atTop, 0 < N X) → Tendsto (fun X => eventCount P X / N X) atTop (𝓝 0) →
    Tendsto b atTop atTop →
    (∃ D : ℝ, ∀ᶠ X in atTop,
      eventCount (fun X x => ¬ G X x) X / N X * b X ^ (2 * h + 1) ≤ D) →
    (∃ D : ℝ, ∀ᶠ X in atTop,
      (∑ x, (1 + (r X x : ℝ)) ^ (2 * h)) / N X ≤ D * (1 + b X) ^ (2 * h)) →
    (∃ D : ℝ, ∀ᶠ X in atTop,
      (∑ x, (p : ℝ) ^ ((r X x : ℝ) / (p - 1)) * indicatorR (G X x ∧ P X x)) / N X ≤ D) →
    Tendsto (fun X => (∑ x, (1 + (r X x : ℝ)) ^ h * indicatorR (P X x)) / N X) atTop (𝓝 0)

end B0199.Moment.Algebra
