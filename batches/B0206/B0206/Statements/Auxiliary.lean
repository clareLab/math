module

public import B0206.Defs.Targets

@[expose] public section

namespace B0206.Auxiliary

noncomputable section

open B0206 B0206.Base B0206.Statements
open scoped ContDiff

def WNormIsNorm : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
    IsNormFun A → IsNormFun B → ∀ p : ℝ, 1 < p →
    IsNormFun (kNorm A B p) ∧
    (∀ f, Summable fun j : ℤ =>
      ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * kFun A B ((2 : ℝ) ^ (j : ℝ)) f) ^ p) ∧
    ∀ t f, 0 < t → 0 ≤ kFun A B t f ∧ kFun A B t f ≤ A f ∧ kFun A B t f ≤ t * B f

def CoupleEquivalence : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
    IsNormFun A → IsNormFun B → ∀ p : ℝ, 1 < p →
    (∀ (s : Finset ℤ) (f : ℤ → E), kNorm A B p (∑ j ∈ s, f j) ≤ kappa p * jSum A B p s f) ∧
    ∀ x : E, ∃ (s : Finset ℤ) (f : ℤ → E), x = ∑ j ∈ s, f j ∧ jSum A B p s f ≤ 3 * kNorm A B p x

def KDual : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
    IsNormFun A → IsNormFun B → ∀ t : ℝ, 0 < t → ∀ μ : Module.Dual ℝ E,
    kFun (dualOf A) (dualOf B) t μ = sSup ((fun f => μ f) '' {f | A f ≤ 1 ∧ B f ≤ t})

def CoupleDuality : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (A B : E → ℝ),
    IsNormFun A → IsNormFun B → ∀ p : ℝ, 1 < p → ∀ μ : Module.Dual ℝ E,
    (kappa p)⁻¹ * kNorm (dualOf B) (dualOf A) (conj p) μ ≤ dualOf (kNorm A B p) μ ∧
    dualOf (kNorm A B p) μ ≤ 3 * kNorm (dualOf B) (dualOf A) (conj p) μ

def EllOneEllInf : Prop :=
  ∀ (κ : Type) [Fintype κ] (Y : κ → Type) [∀ k, NormedAddCommGroup (Y k)]
    [∀ k, NormedSpace ℝ (Y k)] [∀ k, FiniteDimensional ℝ (Y k)] (w : κ → ℕ), (∀ k, 1 ≤ w k) →
    ∀ r : ℝ, 1 < r → ∀ x : ∀ k, Y k,
      (∑ k, (w k : ℝ) * ‖x k‖ ^ r) ^ (1 / r) ≤
        2 ^ (1 / r) *
          kNorm (fun y : ∀ k, Y k => ∑ k, (w k : ℝ) * ‖y k‖) (fun y => ⨆ k, ‖y k‖) r x

def ForestCoupleNorms : Prop :=
  ∀ T : NormedForest, IsNormFun T.normA ∧ IsNormFun T.normB ∧
    ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, IsNormFun (T.tensorA r n) ∧ IsNormFun (T.tensorB r n)

def ForestNormComparison : Prop :=
  ∀ T : NormedForest, T.TransferLE 2 → ∀ p : ℝ, 1 < p → ∀ f : T.Family,
    T.normB f ≤ 2 * T.wNorm p f ∧ T.wNorm p f ≤ 2 * kappa p * T.normA f

def PathVariationBounds : Prop :=
  ∀ T : NormedForest, T.TransferLE 2 → ∀ r : ℝ, 1 < r →
    ∃ V : ∀ n : ℕ, (Fin n → T.Family) → ℝ, (∀ n F, 0 ≤ V n F) ∧
      (∀ f : T.Family, V 1 (fun _ => f) ≤ 4 * T.wNorm r f) ∧
      (∀ n (F : Fin n → T.Family) (t : ℝ), 0 < t →
        kFun (T.tensorA r n) (T.tensorB r n) t F ≤ 4 * t ^ (1 - 1 / r) * V n F) ∧
      ∀ n (F : Fin n → T.Family), V n F ≤ (∑ i, V 1 (fun _ => F i) ^ r) ^ (1 / r)

def GreedyMarking : Prop :=
  ∀ (S : ForestShape) (P : Finset (S.Node × S.Node)) (t : ℝ),
    (∀ I ∈ P, S.IsAncestor I.1 I.2) →
    (∀ D ⊆ P, (D : Set (S.Node × S.Node)).PairwiseDisjoint (fun I => S.segment I.1 I.2) →
      (D.card : ℝ) < t) →
    ∃ M : Finset S.Node, (M.card : ℝ) < t ∧ ∀ I ∈ P, ∃ w ∈ M, w ∈ S.segment I.1 I.2

def ForestDuality : Prop :=
  ∀ T : NormedForest, T.TransferLE 2 → ∀ p : ℝ, 1 < p →
    (∀ μ, (kappa p)⁻¹ * T.circNorm (conj p) μ ≤ T.wDual p μ ∧
      T.wDual p μ ≤ 3 * T.circNorm (conj p) μ) ∧
    (∀ f, (kappa p)⁻¹ * T.wNorm (conj p) f ≤ T.circDual p f ∧
      T.circDual p f ≤ 3 * T.wNorm (conj p) f) ∧
    (∀ (s : ℝ) (n : ℕ), 1 < s → ∀ M : Fin n → T.DualFamily,
      (kappa p)⁻¹ * T.circTensor (conj p) (conj s) n M ≤ T.tensorWDual p s n M ∧
      T.tensorWDual p s n M ≤ 3 * T.circTensor (conj p) (conj s) n M) ∧
    (∀ (s : ℝ) (n : ℕ), 1 < s → ∀ F : Fin n → T.Family,
      (kappa p)⁻¹ * T.tensorW (conj p) (conj s) n F ≤ T.tensorCircDual p s n F ∧
      T.tensorCircDual p s n F ≤ 3 * T.tensorW (conj p) (conj s) n F)

def BlockVariationBounds : Prop :=
  ∀ T : NormedForest, T.TransferLE 2 → ∀ r : ℝ, 1 < r →
    ∃ V : ∀ n : ℕ, (Fin n → T.DualFamily) → ℝ, (∀ n M, 0 ≤ V n M) ∧
      (∀ μ : T.DualFamily, V 1 (fun _ => μ) ≤ 4 * T.circNorm r μ) ∧
      (∀ n (M : Fin n → T.DualFamily) (t : ℝ), 0 < t →
        kFun (T.dualTensorA r n) (T.dualTensorB r n) t M ≤ cCirc r * t ^ (1 - 1 / r) * V n M) ∧
      ∀ n (M : Fin n → T.DualFamily), V n M ≤ (∑ i, V 1 (fun _ => M i) ^ r) ^ (1 / r)

def DualCoupleNorms : Prop :=
  ∀ T : NormedForest, IsNormFun T.dualA ∧ IsNormFun T.dualB ∧
    ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, IsNormFun (T.dualTensorA r n) ∧ IsNormFun (T.dualTensorB r n)

def UltraproductExists : Prop :=
  ∀ (I : Type) (𝒰 : Ultrafilter I) (Z : I → Type) [∀ i, NormedAddCommGroup (Z i)]
    [∀ i, NormedSpace ℝ (Z i)] [∀ i, CompleteSpace (Z i)],
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (J : (∀ i, Z i) → Y),
      (∀ x y : ∀ i, Z i, (∃ M, ∀ i, ‖x i‖ ≤ M) → (∃ M, ∀ i, ‖y i‖ ≤ M) →
        J (x - y) = J x - J y) ∧
      (∀ x : ∀ i, Z i, (∃ M, ∀ i, ‖x i‖ ≤ M) →
        Filter.Tendsto (fun i => ‖x i‖) 𝒰 (nhds ‖J x‖)) ∧
      (∀ r s K : ℝ, 1 ≤ r → 1 ≤ s → (∀ i, MatrixBound (Z i) r s K) → MatrixBound Y r s K) ∧
      ∀ (N : ℕ) (K : ℝ), (∀ i, OrthoBound (Z i) N K) → OrthoBound Y N K

def MatrixPermanence : Prop :=
  (∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (W : Submodule ℝ Z) (r s K : ℝ) (n : ℕ),
      (MatrixBound Z r s K → MatrixBound W r s K) ∧ (OrthoBound Z n K → OrthoBound W n K)) ∧
  (∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (r s K : ℝ)
      (n : ℕ), 1 < r → 1 < s →
      (MatrixBound Z (conj s) (conj r) K → MatrixBound (StrongDual ℝ Z) r s K) ∧
      (OrthoBound Z n K ↔ OrthoBound (StrongDual ℝ Z) n K)) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (N : V → ℝ), IsNormFun N →
      ∀ (Y Z : Submodule ℝ V) (r s K : ℝ) (n : ℕ), Z ≤ Y → 1 ≤ r → 1 ≤ s →
      (MatrixBoundFun N r s K → MatrixBoundFun (quotNormOn N Y Z) r s K) ∧
      (OrthoBoundFun N n K → OrthoBoundFun (quotNormOn N Y Z) n K)) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (N : V → ℝ), IsNormFun N →
      ∀ (r s K : ℝ) (n : ℕ), 1 < r → 1 < s →
      (MatrixBoundFun N (conj s) (conj r) K → MatrixBoundFun (dualOf N) r s K) ∧
      (OrthoBoundFun N n K ↔ OrthoBoundFun (dualOf N) n K))

def TypeFromMatrix : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (K : ℝ),
    (∀ a : ℝ, 1 ≤ a → a ≤ 2 → MatrixBound Z a 2 K → TypeConst Z a K) ∧
    (∀ a : ℝ, 1 ≤ a → a ≤ 2 → MatrixBound Z a 4 K → TypeConst Z a (3 ^ (1 / 4 : ℝ) * K)) ∧
    (∀ b : ℝ, 2 ≤ b → MatrixBound Z 2 b K → CotypeConst Z b K) ∧
    (∀ b : ℝ, 2 ≤ b → MatrixBound Z (4 / 3) b K → CotypeConst Z b (3 ^ (1 / 4 : ℝ) * K))

def EuclidFromOrtho : Prop :=
  (∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (c₀ : ℝ), 0 < c₀ →
      (∀ N : ℕ, 1 ≤ N → OrthoBound Z N (c₀ * Real.logb 2 (N + 1))) →
      ∀ n : ℕ, 1 ≤ n → LocalEuclideanLE Z n (2 * c₀ * Real.logb 2 (n + 1))) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (N : V → ℝ), IsNormFun N →
      ∀ c₀ : ℝ, 0 < c₀ → (∀ m : ℕ, 1 ≤ m → OrthoBoundFun N m (c₀ * Real.logb 2 (m + 1))) →
      1 ≤ Module.finrank ℝ V →
      ∃ L : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), ∀ x,
        N x ≤ ‖L x‖ ∧ ‖L x‖ ≤ 2 * c₀ * Real.logb 2 (Module.finrank ℝ V + 1) * N x)

def EllTwoSum : Prop :=
  ∀ (J : Type) [DecidableEq J] (E : J → Type) [∀ j, NormedAddCommGroup (E j)]
    [∀ j, NormedSpace ℝ (E j)],
    (∀ (N : ℕ) (K : ℝ), (∀ j, OrthoBound (E j) N K) → OrthoBound (lp E 2) N K) ∧
    (∀ a T : ℝ, 1 ≤ a → a ≤ 2 → (∀ j, TypeConst (E j) a T) → TypeConst (lp E 2) a T) ∧
    (∀ b C : ℝ, 2 ≤ b → (∀ j, CotypeConst (E j) b C) → CotypeConst (lp E 2) b C) ∧
    (∀ j (x y : E j), ‖lp.single 2 j x - lp.single 2 j y‖ = ‖x - y‖) ∧
    (Countable J → (∀ j, FiniteDimensional ℝ (E j)) →
      TopologicalSpace.SeparableSpace (lp E 2) ∧ IsReflexive (lp E 2))

def AbelianCarnotEuclidean : Prop :=
  ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤),
    σ.step = 1 → ∃ (h : ℕ) (f : 𝔤 → EuclideanSpace ℝ (Fin h)), 1 ≤ h ∧
      ∀ x y, carnotCaratheodoryDist σ x y = ‖f x - f y‖

def EuclideanIntoCarnot : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ (𝔥 : Type) (_ : LieRing 𝔥) (_ : LieAlgebra ℝ 𝔥) (_ : FiniteDimensional ℝ 𝔥)
    (σ : Stratification 𝔥) (f : EuclideanSpace ℝ (Fin h) → 𝔥), 2 ≤ σ.step ∧
      ∀ x y, carnotCaratheodoryDist σ (f x) (f y) = ‖x - y‖

def HeisenbergLatticeFacts : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    IsMetricFn (fun g h : B0197.Statements.lattice k => (B0197.Statements.wordDist g h : ℝ)) ∧
    IsLocallyFiniteFn
      (fun g h : B0197.Statements.lattice k => (B0197.Statements.wordDist g h : ℝ)) ∧
    EmbedsInCarnotGroup
      (fun g h : B0197.Statements.lattice k => (B0197.Statements.wordDist g h : ℝ))

def TaylorEstimates {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    {σ : Stratification 𝔤} (P : TaylorData σ) : Prop :=
  (∀ h s, σ.coordinateDist 0 h ≤ 100 / 99 → 0 < s → s ≤ 1 → ‖P.trans h s‖ ≤ 2) ∧
  (∀ h₁ h₂ s₁ s₂, 0 < s₁ → 0 < s₂ → (P.trans h₁ s₁).comp (P.trans h₂ s₂) =
      P.trans (σ.coordinateMul h₂ (σ.coordinateDilation s₂ h₁)) (s₁ * s₂)) ∧
  P.trans 0 1 = ContinuousLinearMap.id ℝ _ ∧
  (∀ ζ τ, 1 ≤ σ.coordinateDist 0 ζ → 0 < τ → P.coefficients ζ τ = 0) ∧
  (∀ ζ, ‖P.coefficients ζ 1‖ ≤ P.CT) ∧
  (∀ ζ h τ, σ.coordinateDist 0 h ≤ 100 / 99 → 0 < τ → τ ≤ 1 →
    ‖P.coefficients (σ.coordinateMul ζ (σ.coordinateDilation τ h)) (τ / 100) -
        P.trans h (1 / 100) (P.coefficients ζ τ)‖ ≤ P.CR * τ ^ (homDim σ + 1) ∧
    (3 ≤ σ.coordinateDist 0 ζ →
      P.coefficients (σ.coordinateMul ζ (σ.coordinateDilation τ h)) (τ / 100) =
        P.trans h (1 / 100) (P.coefficients ζ τ))) ∧
  (∀ ζ τ, 0 < τ → P.const (P.coefficients ζ τ) = P.g0 ζ) ∧ (∀ q, ‖P.const q‖ ≤ ‖q‖) ∧
  ContDiff ℝ ∞ P.psi ∧ P.psi 0 = 1 ∧
  (∀ x, 1 ≤ σ.coordinateDist 0 x → P.psi =ᶠ[nhds x] 0) ∧
  Continuous P.g0 ∧ HasCompactSupport P.g0 ∧
  ∀ x (i : Fin σ.horizontalRank),
    HasDerivAt (fun t : ℝ => P.psi (σ.coordinateMul x (t • horizontalVector σ i))) (P.g0 x i) 0

def ExistsTaylorData : Prop :=
  ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤),
    2 ≤ σ.step → ∃ P : TaylorData σ, TaylorEstimates P

def FiniteSetForests : Prop :=
  ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤),
    2 ≤ σ.step → ∃ A : ℝ, 0 < A ∧ ∀ S : Finset 𝔤,
      ∃ (T : HilbertForest) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (rec : (ι → ℝ) →ₗ[ℝ] T.toNormed.Family) (u : (ι → ℝ) →ₗ[ℝ] (𝔤 → ℝ)),
        T.toNormed.TransferLE 2 ∧
        (∀ a x y, |u a x - u a y| ≤ 2 * T.toNormed.normB (rec a) * carnotCaratheodoryDist σ x y) ∧
        (∀ ν : ι, T.toNormed.normA (rec (Pi.single ν 1)) ≤ A) ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ ν : ι,
          carnotCaratheodoryDist σ x y ≤ 100 * |u (Pi.single ν 1) x - u (Pi.single ν 1) y|

def DualFinal : Prop := KDual → CoupleDuality → EllOneEllInf → GreedyMarking → WNormIsNorm →
  ForestCoupleNorms → ForestDuality ∧ BlockVariationBounds ∧ DualCoupleNorms
def MixedFinal : Prop := WNormIsNorm → CoupleEquivalence → ForestCoupleNorms → PathVariationBounds →
  ForestDuality → BlockVariationBounds → DualCoupleNorms → MatrixPermanence → EuclidFromOrtho →
  Statements.ForestInterpolation
def PolynomialFinal : Prop := ExistsTaylorData
def ForestFinal : Prop := ExistsTaylorData → FiniteSetForests
def EmbeddingFinal : Prop := WNormIsNorm → ForestCoupleNorms → ForestNormComparison →
  Statements.ForestInterpolation → UltraproductExists → MatrixPermanence → TypeFromMatrix →
  EuclidFromOrtho → EllTwoSum → AbelianCarnotEuclidean → EuclideanIntoCarnot →
  HeisenbergLatticeFacts → Statements.HeisenbergForcesLogDistortion → FiniteSetForests →
  Statements.CarnotUniversalLogTarget ∧ Statements.CarnotUniversalTypeTwoTarget ∧
  Statements.CarnotUniversalCotypeTwoTarget ∧ Statements.CarnotSeparableTargets ∧
  Statements.CarnotUniversalLogTargetSharp ∧ Statements.DiscreteReflexiveTargets ∧
  Statements.HeisenbergLatticeReflexiveTargets ∧ Statements.CarnotLatticeReflexiveTargets

end

end B0206.Auxiliary
