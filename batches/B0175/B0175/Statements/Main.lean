module

public import B0080.Statements.Main
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.ZMod

@[expose] public section

namespace B0175

open B0080 Filter Topology

open MeasureTheory

def topologicalMicrostates {G A : Type*} [Group G] (X : Set (G → A)) (N : Subgroup G)
    (W : Finset G) (δ : ℝ) : Set (G ⧸ N → A) :=
  {φ | (Nat.card {v : G ⧸ N // ∀ x ∈ X, ∃ w ∈ W, x w ≠ φ (w⁻¹ • v)} : ℝ) ≤ δ * N.index}

noncomputable def measureMicrostates {G A : Type*} [Group G] [MeasurableSpace A]
    (μ : Measure (G → A)) (N : Subgroup G) (W : Finset G) (δ : ℝ) : Set (G ⧸ N → A) :=
  {φ | ∑ᶠ π : W → A, |(Nat.card {v : G ⧸ N // ∀ w : W, φ ((w : G)⁻¹ • v) = π w} : ℝ) / N.index
      - (μ {x | ∀ w : W, x w = π w}).toReal| ≤ δ}

noncomputable def soficTopologicalEntropy {G A : Type*} [Group G] (X : Set (G → A))
    (c : ℕ → Subgroup G) : EReal :=
  ⨅ (W : Finset G) (δ : ℝ) (_ : 0 < δ), limsup (fun j =>
    ENNReal.log (Nat.card (topologicalMicrostates X (c j) W δ)) / ((c j).index : EReal)) atTop

noncomputable def soficMeasureEntropy {G A : Type*} [Group G] [MeasurableSpace A]
    (μ : Measure (G → A)) (c : ℕ → Subgroup G) : EReal :=
  ⨅ (W : Finset G) (δ : ℝ) (_ : 0 < δ), limsup (fun j =>
    ENNReal.log (Nat.card (measureMicrostates μ (c j) W δ)) / ((c j).index : EReal)) atTop

def restrictCoordinates {V A : Type*} {K K' : ℕ} (h : K ≤ K') (φ : V → Fin K' → A) :
    V → Fin K → A :=
  fun v i => φ v (Fin.castLE h i)

def firstCoordinates {G A : Type*} (K : ℕ) (x : G → ℕ → A) : G → Fin K → A :=
  fun g i => x g i

noncomputable def coordinateSoficTopologicalEntropy {G A : Type*} [Group G]
    (X : Set (G → ℕ → A)) (c : ℕ → Subgroup G) : EReal :=
  ⨆ K : ℕ, ⨅ (K' : ℕ) (h : K ≤ K') (W : Finset G) (δ : ℝ) (_ : 0 < δ), limsup (fun j =>
    ENNReal.log (Nat.card (restrictCoordinates h ''
      topologicalMicrostates (firstCoordinates K' '' X) (c j) W δ)) /
        ((c j).index : EReal)) atTop

noncomputable def coordinateSoficMeasureEntropy {G A : Type*} [Group G] [MeasurableSpace A]
    (μ : Measure (G → ℕ → A)) (c : ℕ → Subgroup G) : EReal :=
  ⨆ K : ℕ, ⨅ (K' : ℕ) (h : K ≤ K') (W : Finset G) (δ : ℝ) (_ : 0 < δ), limsup (fun j =>
    ENNReal.log (Nat.card (restrictCoordinates h ''
      measureMicrostates (μ.map (firstCoordinates K')) (c j) W δ)) /
        ((c j).index : EReal)) atTop

def HasFullHaarEntropyRange (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (X : AddSubgroup (G → ℕ → ZMod p)) (μ : Measure (G → ℕ → ZMod p)),
    IsClosed (X : Set (G → ℕ → ZMod p)) ∧
    (∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧ IsProbabilityMeasure μ ∧
    μ (X : Set (G → ℕ → ZMod p)) = 1 ∧ (∀ y ∈ X, μ.map (fun x => x + y) = μ) ∧
    (∀ g : G, g ≠ 1 → μ {x | ∀ h, x (g⁻¹ * h) = x h} = 0) ∧
    ∀ a : ENNReal, ∃ c : ℕ → Subgroup G, IsResidualChain c ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧
      coordinateSoficMeasureEntropy μ c = a ∧
      coordinateSoficTopologicalEntropy (X : Set (G → ℕ → ZMod p)) c = a

def RealizesEntropySequences (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ τ : MulAut G, ∀ L : ℝ, 0 < L → ∃ (n : ℕ) (X : Set (G → Fin n)) (μ : Measure (G → Fin n)),
    IsClosed X ∧ (∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧
    IsProbabilityMeasure μ ∧ μ X = 1 ∧ (∀ g : G, μ.map (fun x h => x (g⁻¹ * h)) = μ) ∧
    ∀ a : ℕ → ℝ, (∀ b, 0 ≤ a b ∧ a b ≤ L) → ∃ c : ℕ → Subgroup G, IsResidualChain c ∧
      (∀ j, ∃ e, (c j).index = p ^ e) ∧ ∀ b : ℕ,
        soficMeasureEntropy μ (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ p ^ b))) = a b ∧
        soficTopologicalEntropy X (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ p ^ b))) = a b

open Classical in
def RealizesHaarEntropySums (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (d : ℕ) (w : ℕ → ℝ), 0 < d ∧ (∀ k, 0 < w k) ∧ Tendsto w atTop (𝓝 0) ∧ ¬ Summable w ∧
    ∀ m : ℕ, 0 < m →
    ∃ (X : AddSubgroup (G → Fin (m * d) → ZMod p)) (μ : Measure (G → Fin (m * d) → ZMod p)),
      IsClosed (X : Set (G → Fin (m * d) → ZMod p)) ∧
      (∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧ IsProbabilityMeasure μ ∧
      μ (X : Set (G → Fin (m * d) → ZMod p)) = 1 ∧ (∀ y ∈ X, μ.map (fun x => x + y) = μ) ∧
      (∀ g : G, g ≠ 1 → μ {x | ∀ h, x (g⁻¹ * h) = x h} = 0) ∧
      ∀ T : Set ℕ, ∃ c : ℕ → Subgroup G, IsResidualChain c ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧
        soficMeasureEntropy μ c = ((∑ k : Fin m, if k.val ∈ T then w k else 0 : ℝ) : EReal) ∧
        soficTopologicalEntropy (X : Set (G → Fin (m * d) → ZMod p)) c =
          ((∑ k : Fin m, if k.val ∈ T then w k else 0 : ℝ) : EReal)

namespace Statements

/-- R0446 All nonnegative Haar sofic entropies along normal p-power chains: for every prime p there
  are a finitely generated Kazhdan group and a finitely generated free group such that each group
  G admits an essentially free linear subshift X ≤ ((F_p)^ℕ)^G with Haar probability μ for which
  every a ∈ [0, ∞] is both the sofic measure entropy of μ and the sofic topological entropy of X
  for the partitions by initial coordinates along some descending chain of normal subgroups of G
  of p-power index with trivial intersection -/
def FullHaarEntropyRange : Prop :=
  ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧ HasFullHaarEntropyRange p G) ∧
    ∃ r : ℕ, HasFullHaarEntropyRange p (FreeGroup (Fin r))

/-- R0447 Prescribed sofic entropies along powers of one automorphism: for every prime p there
  are a finitely generated Kazhdan group and a finitely generated free group such that each group
  G has an automorphism τ such that for every L > 0 there is a subshift X of G over a finite
  alphabet with invariant probability μ such that for every sequence (a_b) in [0, L] some
  descending chain (G_j) of normal subgroups of G of p-power index with trivial intersection
  gives, for every b ≥ 0, sofic measure entropy of μ and sofic topological entropy of X both
  equal to a_b along (τ^{−p^b}(G_j))_j -/
def EntropySequences : Prop :=
  ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧ RealizesEntropySequences p G) ∧
    ∃ r : ℕ, RealizesEntropySequences p (FreeGroup (Fin r))

/-- R0448 Finite subsums as Haar sofic entropies: for every prime p there are a finitely
  generated Kazhdan group and a finitely generated free group such that for each group G there
  are a positive integer d and positive reals w₀, w₁, … with w_k → 0 and ∑_k w_k = ∞ such that
  for every positive integer m some essentially free linear subshift X ≤ ((F_p)^{md})^G with
  Haar probability μ realizes each subsum of w₀, …, w_{m−1} as both the sofic measure entropy of
  μ and the sofic topological entropy of X along some descending chain of normal subgroups of G
  of p-power index with trivial intersection -/
def HaarEntropySums : Prop :=
  ∀ p : ℕ, p.Prime →
    (∃ (G : Type) (_ : Group G), Group.FG G ∧ HasPropertyT G ∧ RealizesHaarEntropySums p G) ∧
    ∃ r : ℕ, RealizesHaarEntropySums p (FreeGroup (Fin r))

/-- R0449 Extending automorphisms in R0179: for every prime p and group F with finite generating
  set S there is an embedding of F in a finitely generated Kazhdan group G such that every
  automorphism of F sending each s ∈ S to an F-conjugate of s extends to G and every descending
  chain (F_j) of normal subgroups of F of p-power index with trivial intersection is (F ∩ G_j)
  for a descending chain (G_j) of normal subgroups of G of p-power index with trivial
  intersection with ⋂_j F·G_j = F -/
def AutomorphismExtension : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (F : Type) [Group F] (S : Finset F), Subgroup.closure (S : Set F) = ⊤ →
    ∃ (G : Type) (_ : Group G) (ι : F →* G), Group.FG G ∧ HasPropertyT G ∧
      Function.Injective ι ∧
      (∀ τ : MulAut F, (∀ s ∈ S, ∃ k, τ s = k * s * k⁻¹) →
        ∃ σ : MulAut G, ∀ f, σ (ι f) = ι (τ f)) ∧
      ∀ c : ℕ → Subgroup F, IsResidualChain c → (∀ j, ∃ e, (c j).index = p ^ e) →
        ∃ c' : ℕ → Subgroup G, IsResidualChain c' ∧ (∀ j, ∃ e, (c' j).index = p ^ e) ∧
          (∀ j, (c' j).comap ι = c j) ∧ ⨅ j, (ι.range ⊔ c' j) = ι.range

end Statements

end B0175
