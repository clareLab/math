module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.ResiduallyFinite

@[expose] public section

namespace B0039

open Filter Topology

class IsHadamard (X : Type*) [MetricSpace X] [CompleteSpace X] : Prop where
  midpoint_cn : ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 ∧
    ∀ z : X, dist z m ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4

structure HadamardSpace : Type 1 where
  carrier : Type
  [metric : MetricSpace carrier]
  [complete : CompleteSpace carrier]
  [hadamard : IsHadamard carrier]

instance : CoeSort HadamardSpace Type := ⟨HadamardSpace.carrier⟩
attribute [instance] HadamardSpace.metric HadamardSpace.complete HadamardSpace.hadamard

structure RegMultigraph (d : ℕ) where
  V : Type
  [fintype : Fintype V]
  [decEq : DecidableEq V]
  [nonempty : Nonempty V]
  adj : V → V → ℕ
  symm : ∀ u v, adj u v = adj v u
  row_sum : ∀ u, ∑ v, adj u v = d

attribute [instance] RegMultigraph.fintype RegMultigraph.decEq RegMultigraph.nonempty

def PoincareBound {d : ℕ} (G : RegMultigraph d) (X : Type*) [PseudoMetricSpace X] (γ : ℝ) : Prop :=
  ∀ f : G.V → X,
    (∑ u, ∑ v, dist (f u) (f v) ^ 2) / (Fintype.card G.V : ℝ) ^ 2 ≤
      γ * (∑ u, ∑ v, (G.adj u v : ℝ) * dist (f u) (f v) ^ 2) / ((Fintype.card G.V : ℝ) * d)

def NoHadamardExpanders : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ G : ℕ → RegMultigraph d,
    Tendsto (fun k => Fintype.card (G k).V) atTop atTop →
    ∃ X : HadamardSpace, ∀ γ : ℝ, ∃ k, ¬ PoincareBound (G k) X γ

noncomputable def permDist {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Equiv.Perm V) : ℝ :=
  ((Finset.univ.filter fun v => σ v ≠ τ v).card : ℝ) / Fintype.card V

def IsSofic (Γ : Type*) [Group Γ] : Prop :=
  ∀ (F : Finset Γ) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (σ : Γ → Equiv.Perm (Fin (n + 1))),
    σ 1 = 1 ∧ (∀ g ∈ F, ∀ h ∈ F, permDist (σ (g * h)) (σ g * σ h) ≤ ε) ∧
    (∀ g ∈ F, g ≠ 1 → 1 - ε ≤ permDist (σ g) 1)

def MetricallyProper {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] (ρ : Γ →* (X ≃ᵢ X)) : Prop :=
  ∀ (x : X) (R : ℝ), {g : Γ | dist x (ρ g x) ≤ R}.Finite

def HadamardFixedPointProperty (Γ : Type) [Group Γ] : Prop :=
  ∀ (X : HadamardSpace) [Nonempty X] (ρ : Γ →* (X ≃ᵢ X)), ∃ x : X, ∀ g, ρ g x = x

namespace Statements

/-- R0088 Countable sofic groups act on separable Hadamard spaces with a uniform Gaussian bound on
  orbits, unless Hadamard expanders exist: (H) is the hypothesis that no sequence of graphs is an
  expander with respect to every Hadamard space; under (H) there is a real number K ≥ 1 such that
  for every countable sofic group Γ, every countable family (s_i) that generates Γ and all real
  numbers c_i ≥ 1 with Σ_i 2^(1 − c_i) ≤ 1/2, Γ has an isometric action on a separable Hadamard
  space with a point o such that d(o, s_i·o)² ≤ c_i for every i and Σ_{g ∈ Γ} 2^(−K·d(o, g·o)²) ≤
  2^K -/
def SoficGaussianAction : Prop :=
  NoHadamardExpanders →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (Γ : Type) [Group Γ] [Countable Γ], IsSofic Γ →
      ∀ (ι : Type) [Countable ι] (s : ι → Γ) (c : ι → ℝ),
        Subgroup.closure (Set.range s) = ⊤ → (∀ i, 1 ≤ c i) →
        Summable (fun i => (2 : ℝ) ^ (1 - c i)) → ∑' i, (2 : ℝ) ^ (1 - c i) ≤ 1 / 2 →
        ∃ (X : HadamardSpace) (_ : TopologicalSpace.SeparableSpace X) (ρ : Γ →* (X ≃ᵢ X)) (o : X),
          (∀ i, dist o (ρ (s i) o) ^ 2 ≤ c i) ∧
          Summable (fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2)) ∧
          ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K

def SoficProperAction : Prop :=
  NoHadamardExpanders → ∀ (Γ : Type) [Group Γ] [Countable Γ], IsSofic Γ →
    ∃ (X : HadamardSpace) (_ : Nonempty X) (_ : TopologicalSpace.SeparableSpace X)
      (ρ : Γ →* (X ≃ᵢ X)), MetricallyProper ρ

def ResiduallyFiniteProperAction : Prop :=
  NoHadamardExpanders → ∀ (Γ : Type) [Group Γ] [Countable Γ] [Group.ResiduallyFinite Γ],
    ∃ (X : HadamardSpace) (_ : Nonempty X) (_ : TopologicalSpace.SeparableSpace X)
      (ρ : Γ →* (X ≃ᵢ X)), MetricallyProper ρ

def FiniteOrNotSofic : Prop :=
  NoHadamardExpanders → ∀ (Γ : Type) [Group Γ] [Countable Γ],
    HadamardFixedPointProperty Γ → Finite Γ ∨ ¬ IsSofic Γ

def HadamardExpandersOfSoficFixedPoint : Prop :=
  ∀ (Γ : Type) [Group Γ] [Countable Γ] [Infinite Γ],
    IsSofic Γ → HadamardFixedPointProperty Γ → ¬ NoHadamardExpanders

/-- R0089 Countable sofic groups act metrically properly on separable Hadamard spaces, unless
  Hadamard expanders exist: (H) is the hypothesis that no sequence of graphs is an expander with
  respect to every Hadamard space; under (H) every countable sofic group, and every countable
  residually finite group, has a metrically proper isometric action on a nonempty separable Hadamard
  space -/
def SoficProperActions : Prop :=
  SoficProperAction ∧ ResiduallyFiniteProperAction

/-- R0090 An infinite countable sofic group that fixes a point in each of its isometric actions on
  nonempty Hadamard spaces would give Hadamard expanders: (H) is the hypothesis that no sequence of
  graphs is an expander with respect to every Hadamard space; (H) fails as soon as some infinite
  countable sofic group has a fixed point in every isometric action on a nonempty Hadamard space;
  equivalently, under (H) every countable group with this fixed-point property is finite or not
  sofic -/
def SoficFixedPoints : Prop :=
  HadamardExpandersOfSoficFixedPoint ∧ FiniteOrNotSofic

end Statements

end B0039
