module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Basic.Complex.Basic

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Topology.Algebra.Module.Compact
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.Sylow

@[expose] public section

open scoped MvPowerSeries.WithPiTopology
open IsLocalRing

namespace B0193

abbrev Series (p d : ℕ) [Fact p.Prime] := MvPowerSeries (Fin d) (PadicInt p)

noncomputable def normElement (p n : ℕ) [Fact p.Prime] : Series p 1 :=
  ∑ j ∈ Finset.range p, ((1 : Series p 1) + MvPowerSeries.X 0) ^ (p ^ n * j)

namespace Statements

def CompactGeneration : Prop :=
  ∀ (R M : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M] [ContinuousSMul R M]
    (s : Finset M),
    Submodule.span R (s : Set M) ⊔ Ring.jacobson R • (⊤ : Submodule R M) = ⊤ →
    Submodule.span R (s : Set M) = ⊤

def NormStabilization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M] (J : ℕ → Submodule (Series p 1) M)
    (Z : Submodule (Series p 1) M) (n₀ : ℕ),
    (∀ n ≥ n₀, Finite (M ⧸ J n)) →
    (∀ n ≥ n₀, J (n + 1) = Ideal.span {normElement p n} • J n) →
    ((Finite (M ⧸ Z) ↔ ∃ n ≥ n₀,
      Nat.card (M ⧸ (J (n + 1) ⊔ Z)) = Nat.card (M ⧸ (J n ⊔ Z))) ∧
    ∀ n ≥ n₀, (Nat.card (M ⧸ (J (n + 1) ⊔ Z)) =
      Nat.card (M ⧸ (J n ⊔ Z)) ↔ J n ≤ Z))

end Statements

end B0193

namespace B0193.Statements

def PseudoNull (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  Module.Finite R M ∧ ∀ q ∈ Module.support R M, 2 ≤ q.asIdeal.height

def PseudoNullOfFiniteQuotient : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime], 1 ≤ d →
    ∀ (M : Type) [AddCommGroup M] [Module (Series p d) M] [Module.Finite (Series p d) M]
      (f : Fin (d - 1) → Series p d), (∀ i, f i ∈ maximalIdeal (Series p d)) →
      Finite (M ⧸ (Ideal.span (Set.range f) • (⊤ : Submodule (Series p d) M))) →
      PseudoNull (Series p d) M

end B0193.Statements

namespace B0193.Statements

def ExistsFiniteQuotient : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime], 1 ≤ d →
    ∀ (M : Type) [AddCommGroup M] [Module (Series p d) M], PseudoNull (Series p d) M →
      ∃ f : Fin (d - 1) → Series p d, (∀ i, f i ∈ maximalIdeal (Series p d)) ∧
        Finite (M ⧸ (Ideal.span (Set.range f) • (⊤ : Submodule (Series p d) M)))

def InfiniteReduction : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime], 1 ≤ d →
    ∀ (M : Type) [AddCommGroup M] [Module (Series p d) M] [Module.Finite (Series p d) M],
    (∃ q ∈ Module.support (Series p d) M, q.asIdeal.height ≤ 1 ∧ (p : Series p d) ∈ q.asIdeal) →
    ∀ f : Fin (d - 1) → Series p d, (∀ i, f i ∈ maximalIdeal (Series p d)) →
      let N := M ⧸ (Ideal.span {(p : Series p d)} • (⊤ : Submodule (Series p d) M))
      Infinite (N ⧸ (Ideal.span (Set.range f) • (⊤ : Submodule (Series p d) N)))

end B0193.Statements

namespace B0193

noncomputable def relations {R Y ι : Type} [CommRing R] [AddCommGroup Y] [Module R Y]
    (c : Module.End R Y) (y : ι → Y) : Submodule R Y :=
  LinearMap.range (c - 1) ⊔ Submodule.span R (Set.range y)

namespace Statements

def LiftRecursion : Prop :=
  ∀ (R Y G ι : Type) [CommRing R] [AddCommGroup Y] [Module R Y] [Group G]
    (e : Multiplicative Y →* G), Function.Injective e →
    ∀ (g : G) (c : Module.End R Y),
      (∀ u : Y, g * e (.ofAdd u) = e (.ofAdd (c u)) * g) →
      ∀ (y : ι → Y) (k : ℕ), ∃ z : ι → Y,
        (∀ i, (e (.ofAdd (y i)) * g) ^ k = e (.ofAdd (z i)) * g ^ k) ∧
        relations (c ^ k) z = (relations c y).map (∑ j ∈ Finset.range k, c ^ j)

end Statements

end B0193

namespace B0193

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def multiples (p : ℕ) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    Submodule R M :=
  Ideal.span {(p : R)} • (⊤ : Submodule R M)

noncomputable def quotientRank (p : ℕ) [Fact p.Prime] (N : Submodule R M) : ℕ :=
  let U := N ⊔ multiples p R M
  letI : Module (ZMod p) (M ⧸ U) :=
    QuotientAddGroup.zmodModule (H := U.toAddSubgroup) (fun x => by
      change p • x ∈ N ⊔ multiples p R M
      apply Submodule.mem_sup_right
      rw [← Nat.cast_smul_eq_nsmul R]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  Module.finrank (ZMod p) (M ⧸ U)

namespace Statements

def TruncatedNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Type) [AddCommGroup Y] [Module (Series p 1) Y]
    [Module.Finite (Series p 1) Y] (n k : ℕ),
    let U := Ideal.span {normElement p n} • (⊤ : Submodule (Series p 1) Y)
    Finite (Y ⧸ U) →
    (Infinite (Y ⧸ multiples p (Series p 1) Y) ∨
      k ≤ quotientRank p (⊥ : Submodule (Series p 1) Y)) →
    min ((p - 1) * p ^ n) k ≤ quotientRank p U

end Statements

end B0193

namespace B0193.Statements

def KernelRank : Prop :=
  ∀ (p a b : ℕ) [Fact p.Prime] (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B], Nat.card A = p ^ a → Nat.card B = p ^ b →
    ∀ f : A →+ B, Function.Surjective f →
      let t := quotientRank p (⊥ : Submodule ℤ f.ker)
      b + t ≤ a ∧ (b + t = a ↔ ∀ x : f.ker, p • x = 0)

end B0193.Statements

namespace B0193.Statements

def UniformNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Type) [AddCommGroup Y] [Module (Series p 1) Y]
    [Module.Finite (Series p 1) Y] (n : ℕ),
    Finite (Y ⧸ multiples p (Series p 1) Y) →
    quotientRank p (⊥ : Submodule (Series p 1) Y) ≤ p ^ n →
    let M := (⊤ : Submodule (Series p 1) Y)
    Ideal.span {normElement p n} • M ≤ multiples p (Series p 1) Y ∧
    Ideal.span {normElement p (n + 1)} • M = multiples p (Series p 1) Y

end B0193.Statements

namespace B0193

noncomputable def direction (p j : ℕ) [Fact p.Prime] : Series p 2 :=
  (1 + MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1) ^ (p ^ j)

noncomputable def cyclotomicValue (p n : ℕ) {S : Type} [CommRing S] (u : S) : S :=
  ∑ i ∈ Finset.range p, u ^ (p ^ n * i)

namespace Statements

def PlaneSpecialization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Type) [AddCommGroup Y] [Module (Series p 2) Y]
    [Module.Finite (Series p 2) Y],
    let M := (⊤ : Submodule (Series p 2) Y)
    let F := fun j n : ℕ =>
      Finite (Y ⧸ (Ideal.span {cyclotomicValue p n (direction p j)} • M))
    (PseudoNull (Series p 2) Y ↔ ∃ j n, F j n) ∧
    (PseudoNull (Series p 2) Y ↔ ∃ j₀, ∀ j ≥ j₀,
      Finite (Y ⧸ (Ideal.span {(p : Series p 2), direction p j - 1} • M)) ∧
      ∃ n₀, ∀ n ≥ n₀, F j n)

end Statements

end B0193

namespace B0193

noncomputable def generatorProduct (p : ℕ) [Fact p.Prime] {d : ℕ} (i : Fin d)
    (a : Fin d → ℕ) : Series p d :=
  (1 + MvPowerSeries.X i) * ∏ l, (1 + MvPowerSeries.X l) ^ (p * a l)

namespace Statements

def CyclotomicSpecialization : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (Y : Type) [AddCommGroup Y] [Module (Series p (d + 2)) Y]
    [Module.Finite (Series p (d + 2)) Y] (s : Fin d → Fin (d + 2)) (i : Fin (d + 2)),
    let R := Series p (d + 2)
    let M := (⊤ : Submodule R Y)
    let J := fun a : Fin d → Fin (d + 2) → ℕ =>
      Ideal.span (Set.range fun l => generatorProduct p (s l) (a l) - 1)
    let H := generatorProduct p i
    let F := fun a b n => Finite (Y ⧸ ((J a ⊔ Ideal.span {cyclotomicValue p n (H b)}) • M))
    (PseudoNull R Y ↔ ∃ a b n, F a b n) ∧
    (PseudoNull R Y ↔ ∃ a b, Finite (Y ⧸ ((J a ⊔ Ideal.span {(p : R), H b - 1}) • M)) ∧
      ∃ n₀, ∀ n ≥ n₀, F a b n)

end Statements

end B0193

namespace B0193.Statements

def CyclotomicRank : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (R M : Type) [CommRing R] [Algebra (PadicInt p) R]
    [AddCommGroup M] [Module R M] [Module (PadicInt p) M] [IsScalarTower (PadicInt p) R M]
    [Module.Finite (PadicInt p) M] (h : R),
    let U := (⊤ : Submodule R M)
    (∀ j < m, Infinite (M ⧸ (Ideal.span {cyclotomicValue p j h} • U))) →
    p ^ m - 1 ≤ Module.finrank (PadicInt p) M ∧
    (Infinite (M ⧸ (Ideal.span {h - 1} • U)) → p ^ m ≤ Module.finrank (PadicInt p) M)

end B0193.Statements

namespace B0193.Statements

def AllOrders : Prop :=
  ∀ (p d m : ℕ) [Fact p.Prime] (Y : Type) [AddCommGroup Y] [Module (Series p (d + 2)) Y]
    [Module (PadicInt p) Y] [IsScalarTower (PadicInt p) (Series p (d + 2)) Y]
    [Module.Finite (Series p (d + 2)) Y], ¬ PseudoNull (Series p (d + 2)) Y →
    let R := Series p (d + 2)
    ∀ (f : Fin d → R) (h : R), (∀ i, f i ∈ maximalIdeal R) → h - 1 ∈ maximalIdeal R →
      let W := Y ⧸ ((Ideal.span (Set.range f) ⊔ Ideal.span {h ^ (p ^ m) - 1}) •
        (⊤ : Submodule R Y))
      let U := (⊤ : Submodule R W)
      Infinite (W ⧸ (Ideal.span {h - 1} • U)) ∧
      (∀ j < m, Infinite (W ⧸ (Ideal.span {cyclotomicValue p j h} • U))) ∧
      (Module.Finite (PadicInt p) W → p ^ m ≤ Module.finrank (PadicInt p) W) ∧
      ((∃ q ∈ Module.support R Y, q.asIdeal.height ≤ 1 ∧ (p : R) ∈ q.asIdeal) →
        Infinite (W ⧸ multiples p R W))

end B0193.Statements

namespace B0193

noncomputable def exponentVector (p : ℕ) [Fact p.Prime] {d : ℕ} (i : Fin d)
    (a : Fin d → ℕ) : Fin d → Padic p :=
  fun l => (if i = l then 1 else 0) + (p : Padic p) * a l

namespace Statements

def PlaneAvoidance : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (Y : Type) [AddCommGroup Y] [Module (Series p (d + 2)) Y],
    PseudoNull (Series p (d + 2)) Y →
    ∀ (s : Fin d → Fin (d + 2)) (i : Fin (d + 2))
      (S : Set (Submodule (Padic p) (Fin (d + 2) → Padic p))), S.Finite →
      (∀ V ∈ S, Module.finrank (Padic p) V ≤ 2) →
    ∃ (a : Fin d → Fin (d + 2) → ℕ) (b : Fin (d + 2) → ℕ),
      let R := Series p (d + 2)
      let M := (⊤ : Submodule R Y)
      let J := Ideal.span (Set.range fun l => generatorProduct p (s l) (a l) - 1)
      let h := generatorProduct p i b
      let U := Submodule.span (Padic p) (Set.range fun l => exponentVector p (s l) (a l))
      let W := U ⊔ Submodule.span (Padic p) {exponentVector p i b}
      Module.finrank (Padic p) U = d ∧ (∀ V ∈ S, Disjoint U V) ∧
      Module.finrank (Padic p) W = d + 1 ∧
      (∀ V ∈ S, Module.finrank (Padic p) V = 1 → Disjoint W V) ∧
      Finite (Y ⧸ ((J ⊔ Ideal.span {(p : R), h - 1}) • M)) ∧
      ∃ n₀, ∀ n ≥ n₀, Finite (Y ⧸ ((J ⊔ Ideal.span {cyclotomicValue p n h}) • M))

end Statements

end B0193

namespace B0193.Statements

def CokernelComparison : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X Y : Type) [AddCommGroup X] [AddCommGroup Y]
    [Module (PadicInt p) X] [Module (PadicInt p) Y]
    (α : X →ₗ[PadicInt p] Y) (f : Module.End (PadicInt p) X)
    (g : Module.End (PadicInt p) Y),
    Module.Finite (PadicInt p) (LinearMap.ker α) →
    Module.Finite (PadicInt p) (Y ⧸ LinearMap.range α) →
    (∀ x, α (f x) = g (α x)) →
    (∃ a : PadicInt p, a ≠ 0 ∧ ∀ x ∈ LinearMap.ker α, a • x ∈ LinearMap.range f) →
    (∃ b c : PadicInt p, b ≠ 0 ∧ c ≠ 0 ∧
      ∀ y, b • g y - c • y ∈ LinearMap.range α) →
    (Finite (X ⧸ LinearMap.range f) ↔ Finite (Y ⧸ LinearMap.range g))

end B0193.Statements

namespace B0193.Statements

open scoped commutatorElement

def ExteriorSequence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G V M : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [AddCommGroup V] [Module (PadicInt p) V] [Module.Finite (PadicInt p) V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [ContinuousSMul (PadicInt p) V]
    [AddCommGroup M] [Module (PadicInt p) M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [T2Space M] [ContinuousSMul (PadicInt p) M]
    (ρ : G →* Multiplicative V), Continuous ρ → Function.Surjective ρ →
    ∀ k : ρ.ker →* Multiplicative M, Continuous k → Function.Surjective k →
      (∀ x : ρ.ker, k x = 1 ↔ x.val ∈ (⁅(⊤ : Subgroup G), ρ.ker⁆).topologicalClosure) →
      ∃ (f : (⋀[PadicInt p]^2 V) →ₗ[PadicInt p] M)
        (a : Multiplicative M →* TopologicalAbelianization G)
        (b : TopologicalAbelianization G →* Multiplicative V),
        (∀ x y : G, ∀ h : ⁅x, y⁆ ∈ ρ.ker,
          f (exteriorPower.ιMulti (PadicInt p) 2 ![(ρ x).toAdd, (ρ y).toAdd]) =
            (k ⟨⁅x, y⁆, h⟩).toAdd) ∧
        (∀ x, a (k x) = QuotientGroup.mk x.val) ∧ (∀ x, b (QuotientGroup.mk x) = ρ x) ∧
        Continuous a ∧ Continuous b ∧
        (∀ m : M, a (.ofAdd m) = 1 ↔ m ∈ LinearMap.range f) ∧
        (∀ z, b z = 1 ↔ z ∈ a.range) ∧ Function.Surjective b

end B0193.Statements

namespace B0193

open scoped commutatorElement

noncomputable def conjugationDifferences (p : ℕ) [Fact p.Prime] {G X : Type}
    [Group G] [AddCommGroup X] [Module (PadicInt p) X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul (PadicInt p) X]
    {N : Subgroup G} (e : Multiplicative X ≃* N) : Submodule (PadicInt p) X :=
  (Submodule.span (PadicInt p) {x | ∃ (g : G) (y : N), (e (.ofAdd x)).val = ⁅g, y.val⁆}
    ).topologicalClosure

namespace Statements

def ClosedCoinvariants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G X : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [AddCommGroup X] [Module (PadicInt p) X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [ContinuousSMul (PadicInt p) X]
    (N : Subgroup G) [N.Normal] (e : Multiplicative X ≃* N), Continuous e →
    let D := conjugationDifferences p e
    T2Space (X ⧸ D) ∧
    ∃ k : N →* Multiplicative (X ⧸ D), (∀ x, k (e (.ofAdd x)) = .ofAdd (D.mkQ x)) ∧
      Continuous k ∧ Function.Surjective k ∧
      ∀ x : N, k x = 1 ↔ x.val ∈ (⁅(⊤ : Subgroup G), N⁆).topologicalClosure

end Statements

end B0193

namespace B0193.Statements

def CoinvariantRank : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G V X W : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [AddCommGroup V] [Module (PadicInt p) V] [Module.Free (PadicInt p) V]
    [Module.Finite (PadicInt p) V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [T2Space V] [ContinuousSMul (PadicInt p) V]
    [AddCommGroup X] [Module (PadicInt p) X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [ContinuousSMul (PadicInt p) X]
    [AddCommGroup W] [Module (PadicInt p) W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [T2Space W] [ContinuousSMul (PadicInt p) W]
    (ρ : G →* Multiplicative V), Continuous ρ → Function.Surjective ρ →
    ∀ e : Multiplicative X ≃* ρ.ker, Continuous e →
    ∀ w : TopologicalAbelianization G ≃* Multiplicative W, Continuous w →
    let D := conjugationDifferences p e
    let M := X ⧸ D
    let R := PadicInt p
    (Module.Finite R M ↔ Module.Finite R W) ∧
    ∃ a : M →ₗ[R] W, Continuous a ∧
      (∀ x, a (D.mkQ x) = (w (QuotientGroup.mk (e (.ofAdd x)).val)).toAdd) ∧
      Module.Finite R (LinearMap.ker a) ∧
      Module.finrank R (LinearMap.ker a) ≤ (Module.finrank R V).choose 2 ∧
      Nonempty ((W ⧸ LinearMap.range a) ≃ₗ[R] V) ∧
      (Module.Finite R M → Module.finrank R M + Module.finrank R V =
        Module.finrank R W + Module.finrank R (LinearMap.ker a))

end B0193.Statements

namespace B0193.Statements

def DerivedAction : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (f : G →* G), Continuous f →
    (∀ x, f x * x⁻¹ ∈ N) → ∀ z ∈ (commutator G).topologicalClosure,
      f z * z⁻¹ ∈ (⁅(⊤ : Subgroup G), N⁆).topologicalClosure

end B0193.Statements

namespace B0193.Statements

def FixedKernelRank : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (R M W : Type) [CommRing R] [Algebra (PadicInt p) R]
    [AddCommGroup M] [Module R M] [Module (PadicInt p) M] [IsScalarTower (PadicInt p) R M]
    [Module.Finite (PadicInt p) M] [AddCommGroup W] [Module R W] [Module (PadicInt p) W]
    [IsScalarTower (PadicInt p) R W] [Module.Finite (PadicInt p) W]
    (A : M →ₗ[R] W) (h : R) (I : Submodule (PadicInt p) W),
    let U := (⊤ : Submodule R M)
    (∀ x ∈ LinearMap.ker A, h • x = x) →
    Infinite (M ⧸ (Ideal.span {h - 1} • U)) →
    (∀ j < m, Infinite (M ⧸ (Ideal.span {cyclotomicValue p j h} • U))) →
    p ^ m + Module.finrank (PadicInt p) (W ⧸ LinearMap.range A) ≤
      Module.finrank (PadicInt p) (W ⧸ I) + Module.finrank (PadicInt p) I +
        min 1 (Module.finrank (PadicInt p) (LinearMap.ker A))

end B0193.Statements

namespace B0193.Statements

def DenseScalarExtension : Prop :=
  ∀ (A R M : Type) [CommRing A] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M] (e : A →+* R), DenseRange e →
    (∀ U : AddSubgroup M, IsOpen (U : Set M) → ∃ f : R × M → M ⧸ U,
      Continuous f ∧ ∀ a x, f (e a, x) = QuotientAddGroup.mk (a • x)) →
    ∃! μ : Module R M, letI := μ
      ContinuousSMul R M ∧ ∀ a : A, ∀ x : M, e a • x = a • x

def PadicScalars : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M],
    (∃! μ : Module (PadicInt p) M, letI := μ
      ContinuousSMul (PadicInt p) M) ↔
      ∀ U : AddSubgroup M, IsOpen (U : Set M) → ∃ n : ℕ, ∀ x : M, p ^ n • x ∈ U

end B0193.Statements

namespace B0193.Statements

def ProcyclicQuotient : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y G ι : Type) [Finite ι] [AddCommGroup Y] [Module (PadicInt p) Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y] [T2Space Y]
    [ContinuousSMul (PadicInt p) Y] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (e : Multiplicative Y →* G) (s : PadicInt p → G) (g : G)
    (c : Module.End (PadicInt p) Y) (y : ι → Y),
    Continuous e → Continuous s → Continuous c → (∀ n : ℕ, s n = g ^ n) →
    Function.Bijective (fun z : Y × PadicInt p => e (.ofAdd z.1) * s z.2) →
    (∀ x : Y, g * e (.ofAdd x) = e (.ofAdd (c x)) * g) →
    let J := relations c y
    let N := commutator G ⊔ Subgroup.closure (insert g (Set.range fun i => e (.ofAdd (y i)) * g))
    T2Space (Y ⧸ J) ∧ ∃ f : G →* Multiplicative (Y ⧸ J),
      Continuous f ∧ Function.Surjective f ∧
      (∀ x a, f (e (.ofAdd x) * s a) = .ofAdd (J.mkQ x)) ∧ f.ker = N.topologicalClosure

end B0193.Statements

namespace B0193.Statements

def SmallNormCokernel : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (Y : Type) [AddCommGroup Y] [Module (Series p 1) Y]
    [Module.Finite (Series p 1) Y],
    let R := Series p 1
    let U := Ideal.span {normElement p n} • (⊤ : Submodule R Y)
    let t := quotientRank p U
    Finite (Y ⧸ U) → t < (p - 1) * p ^ n →
    Finite (Y ⧸ multiples p R Y) ∧ Nat.card (Y ⧸ multiples p R Y) = p ^ t ∧
    ∀ (Z : Type) [AddCommGroup Z] [Module R Z] (f : Y →ₗ[R] Z),
      Function.Surjective f → ∀ k : ℕ, t ≤ p ^ k →
      let V := Ideal.span {normElement p (k + 1)} • (⊤ : Submodule R Z)
      V = multiples p R Z ∧ Finite (Z ⧸ V) ∧ Nat.card (Z ⧸ V) ≤ p ^ t

end B0193.Statements

namespace B0193.Statements

def ProjectionKernel : Prop :=
  ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (J : Submodule R M)
    (I : Ideal R),
    let U := I • (⊤ : Submodule R J)
    let f := Submodule.factor (show I • J ≤ J from Submodule.smul_le_right)
    Function.Surjective f ∧ ∃ e : (J ⧸ U) ≃ₗ[R] LinearMap.ker f,
      ∀ x : J, (e (U.mkQ x)).val = (I • J).mkQ x.val

def NormGrowth : Prop :=
  ∀ (p n₀ : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M] (J : ℕ → Submodule (Series p 1) M),
    (∀ n ≥ n₀, Finite (M ⧸ J n)) →
    (∀ n ≥ n₀, J (n + 1) = Ideal.span {normElement p n} • J n) →
    let R := Series p 1
    let t := quotientRank p (Ideal.span {normElement p n₀} • (⊤ : Submodule R (J n₀)))
    let a := fun n => Nat.card (M ⧸ J n)
    t < (p - 1) * p ^ n₀ → ∀ n ≥ n₀ + 2,
      J (n + 1) = Ideal.span {(p : R)} • J n ∧
      a (n + 1) ≤ p ^ t * a n ∧ a (n + 2) * a n ≤ a (n + 1) * a (n + 1)

end B0193.Statements

namespace B0193.Statements

def NormImage : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M],
    let R := Series p 1
    let D := (p - 1) * p ^ n
    let U := Ideal.span {normElement p n} • (⊤ : Submodule R M)
    let V := multiples p R M
    ((Finite (M ⧸ U) ∧ quotientRank p U < D) ↔
      (Finite (M ⧸ V) ∧ quotientRank p (⊥ : Submodule R M) < D)) ∧
    (Finite (M ⧸ U) → quotientRank p U < D → U = V)

def ImmediateNormGrowth : Prop :=
  ∀ (p n₀ : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M] (J : ℕ → Submodule (Series p 1) M),
    (∀ n ≥ n₀, Finite (M ⧸ J n)) →
    (∀ n ≥ n₀, J (n + 1) = Ideal.span {normElement p n} • J n) →
    let R := Series p 1
    let t := quotientRank p (Ideal.span {normElement p n₀} • (⊤ : Submodule R (J n₀)))
    let a := fun n => Nat.card (M ⧸ J n)
    t < (p - 1) * p ^ n₀ → a (n₀ + 1) = p ^ t * a n₀ ∧ ∀ n ≥ n₀,
      J (n + 1) = Ideal.span {(p : R)} • J n ∧
      a (n + 2) * a n ≤ a (n + 1) * a (n + 1)

end B0193.Statements

namespace B0193.Statements

def LatticeAction : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (PadicInt p) M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    [TotallyDisconnectedSpace M] [ContinuousSMul (PadicInt p) M]
    (ρ : Multiplicative (Fin d → PadicInt p) →* Module.End (PadicInt p) M),
    Continuous (fun z : (Fin d → PadicInt p) × M => ρ (.ofAdd z.1) z.2) →
    ∃! μ : Module (Series p d) M, letI := μ
      ContinuousSMul (Series p d) M ∧
      (∀ a : PadicInt p, ∀ x : M, (MvPowerSeries.C a : Series p d) • x = a • x) ∧
      ∀ (i : Fin d) (x : M), (1 + MvPowerSeries.X i : Series p d) • x =
        ρ (.ofAdd (Pi.single i 1)) x

end B0193.Statements

namespace B0193.Statements

def ContinuousSeriesAction : Prop :=
  ∀ (R σ M : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [Finite σ] [AddCommGroup M] [Module (MvPolynomial σ R) M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    [TotallyDisconnectedSpace M],
    (∃! μ : Module (MvPowerSeries σ R) M, letI := μ
      ContinuousSMul (MvPowerSeries σ R) M ∧
        ∀ f : MvPolynomial σ R, ∀ x : M, (f : MvPowerSeries σ R) • x = f • x) ↔
    Continuous (fun z : R × M => (MvPolynomial.C z.1 : MvPolynomial σ R) • z.2) ∧
    (∀ i : σ, Continuous fun x : M => (MvPolynomial.X i : MvPolynomial σ R) • x) ∧
    ∀ U : AddSubgroup M, IsOpen (U : Set M) → ∀ i : σ, ∃ n : ℕ,
      ∀ x : M, (MvPolynomial.X i : MvPolynomial σ R) ^ n • x ∈ U

end B0193.Statements

namespace B0193

open scoped nonZeroDivisors
open NumberField

def IsClassNorm (R S : Type) [CommRing R] [CommRing S] [IsDedekindDomain R]
    [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    (N : ClassGroup S →* ClassGroup R) : Prop :=
  ∀ I : (Ideal S)⁰, ∀ J : (Ideal R)⁰, Ideal.relNorm R I.val = J.val →
    N (ClassGroup.mk0 I) = ClassGroup.mk0 J

noncomputable abbrev PrimaryClasses (p : ℕ) (K : Type) [Field K] [NumberField K] :=
  CommGroup.primaryComponent (ClassGroup (𝓞 K)) p

namespace Statements

def ClassNorm : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S],
    (∃! N : ClassGroup S →* ClassGroup R, IsClassNorm R S N) ∧
    ∀ N : ClassGroup S →* ClassGroup R, IsClassNorm R S N →
      ∀ c : ClassGroup R, N (ClassGroup.extendedHom R S c) = c ^ Module.finrank R S

def ClassNormTower : Prop :=
  ∀ (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [IsDedekindDomain R]
    [IsDedekindDomain S] [IsDedekindDomain T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Module.Finite R S] [Module.Finite S T] [Module.Finite R T]
    [Module.IsTorsionFree R S] [Module.IsTorsionFree S T] [Module.IsTorsionFree R T]
    (f : ClassGroup S →* ClassGroup R) (g : ClassGroup T →* ClassGroup S)
    (h : ClassGroup T →* ClassGroup R),
    IsClassNorm R S f → IsClassNorm S T g → IsClassNorm R T h → f.comp g = h

def PrimaryClassNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L],
    let P := fun f : PrimaryClasses p L →* PrimaryClasses p K =>
      ∀ I : (Ideal (𝓞 L))⁰, ∀ J : (Ideal (𝓞 K))⁰,
        Ideal.relNorm (𝓞 K) I.val = J.val →
        ∀ x : PrimaryClasses p L, x.val = ClassGroup.mk0 I → (f x).val = ClassGroup.mk0 J
    (∃! f, P f) ∧ ∀ f, P f → ∀ y : PrimaryClasses p K, y ^ Module.finrank K L ∈ f.range

end Statements

end B0193

namespace B0193.Statements

open NumberField

def PrimaryClassOrder : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K],
    Nat.card (PrimaryClasses p K) = p ^ (classNumber K).factorization p

def ClassNumberGrowth : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] (f : PrimaryClasses p L →* PrimaryClasses p K),
    let a := (classNumber L).factorization p
    let b := (classNumber K).factorization p
    let c := (Nat.card (PrimaryClasses p K ⧸ f.range)).factorization p
    let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
    b + t ≤ a + c ∧ (b + t = a + c ↔ ∀ x : f.ker, x ^ p = 1)

end B0193.Statements

namespace B0193.Statements

open NumberField
open scoped nonZeroDivisors

def ClassNormInvariant : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    (N : ClassGroup S →* ClassGroup R), IsClassNorm R S N →
    ∀ (σ : S ≃ₐ[R] S) (x : ClassGroup S), N (ClassGroup.mulEquiv σ.toRingEquiv x) = N x

def PrimaryNormSurjective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (N : ClassGroup (𝓞 L) →* ClassGroup (𝓞 K)),
    IsClassNorm (𝓞 K) (𝓞 L) N →
    let S := ∀ y : PrimaryClasses p K, ∃ x : PrimaryClasses p L, N x.val = y.val
    (S ↔ ∀ I : (Ideal (𝓞 K))⁰, ∃ J : (Ideal (𝓞 L))⁰, ∃ c : ClassGroup (𝓞 K),
      ClassGroup.mk0 I = N (ClassGroup.mk0 J) * c ^ p) ∧
    (¬ p ∣ Module.finrank K L → S)

end B0193.Statements

namespace B0193.Statements

def ScalarCokernel : Prop :=
  ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (J : Submodule R M)
    (r : R), Finite (M ⧸ J) →
    let I := Ideal.span {r}
    Finite (M ⧸ (I • (⊤ : Submodule R M))) →
    let U := I • (⊤ : Submodule R J)
    Finite (J ⧸ U) ∧ Nat.card (J ⧸ U) ≤ Nat.card (M ⧸ (I • (⊤ : Submodule R M)))

def UniformGrowth : Prop :=
  ∀ (p n₀ e B : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M] (J : ℕ → Submodule (Series p 1) M)
    (V : Submodule (Series p 1) M),
    (∀ n ≥ n₀, Finite (M ⧸ J n)) →
    (∀ n ≥ n₀, J (n + 1) = Ideal.span {normElement p n} • J n) →
    let R := Series p 1
    let I := Ideal.span {(p : R)}
    I ^ e • V = ⊥ →
    Finite (V ⧸ multiples p R V) → Nat.card (V ⧸ multiples p R V) ≤ p ^ (p ^ n₀) →
    Finite (M ⧸ (V ⊔ multiples p R M)) → Nat.card (M ⧸ (V ⊔ multiples p R M)) ≤ p ^ B →
    ∀ n ≥ n₀ + e,
      Finite (J n ⧸ multiples p R (J n)) ∧ Nat.card (J n ⧸ multiples p R (J n)) ≤ p ^ B ∧
      (B < (p - 1) * p ^ n →
        J (n + 1) = I • J n ∧ Nat.card (M ⧸ J (n + 1)) ≤ p ^ B * Nat.card (M ⧸ J n))

end B0193.Statements

namespace B0193.Statements

def TorsionReduction : Prop :=
  ∀ (R M : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [Finite (ResidueField R)] [AddCommGroup M] [Module R M] [Module.Finite R M],
    (∀ q ∈ Module.support R M, q.asIdeal ≠ maximalIdeal R →
      q.asIdeal ∈ (Module.annihilator R M).minimalPrimes) →
    ∃ e : ℕ, ∀ r : R, Finite (M ⧸
      (LinearMap.ker (r ^ e • (LinearMap.id : M →ₗ[R] M)) ⊔
        Ideal.span {r} • (⊤ : Submodule R M)))

end B0193.Statements

namespace B0193.Statements

def CyclicReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R M : Type) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Finite (ResidueField R)] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (h : R),
    (∀ q ∈ Module.support R M, q.asIdeal ≠ maximalIdeal R →
      q.asIdeal ∈ (Module.annihilator R M).minimalPrimes) →
    Finite (M ⧸ (Ideal.span {(p : R), h - 1} • (⊤ : Submodule R M))) →
    ∃ e : ℕ,
      let V := LinearMap.ker ((p : R) ^ e • (LinearMap.id : M →ₗ[R] M))
      let Q := fun m : ℕ => V ⧸
        (Ideal.span {(p : R), h ^ (p ^ m) - 1} • (⊤ : Submodule R V))
      Finite (M ⧸ (V ⊔ multiples p R M)) ∧
        ∀ m : ℕ, Finite (Q m) ∧ Nat.card (Q m) ≤ Nat.card (Q 0) ^ (p ^ m)

end B0193.Statements

namespace B0193.Statements

def UniformSpecialization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R M : Type) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Finite (ResidueField R)] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (h : R),
    (∀ q ∈ Module.support R M, q.asIdeal ≠ maximalIdeal R →
      q.asIdeal ∈ (Module.annihilator R M).minimalPrimes) →
    Finite (M ⧸ (Ideal.span {(p : R), h - 1} • (⊤ : Submodule R M))) →
    ∀ a c : ℕ, ∃ b B : ℕ, ∀ (m : ℕ) (Y : Type) [AddCommGroup Y] [Module (Series p 1) Y]
      [Module.Finite (Series p 1) Y] (f : M →+ Y),
      (∀ x, f ((h ^ (p ^ m) - 1) • x) = 0) →
      (∀ t : Series p 1, ∃ r : R, ∀ x, f (r • x) = t • f x) →
      (∃ z : Fin (p ^ a) → Y, ∀ y : Y, ∃ i x u, y = z i + f x + p • u) →
      ∀ J : ℕ → Submodule (Series p 1) Y,
        (∀ n ≥ m + c, Finite (Y ⧸ J n)) →
        (∀ n ≥ m + c, J (n + 1) = Ideal.span {normElement p n} • J n) →
        ∀ n ≥ m + b, J (n + 1) = Ideal.span {(p : Series p 1)} • J n ∧
          Nat.card (Y ⧸ J (n + 1)) ≤ p ^ B * Nat.card (Y ⧸ J n)

end B0193.Statements

namespace B0193.Statements

def CyclicNormImage : Prop :=
  ∀ (p B m : ℕ) [Fact p.Prime] (R M : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (h : Module.End R M),
    (p : R) ∈ Ring.jacobson R → Finite (M ⧸ multiples p R M) →
    Nat.card (M ⧸ multiples p R M) ≤ p ^ B → 2 * B ≤ m → h ^ (p ^ (m + 1)) = 1 →
    LinearMap.range (∑ j ∈ Finset.range p, h ^ (p ^ m * j)) = multiples p R M

def CyclicNormStabilization : Prop :=
  ∀ (p B m : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M] (J : Submodule (Series p 1) M)
    (h : Module.End (Series p 1) M),
    let I := Ideal.span {(p : Series p 1)}
    let P := ∑ j ∈ Finset.range p, h ^ (p ^ m * j)
    Finite (M ⧸ J) → Finite (M ⧸ (I • J)) →
    Nat.card (M ⧸ (I • J)) ≤ p ^ B * Nat.card (M ⧸ J) →
    2 * B ≤ m → h ^ (p ^ (m + 1)) = 1 → (∀ x ∈ J, h x ∈ J) →
    J.map P = I • J ∧ Nat.card (M ⧸ (I • J ⊔ LinearMap.range P)) =
      Nat.card (M ⧸ (I • (I • J) ⊔ LinearMap.range P))

end B0193.Statements

namespace B0193.Statements

def UniformIndices (p : ℕ) [Fact p.Prime] (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] (h : R) : Prop :=
  ∀ a c : ℕ, ∃ b B : ℕ, ∀ (m : ℕ) (Y : Type) [AddCommGroup Y] [Module (Series p 1) Y]
    [Module.Finite (Series p 1) Y] (f : M →+ Y),
    (∀ x, f ((h ^ (p ^ m) - 1) • x) = 0) →
    (∀ t : Series p 1, ∃ r : R, ∀ x, f (r • x) = t • f x) →
    (∃ z : Fin (p ^ a) → Y, ∀ y : Y, ∃ i x u, y = z i + f x + p • u) →
    ∀ J : ℕ → Submodule (Series p 1) Y,
      (∀ n ≥ m + c, Finite (Y ⧸ J n)) →
      (∀ n ≥ m + c, J (n + 1) = Ideal.span {normElement p n} • J n) →
      ∀ n ≥ m + b,
        J (n + 1) = Ideal.span {(p : Series p 1)} • J n ∧
        Nat.card (Y ⧸ J (n + 1)) ≤ p ^ B * Nat.card (Y ⧸ J n) ∧
        ∀ (k : ℕ) (g : Module.End (Series p 1) Y), 2 * B ≤ k →
          g ^ (p ^ (k + 1)) = 1 → (∀ x ∈ J n, g x ∈ J n) →
          let P := ∑ j ∈ Finset.range p, g ^ (p ^ k * j)
          (J n).map P = J (n + 1) ∧
            Nat.card (Y ⧸ (J (n + 1) ⊔ LinearMap.range P)) =
            Nat.card (Y ⧸ (J (n + 2) ⊔ LinearMap.range P))

def UniformCyclicNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R M : Type) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Finite (ResidueField R)] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (h : R),
    (∀ q ∈ Module.support R M, q.asIdeal ≠ maximalIdeal R →
      q.asIdeal ∈ (Module.annihilator R M).minimalPrimes) →
    Finite (M ⧸ (Ideal.span {(p : R), h - 1} • (⊤ : Submodule R M))) →
    UniformIndices p R M h

end B0193.Statements

namespace B0193.Statements

def UniformPlane : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module (Series p (d + 2)) X]
    [Module.Finite (Series p (d + 2)) X] (s : Fin d → Fin (d + 2)) (i : Fin (d + 2))
    (S : Set (Submodule (Padic p) (Fin (d + 2) → Padic p))), S.Finite →
    (∀ V ∈ S, Module.finrank (Padic p) V ≤ 2) →
    (PseudoNull (Series p (d + 2)) X ↔
    ∃ (a : Fin d → Fin (d + 2) → ℕ) (b : Fin (d + 2) → ℕ),
      let R := Series p (d + 2)
      let M := (⊤ : Submodule R X)
      let J := Ideal.span (Set.range fun l => generatorProduct p (s l) (a l) - 1)
      let h := generatorProduct p i b
      let U := Submodule.span (Padic p) (Set.range fun l => exponentVector p (s l) (a l))
      let W := U ⊔ Submodule.span (Padic p) {exponentVector p i b}
      Module.finrank (Padic p) U = d ∧ (∀ V ∈ S, Disjoint U V) ∧
      Module.finrank (Padic p) W = d + 1 ∧
      (∀ V ∈ S, Module.finrank (Padic p) V = 1 → Disjoint W V) ∧
      Finite (X ⧸ ((J ⊔ Ideal.span {(p : R), h - 1}) • M)) ∧
      (∃ n₀, ∀ n ≥ n₀, Finite (X ⧸ ((J ⊔ Ideal.span {cyclotomicValue p n h}) • M))) ∧
      UniformIndices p R (X ⧸ (J • M)) h)

end B0193.Statements

namespace B0193

def scalarKernel {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (u : R) : Submodule R M :=
  LinearMap.ker (u • (LinearMap.id : M →ₗ[R] M))

namespace Statements

def TraceInvariants : Prop :=
  ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (u v q : R), u ∈ Ring.jacobson R → v ∈ Ring.jacobson R → u ∣ v - q →
    let A := M ⧸ (Ideal.span {u * v} • (⊤ : Submodule R M))
    let E := Ideal.span {v} • (⊤ : Submodule R A) = Ideal.span {q} • scalarKernel A u
    (E ↔ scalarKernel M u ⊔ scalarKernel M v = ⊤) ∧
      (E → ∀ x : M, (u * v) • x = 0)

end Statements

end B0193

namespace B0193

noncomputable def normProduct (p a r : ℕ) [Fact p.Prime] : Series p 1 :=
  ∏ j ∈ Finset.range r, normElement p (a + j)

def traceCondition (p a r s : ℕ) [Fact p.Prime] {Y : Type} [AddCommGroup Y]
    [Module (Series p 1) Y] (J : ℕ → Submodule (Series p 1) Y) : Prop :=
  ∃ h : J (a + r + s) ≤ J a,
    let B := LinearMap.ker (Submodule.factor h)
    let u := normProduct p a r
    let v := normProduct p (a + r) s
    Ideal.span {v} • (⊤ : Submodule (Series p 1) B) =
      Ideal.span {(p : Series p 1) ^ s} • scalarKernel B u

namespace Statements

def TraceCriterion : Prop :=
  ∀ (p n₀ r s : ℕ) [Fact p.Prime] (Y : Type) [AddCommGroup Y] [Module (Series p 1) Y]
    [Module.Finite (Series p 1) Y] (J : ℕ → Submodule (Series p 1) Y), 1 ≤ r → 1 ≤ s →
    (∀ n ≥ n₀, Finite (Y ⧸ J n)) →
    (∀ n ≥ n₀, J (n + 1) = Ideal.span {normElement p n} • J n) →
    (Finite Y ↔ ∃ a ≥ n₀, traceCondition p a r s J) ∧
    ∀ a ≥ n₀, traceCondition p a r s J → ∀ n ≥ a + r + s, J n = ⊥

end Statements

end B0193

namespace B0193

noncomputable def integralExponent (p : ℕ) [Fact p.Prime] {d : ℕ} (i : Fin d)
    (a : Fin d → ℕ) : Fin d → PadicInt p :=
  Pi.single i 1 + (p : PadicInt p) • (fun j => (a j : PadicInt p))

noncomputable def actionDifferences (p : ℕ) [Fact p.Prime] {d : ℕ} {M : Type}
    [AddCommGroup M] [Module (PadicInt p) M]
    (ρ : Multiplicative (Fin d → PadicInt p) →* Module.End (PadicInt p) M)
    (U : Submodule (PadicInt p) (Fin d → PadicInt p)) : Submodule (PadicInt p) M :=
  Submodule.span (PadicInt p) {z | ∃ v ∈ U, ∃ x : M, ρ (.ofAdd v) x - x = z}

namespace Statements

def IntegralBasis : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (a : Fin d → Fin d → PadicInt p),
    ∃ b : Module.Basis (Fin d) (PadicInt p) (Fin d → PadicInt p),
      ∀ i, b i = Pi.single i 1 + (p : PadicInt p) • a i

def AugmentationSubmodule : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (R M : Type) [CommRing R] [Algebra (PadicInt p) R]
    [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
    [AddCommGroup M] [Module R M] [Module (PadicInt p) M] [IsScalarTower (PadicInt p) R M]
    [Module.Finite R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [T2Space M] [ContinuousSMul R M]
    (ρ : Multiplicative (Fin d → PadicInt p) →* Module.End (PadicInt p) M),
    Continuous (fun z : (Fin d → PadicInt p) × M => ρ (.ofAdd z.1) z.2) →
    ∀ (ι : Type) (v : ι → Fin d → PadicInt p) (r : ι → R),
    (∀ i x, ρ (.ofAdd (v i)) x = r i • x) →
      let D := actionDifferences p ρ (Submodule.span (PadicInt p) (Set.range v))
      IsClosed (D : Set M) ∧
        D = (Ideal.span (Set.range fun i => r i - 1) •
          (⊤ : Submodule R M)).restrictScalars (PadicInt p)

def IntegralAction : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (PadicInt p) M]
    [Module (Series p d) M]
    (ρ : Multiplicative (Fin d → PadicInt p) →* Module.End (PadicInt p) M),
    (∀ (i : Fin d) (x : M), ρ (.ofAdd (Pi.single i 1)) x =
      (1 + MvPowerSeries.X i : Series p d) • x) →
    ∀ (i : Fin d) (a : Fin d → ℕ),
      (fun j => (integralExponent p i a j : Padic p)) = exponentVector p i a ∧
      ∀ x : M, ρ (.ofAdd (integralExponent p i a)) x = generatorProduct p i a • x

end Statements

end B0193

namespace B0193

noncomputable def cyclotomicRelations (p : ℕ) [Fact p.Prime] {d : ℕ} {M : Type}
    [AddCommGroup M] [Module (PadicInt p) M]
    (ρ : Multiplicative (Fin (d + 2) → PadicInt p) →* Module.End (PadicInt p) M)
    (u : Fin d → Fin (d + 2) → PadicInt p) (h : Fin (d + 2) → PadicInt p)
    (n : ℕ) : Submodule (PadicInt p) M :=
  let U := Submodule.span (PadicInt p) (Set.range u ∪ {(p ^ (n + 1)) • h})
  actionDifferences p ρ U ⊔ LinearMap.range
    (∑ j ∈ Finset.range p, ρ (.ofAdd h) ^ (p ^ n * j))

namespace Statements

def LatticeScalars : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (PadicInt p) M]
    [Module (Series p d) M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [T2Space M] [ContinuousSMul (Series p d) M]
    (ρ : Multiplicative (Fin d → PadicInt p) →* Module.End (PadicInt p) M),
    Continuous (fun z : (Fin d → PadicInt p) × M => ρ (.ofAdd z.1) z.2) →
    (∀ i x, ρ (.ofAdd (Pi.single i 1)) x = (1 + MvPowerSeries.X i : Series p d) • x) →
    ∀ v, ∃ r : Series p d, MvPowerSeries.constantCoeff r = 1 ∧ ∀ x, ρ (.ofAdd v) x = r • x

def CyclotomicRelations : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (PadicInt p) M]
    [Module (Series p (d + 2)) M] [IsScalarTower (PadicInt p) (Series p (d + 2)) M]
    [Module.Finite (Series p (d + 2)) M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [T2Space M] [ContinuousSMul (Series p (d + 2)) M]
    (ρ : Multiplicative (Fin (d + 2) → PadicInt p) →* Module.End (PadicInt p) M),
    Continuous (fun z : (Fin (d + 2) → PadicInt p) × M => ρ (.ofAdd z.1) z.2) →
    (∀ i x, ρ (.ofAdd (Pi.single i 1)) x = (1 + MvPowerSeries.X i : Series p (d + 2)) • x) →
    ∀ (u : Fin d → Fin (d + 2) → PadicInt p) (h : Fin (d + 2) → PadicInt p)
      (r : Fin d → Series p (d + 2)) (t : Series p (d + 2)),
      (∀ i x, ρ (.ofAdd (u i)) x = r i • x) → (∀ x, ρ (.ofAdd h) x = t • x) →
      ∀ n : ℕ, let D := cyclotomicRelations p ρ u h n
        IsClosed (D : Set M) ∧
        D = ((Ideal.span (Set.range fun i => r i - 1) ⊔ Ideal.span {cyclotomicValue p n t}) •
          (⊤ : Submodule (Series p (d + 2)) M)).restrictScalars (PadicInt p)

def LatticeCriterion : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (PadicInt p) M]
    [Module (Series p (d + 2)) M] [IsScalarTower (PadicInt p) (Series p (d + 2)) M]
    [Module.Finite (Series p (d + 2)) M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [T2Space M] [ContinuousSMul (Series p (d + 2)) M]
    (ρ : Multiplicative (Fin (d + 2) → PadicInt p) →* Module.End (PadicInt p) M),
    Continuous (fun z : (Fin (d + 2) → PadicInt p) × M => ρ (.ofAdd z.1) z.2) →
    (∀ i x, ρ (.ofAdd (Pi.single i 1)) x = (1 + MvPowerSeries.X i : Series p (d + 2)) • x) →
    let F := fun u h n => Finite (M ⧸ cyclotomicRelations p ρ u h n)
    (PseudoNull (Series p (d + 2)) M ↔ ∃ u h n, F u h n) ∧
    (PseudoNull (Series p (d + 2)) M ↔
      ∃ b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p),
        (∀ i, ∃ v : Fin (d + 2) → PadicInt p, b i = Pi.single i 1 + (p : PadicInt p) • v) ∧
        ∃ n₀, ∀ n ≥ n₀, F (fun i => b i.succ.succ) (b 1) n)

end Statements

end B0193

namespace B0193.Statements

def ScalarLifting : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (R M Y : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [ContinuousSMul R M] [AddCommGroup Y] [Module (Series p d) Y] [TopologicalSpace Y]
    [T2Space Y] [ContinuousSMul (Series p d) Y] (f : M →+ Y), Continuous f →
    (∀ i, ∃ r : R, ∀ x, f (r • x) = (MvPowerSeries.X i : Series p d) • f x) →
    ∀ t : Series p d, ∃ r : R, ∀ x, f (r • x) = t • f x

def CokernelRepresentatives : Prop :=
  ∀ (p a : ℕ) [Fact p.Prime] (M Y : Type) [AddCommGroup M] [AddCommGroup Y] (f : M →+ Y)
    (q : (Fin a → PadicInt p) →+ (Y ⧸ f.range)), Function.Surjective q →
    ∃ z : Fin (p ^ a) → Y, ∀ y : Y, ∃ i x u, y = z i + f x + p • u

def ContinuousComparison : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R M : Type) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Finite (ResidueField R)] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [TopologicalSpace M] [ContinuousSMul R M] (h : R),
    (∀ q ∈ Module.support R M, q.asIdeal ≠ maximalIdeal R →
      q.asIdeal ∈ (Module.annihilator R M).minimalPrimes) →
    Finite (M ⧸ (Ideal.span {(p : R), h - 1} • (⊤ : Submodule R M))) →
    ∀ a c : ℕ, ∃ b B : ℕ, ∀ (m : ℕ) (Y : Type) [AddCommGroup Y] [Module (Series p 1) Y]
      [Module.Finite (Series p 1) Y] [TopologicalSpace Y] [T2Space Y]
      [ContinuousSMul (Series p 1) Y] (f : M →+ Y), Continuous f →
      (∀ x, f ((h ^ (p ^ m) - 1) • x) = 0) →
      (∃ r : R, ∀ x, f (r • x) = (1 + MvPowerSeries.X 0 : Series p 1) • f x) →
      (∃ q : (Fin a → PadicInt p) →+ (Y ⧸ f.range), Function.Surjective q) →
      ∀ J : ℕ → Submodule (Series p 1) Y,
        (∀ n ≥ m + c, Finite (Y ⧸ J n)) →
        (∀ n ≥ m + c, J (n + 1) = Ideal.span {normElement p n} • J n) →
        ∀ n ≥ m + b,
          J (n + 1) = Ideal.span {(p : Series p 1)} • J n ∧
          Nat.card (Y ⧸ J (n + 1)) ≤ p ^ B * Nat.card (Y ⧸ J n) ∧
          ∀ g : Module.End (Series p 1) Y, 2 * B < m →
            g ^ (p ^ m) = 1 → (∀ x ∈ J n, g x ∈ J n) →
            let P := ∑ j ∈ Finset.range p, g ^ (p ^ (m - 1) * j)
            (J n).map P = J (n + 1) ∧
              Nat.card (Y ⧸ (J (n + 1) ⊔ LinearMap.range P)) =
              Nat.card (Y ⧸ (J (n + 2) ⊔ LinearMap.range P))

end B0193.Statements

namespace B0193.Statements

def ClosedGeneration : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R M : Type) [CommRing R] [Algebra (PadicInt p) R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
    [AddCommGroup M] [Module R M] [Module (PadicInt p) M] [IsScalarTower (PadicInt p) R M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    [TotallyDisconnectedSpace M] [ContinuousSMul R M] (D : Submodule (PadicInt p) M),
    let J := Ring.jacobson R • (⊤ : Submodule R M)
    (D : Set M) ⊆ closure (J : Set M) →
    Module.Finite (PadicInt p) (M ⧸ D) → Module.Finite R M

def KernelGeneration : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G X W : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [AddCommGroup X] [Module (PadicInt p) X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ContinuousSMul (PadicInt p) X]
    [AddCommGroup W] [Module (PadicInt p) W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [T2Space W] [ContinuousSMul (PadicInt p) W] [Module.Finite (PadicInt p) W]
    (π : G →* Multiplicative (Fin d → PadicInt p)), Continuous π → Function.Surjective π →
    ∀ e : Multiplicative X ≃* π.ker, Continuous e →
    ∀ w : TopologicalAbelianization G ≃* Multiplicative W, Continuous w →
    ∀ ρ : Multiplicative (Fin d → PadicInt p) →* Module.End (PadicInt p) X,
      Continuous (fun z : (Fin d → PadicInt p) × X => ρ (.ofAdd z.1) z.2) →
      (∀ g x, (e (.ofAdd (ρ (π g) x))).val = g * (e (.ofAdd x)).val * g⁻¹) →
      ∃! μ : Module (Series p d) X, letI := μ
        ContinuousSMul (Series p d) X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : Series p d) • x = a • x) ∧
        (∀ (i : Fin d) (x : X), (1 + MvPowerSeries.X i : Series p d) • x =
          ρ (.ofAdd (Pi.single i 1)) x) ∧ Module.Finite (Series p d) X

end B0193.Statements

namespace B0193.Statements

def KernelConjugation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G Q X : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Group Q] [TopologicalSpace Q] [T2Space Q]
    [AddCommGroup X] [Module (PadicInt p) X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [ContinuousSMul (PadicInt p) X]
    (π : G →* Q), Continuous π → Function.Surjective π →
    ∀ e : Multiplicative X ≃* π.ker, Continuous e →
    ∃! ρ : Q →* Module.End (PadicInt p) X,
      Continuous (fun z : Q × X => ρ z.1 z.2) ∧
      ∀ g x, (e (.ofAdd (ρ (π g) x))).val = g * (e (.ofAdd x)).val * g⁻¹

def SubgroupGeneration : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G W ι : Type) [Finite ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [AddCommGroup W] [Module (PadicInt p) W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [T2Space W] [ContinuousSMul (PadicInt p) W]
    (π : G →* Multiplicative (Fin d → PadicInt p)) (f : G →* Multiplicative W),
    Continuous π → Continuous f → ∀ I : ι → Subgroup G,
    (∀ i, IsCompact (I i : Set G)) → (∀ i, Set.InjOn π (I i)) →
    Finite (W ⧸ Submodule.span (PadicInt p)
      {w | ∃ i, ∃ g ∈ I i, (f g).toAdd = w}) → Module.Finite (PadicInt p) W

def ConjugationModule : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G X W ι : Type) [Finite ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [AddCommGroup X] [Module (PadicInt p) X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ContinuousSMul (PadicInt p) X]
    [AddCommGroup W] [Module (PadicInt p) W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [T2Space W] [ContinuousSMul (PadicInt p) W]
    (π : G →* Multiplicative (Fin d → PadicInt p)), Continuous π → Function.Surjective π →
    ∀ e : Multiplicative X ≃* π.ker, Continuous e →
    ∀ w : TopologicalAbelianization G ≃* Multiplicative W, Continuous w →
    ∀ I : ι → Subgroup G, (∀ i, IsCompact (I i : Set G)) → (∀ i, Set.InjOn π (I i)) →
    Finite (W ⧸ Submodule.span (PadicInt p)
      {z | ∃ i, ∃ g ∈ I i, (w (QuotientGroup.mk g)).toAdd = z}) →
    ∃! μ : Module (Series p d) X, letI := μ
      ContinuousSMul (Series p d) X ∧
      (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : Series p d) • x = a • x) ∧
      (∀ (i : Fin d) (g : G), π g = .ofAdd (Pi.single i 1) → ∀ x : X,
        (e (.ofAdd ((1 + MvPowerSeries.X i : Series p d) • x))).val =
          g * (e (.ofAdd x)).val * g⁻¹) ∧ Module.Finite (Series p d) X

end B0193.Statements

namespace B0193.Statements

open scoped commutatorElement

def CoinvariantVanishing : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G X : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [AddCommGroup X] [Module (PadicInt p) X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ContinuousSMul (PadicInt p) X]
    (π : G →* Multiplicative (Fin d → PadicInt p)), Continuous π → Function.Surjective π →
    ∀ e : Multiplicative X ≃* π.ker, Continuous e →
    (Function.Injective π ↔ π.ker ≤ (⁅(⊤ : Subgroup G), π.ker⁆).topologicalClosure)

def CommutingLifts : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G X : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [AddCommGroup X] [Module (PadicInt p) X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ContinuousSMul (PadicInt p) X]
    (π : G →* Multiplicative (Fin d → PadicInt p)), Continuous π → Function.Surjective π →
    ∀ e : Multiplicative X ≃* π.ker, Continuous e →
    (Function.Injective π ↔ π.ker ≤ (commutator G).topologicalClosure ∧
      ∀ u v, ∃ g k, π g = u ∧ π k = v ∧ g * k = k * g)

def SubgroupAbelianization : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G X : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [AddCommGroup X] [Module (PadicInt p) X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [ContinuousSMul (PadicInt p) X]
    (π : G →* Multiplicative (Fin d → PadicInt p)), Continuous π → Function.Surjective π →
    ∀ e : Multiplicative X ≃* π.ker, Continuous e →
    ∀ I : Subgroup G, Function.Bijective (π.comp I.subtype) →
      (Function.Surjective (fun i : I => (QuotientGroup.mk i.val :
        TopologicalAbelianization G)) ↔ Function.Injective π)

end B0193.Statements

namespace B0193.Statements

def NormImageComparison : Prop :=
  ∀ (p n m a : ℕ) [Fact p.Prime] (M Y : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M] [AddCommGroup Y] [Module (Series p 1) Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [ContinuousSMul (Series p 1) Y] (f : M →+ Y),
    (∃ z : Fin (p ^ a) → Y, ∀ y : Y, ∃ i x u, y = z i + f x + p • u) →
    let S := Series p 1
    let U := Ideal.span {normElement p n} • (⊤ : Submodule S M)
    let V := Ideal.span {normElement p m} • (⊤ : Submodule S Y)
    let t := quotientRank p U
    Finite (M ⧸ U) → t < (p - 1) * p ^ n → a + t < (p - 1) * p ^ m →
      U = multiples p S M ∧ Module.Finite S Y ∧ V = multiples p S Y ∧
        Finite (Y ⧸ V) ∧ Nat.card (Y ⧸ V) ≤ p ^ (a + t)

def CyclotomicGrowth : Prop :=
  ∀ (p n m a : ℕ) [Fact p.Prime] (M Y : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M] [AddCommGroup Y] [Module (Series p 1) Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [ContinuousSMul (Series p 1) Y]
    (J : Submodule (Series p 1) M) (L : Submodule (Series p 1) Y) (f : J →+ L),
    Finite (M ⧸ J) → Finite (Y ⧸ L) → IsClosed (L : Set Y) →
    (∃ z : Fin (p ^ a) → L, ∀ y : L, ∃ i x u, y = z i + f x + p • u) →
    let S := Series p 1
    let I := Ideal.span {normElement p n}
    let t := quotientRank p (I • (⊤ : Submodule S J))
    Finite (M ⧸ (I • J)) →
    Infinite (Y ⧸ (Ideal.span {normElement p m} • (⊤ : Submodule S Y))) →
      min ((p - 1) * p ^ n) ((p - 1) * p ^ m - a) ≤ t ∧
      p ^ t * Nat.card (M ⧸ J) ≤ Nat.card (M ⧸ (I • J))

end B0193.Statements

namespace B0193

variable {G : Type} [Group G] [TopologicalSpace G]

def abelianProPKernel (p : ℕ) (S : Set G) : Subgroup G :=
  ⨅ U : {U : Subgroup G // IsOpen (U : Set G) ∧ commutator G ≤ U ∧ S ⊆ U ∧
    ∃ n : ℕ, ∀ x : G, x ^ (p ^ n) ∈ U}, U.val

instance (p : ℕ) (S : Set G) : (abelianProPKernel p S).Normal :=
  Subgroup.Normal.of_commutator_le G (by
    unfold abelianProPKernel
    exact le_iInf fun U => U.property.2.1)

namespace Statements

def AbelianProPQuotient : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (S : Set G),
    let N := abelianProPKernel p S
    IsClosed (N : Set G) ∧ S ⊆ N ∧ IsMulCommutative (G ⧸ N) ∧
      TotallySeparatedSpace (G ⧸ N) ∧
      ∀ V : Set G, IsOpen V → (N : Set G) ⊆ V → ∃ k : ℕ, ∀ x : G, x ^ (p ^ k) ∈ V

def AbelianProPLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (S : Set G) (M : Type) [AddCommGroup M] [Module (PadicInt p) M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    [TotallyDisconnectedSpace M] [ContinuousSMul (PadicInt p) M]
    (f : G →* Multiplicative M), Continuous f →
    (S ⊆ f.ker ↔ ∃! g : G ⧸ abelianProPKernel p S →* Multiplicative M,
      Continuous g ∧ g.comp (QuotientGroup.mk' _) = f)

end Statements

end B0193

namespace B0193

open IsMulCommutative in
instance {G : Type} [Group G] [TopologicalSpace G] (p : ℕ) (S : Set G) :
    CommGroup (G ⧸ abelianProPKernel p S) := by
  have : IsMulCommutative (G ⧸ abelianProPKernel p S) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (by
      unfold abelianProPKernel
      exact le_iInf fun i => i.property.2.1)
  exact { (inferInstance : Group (G ⧸ abelianProPKernel p S)) with mul_comm := mul_comm' }

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]

def finiteInertia : Set (Ω ≃ₐ[K] Ω) :=
  {σ | ∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
    ∀ x : integralClosure ℤ Ω, σ.toRingEquiv.toIntAlgEquiv.mapIntegralClosure x - x ∈ P}

def realConjugations : Set (Ω ≃ₐ[K] Ω) :=
  {σ | ∃ w : Ω →+* ℂ, ∀ x, w (σ x) = star (w x)}

def ordinaryRelations : Set (Ω ≃ₐ[K] Ω) :=
  finiteInertia K Ω ∪ realConjugations K Ω

abbrev unramifiedKernel (p : ℕ) (H : Subgroup (Ω ≃ₐ[K] Ω)) :=
  abelianProPKernel p (H.subtype ⁻¹' ordinaryRelations K Ω)

abbrev unramifiedModule (p : ℕ) (H : Subgroup (Ω ≃ₐ[K] Ω)) :=
  Additive (H ⧸ unramifiedKernel K Ω p H)

namespace Statements

def UnramifiedModule : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω] (H : Subgroup (Ω ≃ₐ[K] Ω)),
    IsClosed (H : Set (Ω ≃ₐ[K] Ω)) →
    let X := unramifiedModule K Ω p H
    CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X ∧
      ∃! μ : Module (PadicInt p) X, letI := μ
        ContinuousSMul (PadicInt p) X

def RealSplitting : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (σ : Ω ≃ₐ[K] Ω),
    σ ∈ realConjugations K Ω → σ ^ 2 = 1 ∧
      ∀ (G : Type) [Group G] [IsMulTorsionFree G] (f : (Ω ≃ₐ[K] Ω) →* G), f σ = 1

def OrdinaryConjugation : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (σ τ : Ω ≃ₐ[K] Ω),
    σ ∈ ordinaryRelations K Ω → τ * σ * τ⁻¹ ∈ ordinaryRelations K Ω

end Statements

end B0193

namespace B0193.Statements

def AbelianProPMap : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G D : Type) [Group G] [TopologicalSpace G]
    [Group D] [TopologicalSpace D] (S : Set G) (T : Set D) (f : G →* D),
    Continuous f → Set.MapsTo f S T →
    abelianProPKernel p S ≤ (abelianProPKernel p T).comap f ∧
      ∃! g : G ⧸ abelianProPKernel p S →* D ⧸ abelianProPKernel p T,
        Continuous g ∧ ∀ x : G, g (QuotientGroup.mk x) = QuotientGroup.mk (f x)

def UnramifiedRestriction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω] (H : Subgroup (Ω ≃ₐ[K] Ω)) [H.Normal],
    IsClosed (H : Set (Ω ≃ₐ[K] Ω)) →
    let N := (unramifiedKernel K Ω p H).map H.subtype
    N.Normal ∧ IsClosed (N : Set (Ω ≃ₐ[K] Ω)) ∧
      ∀ J : Subgroup (Ω ≃ₐ[K] Ω), ∀ h : H ≤ J,
      ∃! g : H ⧸ unramifiedKernel K Ω p H →* J ⧸ unramifiedKernel K Ω p J,
        Continuous g ∧ ∀ x : H,
          g (QuotientGroup.mk x) = QuotientGroup.mk (Subgroup.inclusion h x)

def UnramifiedExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω D : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω] [Group D] [TopologicalSpace D] [T2Space D]
    (π : (Ω ≃ₐ[K] Ω) →* D), Continuous π → Function.Surjective π →
    let H := π.ker
    let N := (unramifiedKernel K Ω p H).map H.subtype
    ∃ hn : N.Normal, letI := hn
      IsClosed (N : Set (Ω ≃ₐ[K] Ω)) ∧
      ∃ q : (Ω ≃ₐ[K] Ω) ⧸ N →* D, Continuous q ∧ Function.Surjective q ∧
        q.comp (QuotientGroup.mk' N) = π ∧
        (∃ e : H ⧸ unramifiedKernel K Ω p H ≃* q.ker, Continuous e ∧
          Continuous e.symm ∧ ∀ x : H, (e (QuotientGroup.mk x)).val = QuotientGroup.mk x.val) ∧
        ∀ I : Subgroup (Ω ≃ₐ[K] Ω), (I : Set (Ω ≃ₐ[K] Ω)) ⊆ ordinaryRelations K Ω →
          Set.InjOn q (I.map (QuotientGroup.mk' N) : Set ((Ω ≃ₐ[K] Ω) ⧸ N))

end B0193.Statements

namespace B0193.Statements

def UnramifiedAction : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ContinuousSMul (PadicInt p) X ∧
      ∃! μ : Module (Series p d) X, letI := μ
        ContinuousSMul (Series p d) X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : Series p d) • x = a • x) ∧
        ∀ (i : Fin d) (g : Ω ≃ₐ[K] Ω), π g = .ofAdd (Pi.single i 1) → ∀ x : π.ker,
          ((1 : Series p d) + (MvPowerSeries.X i : Series p d)) • j x =
            j (MulAut.conjNormal g x)

def UnramifiedSurjection : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    (H J : Subgroup (Ω ≃ₐ[K] Ω)) (h : H ≤ J),
    (∀ y : J, ∃ x : H, ∃ t : J, t.val ∈ ordinaryRelations K Ω ∧
      y = Subgroup.inclusion h x * t) →
    let U := unramifiedKernel K Ω p H
    let V := unramifiedKernel K Ω p J
    ∃! g : H ⧸ U →* J ⧸ V, Continuous g ∧
      (∀ x : H, g (QuotientGroup.mk x) = QuotientGroup.mk (Subgroup.inclusion h x)) ∧
      Function.Surjective g ∧ g.ker = (V.comap (Subgroup.inclusion h)).map (QuotientGroup.mk' U)

end B0193.Statements

namespace B0193.Statements

open scoped Pointwise

def AbsoluteInertia : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsIntegral K Ω]
    (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
    let G := Ω ≃ₐ[K] Ω
    IsClosed (P.inertia G : Set G) ∧ IsClosed (MulAction.stabilizer G P : Set G) ∧
      P.inertia G ≤ MulAction.stabilizer G P ∧ (P.inertia G : Set G) ⊆ finiteInertia K Ω

def PrimeConjugacy : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [IsAlgClosure K Ω]
    (H : Subgroup (Ω ≃ₐ[K] Ω)), IsClosed (H : Set (Ω ≃ₐ[K] Ω)) →
    ∀ (P Q : Ideal (integralClosure ℤ Ω)) [P.IsPrime] [Q.IsPrime],
    (∀ x : integralClosure ℤ Ω, (∀ g : H, g.val • x = x) → (x ∈ P ↔ x ∈ Q)) ↔
      ∃ g : H, Q = g.val • P ∧
        Q.inertia (Ω ≃ₐ[K] Ω) = (P.inertia (Ω ≃ₐ[K] Ω)).map (MulAut.conj g.val)

def InertiaSection : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω D : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω] [CommGroup D] [TopologicalSpace D] [T2Space D]
    (π : (Ω ≃ₐ[K] Ω) →* D), Continuous π → Function.Surjective π →
    let N := (unramifiedKernel K Ω p π.ker).map π.ker.subtype
    ∃ hn : N.Normal, letI := hn
      ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
      let I := P.inertia (Ω ≃ₐ[K] Ω)
      let f := QuotientGroup.mk' N
      ∃! s : I.map π →* (Ω ≃ₐ[K] Ω) ⧸ N, Continuous s ∧
        (∀ x : I, s ⟨π x.val, x.val, x.property, rfl⟩ = f x.val) ∧
        s.range = I.map f ∧ ∀ g : MulAction.stabilizer (Ω ≃ₐ[K] Ω) P,
          ∀ y : I.map π, Commute (f g.val) (s y)

end B0193.Statements

namespace B0193

def inertiaDifferences {G : Type} [Group G] (H I : Subgroup G) [H.Normal]
    (S : Set G) : Set H :=
  {x | (∃ (i : I) (y : H), x = MulAut.conjNormal i.val y * y⁻¹) ∨
    ∃ i : I, x.val * i.val ∈ S}

namespace Statements

def RestrictionRelations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H I : Subgroup G) [H.Normal] (S : Set G),
    IsClosed (H : Set G) → IsClosed (I : Set G) → (I : Set G) ⊆ S →
    (∀ g : G, ∃ h : H, ∃ i : I, h.val * i.val = g) →
    (abelianProPKernel p S).comap H.subtype =
      (abelianProPKernel p (H.subtype ⁻¹' S) ⊔
        Subgroup.closure (inertiaDifferences H I S)).topologicalClosure

def OrdinaryRestrictionKernel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω] (H : Subgroup (Ω ≃ₐ[K] Ω)) [H.Normal],
    IsClosed (H : Set (Ω ≃ₐ[K] Ω)) →
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
    let G := Ω ≃ₐ[K] Ω
    let I := P.inertia G
    let S := ordinaryRelations K Ω
    let U := unramifiedKernel K Ω p H
    (∀ g : G, ∃ h : H, ∃ i : I, h.val * i.val = g) →
    ∃ f : H ⧸ U →* G ⧸ abelianProPKernel p S, Continuous f ∧ Function.Surjective f ∧
      (∀ h : H, f (QuotientGroup.mk h) = QuotientGroup.mk h.val) ∧
      f.ker = (Subgroup.closure (QuotientGroup.mk' U ''
        inertiaDifferences H I S)).topologicalClosure

end Statements

end B0193

namespace B0193.Statements

def AdditiveSeparation : Prop :=
  ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M] (V : AddSubgroup M),
    IsClosed (V : Set M) → TotallySeparatedSpace (M ⧸ V)

def ProcyclicRestriction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G D Y ι : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [T2Space D] [AddCommGroup Y] [Module (PadicInt p) Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [ContinuousSMul (PadicInt p) Y] [Finite ι]
    (S : Set G) (f : G →* D) (e : Multiplicative Y →* D) (s : PadicInt p → D)
    (g : D) (c : Module.End (PadicInt p) Y) (y : ι → Y),
    let N := abelianProPKernel p S
    let T := insert g (Set.range fun i => e (.ofAdd (y i)) * g)
    Continuous f → Function.Surjective f → f.ker ≤ N →
    Continuous e → Continuous s → Continuous c → (∀ n : ℕ, s n = g ^ n) →
    Function.Bijective (fun z : Y × PadicInt p => e (.ofAdd z.1) * s z.2) →
    (∀ x : Y, g * e (.ofAdd x) = e (.ofAdd (c x)) * g) →
    T ⊆ f '' S → (∀ w ∈ S, ∃ t : D, ∃ u ∈ T,
      t * f w * t⁻¹ ∈ (Subgroup.zpowers u).topologicalClosure) →
    ∀ x : Y, e (.ofAdd x) ∈ N.map f ↔ x ∈ relations c y

end B0193.Statements

namespace B0193

def procyclicLayer {p : ℕ} [Fact p.Prime] {D : Type} [Group D]
    (π : D →* Multiplicative (PadicInt p)) (k : ℕ) : Subgroup D where
  carrier := {d | ∃ a : PadicInt p, (π d).toAdd = k * a}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x z ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_mul, toAdd_mul, ha, hb, mul_add]⟩
  inv_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨-a, by rw [map_inv, toAdd_inv, ha, mul_neg]⟩

namespace Statements

def ProcyclicLayerRelations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D Y ι : Type) [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
    [AddCommGroup Y] [Module (PadicInt p) Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] [ContinuousSMul (PadicInt p) Y]
    [Finite ι] (π : D →* Multiplicative (PadicInt p)) (e : Multiplicative Y →* D)
    (r : ι → Multiplicative (PadicInt p) →* D) (o : ι) (S : Set D)
    (c : Module.End (PadicInt p) Y) (y : ι → Y),
    let g := r o (.ofAdd 1)
    Continuous π → Continuous e → Function.Injective e → e.range = π.ker →
    (∀ i, Continuous (r i)) → (∀ i a, π (r i a) = a) →
    Continuous c → (∀ x : Y, g * e (.ofAdd x) = e (.ofAdd (c x)) * g) →
    (∀ i, r i (.ofAdd 1) = e (.ofAdd (y i)) * g) →
    (∀ i a, r i a ∈ S) → (∀ w ∈ S, ∃ t : D, ∃ i a, t * w * t⁻¹ = r i a) →
    ∀ k : ℕ, 0 < k →
    let L := procyclicLayer π k
    ∀ x : Y, e (.ofAdd x) ∈ (abelianProPKernel p (L.subtype ⁻¹' S)).map L.subtype ↔
      x ∈ (relations c y).map (∑ j ∈ Finset.range k, c ^ j)

end Statements

end B0193

namespace B0193.Statements

def AbelianProPDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G D : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group D] [TopologicalSpace D] [T2Space D]
    (S : Set G) (f : G →* D), Continuous f → Function.Surjective f →
    f.ker ≤ abelianProPKernel p S →
    abelianProPKernel p S = (abelianProPKernel p (f '' S)).comap f

def OrdinaryLayerRelations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω ι : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω] [Finite ι]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p)), Continuous π → Function.Surjective π →
    ∀ (P : ι → Ideal (integralClosure ℤ Ω)) (o : ι),
    let G := Ω ≃ₐ[K] Ω
    let I := fun i => (P i).inertia G
    (∀ i, (P i).IsMaximal) → (∀ i, (I i).map π = ⊤) →
    (∀ w ∈ finiteInertia K Ω, π w ≠ 1 → ∃ t : G, ∃ i, t * w * t⁻¹ ∈ I i) →
    ∀ (g : ι → G), (∀ i, g i ∈ I i) → ∀ hg : ∀ i, π (g i) = .ofAdd 1,
    let Y := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
    let y := fun i => j ⟨g i * (g o)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hg, hg,
      mul_inv_cancel]⟩
    ∃ μ : Module (PadicInt p) Y, letI := μ
      ContinuousSMul (PadicInt p) Y ∧ ∃ c : Module.End (PadicInt p) Y,
        Continuous c ∧ (∀ x, c (j x) = j (MulAut.conjNormal (g o) x)) ∧
        ∀ k : ℕ, 0 < k →
        let L := procyclicLayer π k
        ∀ x : π.ker, x.val ∈ (unramifiedKernel K Ω p L).map L.subtype ↔
          j x ∈ (relations c y).map (∑ a ∈ Finset.range k, c ^ a)

end B0193.Statements

namespace B0193

open NumberField
open scoped Pointwise

noncomputable def integerEmbedding (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] :
    𝓞 K →+* integralClosure ℤ Ω :=
  ((algebraMap K Ω).comp (algebraMap (𝓞 K) K)).codRestrict (integralClosure ℤ Ω)
    fun x => map_isIntegral_int (algebraMap K Ω) x.2

namespace Statements

def FiniteRamification : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (S : Set (Ω ≃ₐ[K] Ω)), IsCompact S → 1 ∉ S →
    {v : Ideal (𝓞 K) | ∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
      P.comap (integerEmbedding K Ω) = v ∧ ∃ g ∈ S, g ∈ P.inertia (Ω ≃ₐ[K] Ω)}.Finite

def ContractionConjugacy : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (P Q : Ideal (integralClosure ℤ Ω)) [P.IsPrime] [Q.IsPrime],
    P.comap (integerEmbedding K Ω) = Q.comap (integerEmbedding K Ω) ↔
      ∃ g : Ω ≃ₐ[K] Ω, Q = g • P ∧
        Q.inertia (Ω ≃ₐ[K] Ω) = (P.inertia (Ω ≃ₐ[K] Ω)).map (MulAut.conj g)

def InertiaRepresentatives : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p)), Continuous π →
    let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, π w ≠ 1) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal →
      (Q.inertia G).map π ≠ ⊥ → (Q.inertia G).map π = ⊤) →
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (P : ι → Ideal (integralClosure ℤ Ω)),
      Function.Injective (fun i => (P i).comap (integerEmbedding K Ω)) ∧
      (∀ i, (P i).IsMaximal ∧ ((P i).inertia G).map π = ⊤) ∧
      ∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (Q.inertia G).map π ≠ ⊥ →
        ∃ i, ∃ g : G, P i = g • Q ∧ (P i).inertia G = (Q.inertia G).map (MulAut.conj g)

end Statements

end B0193

namespace B0193.Statements

def OrdinaryNormRecurrence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p)), Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, π w ≠ 1) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal →
      (Q.inertia G).map π ≠ ⊥ → (Q.inertia G).map π = ⊤) →
    let Y := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
    ∃ μ : Module (PadicInt p) Y, letI := μ
      ContinuousSMul (PadicInt p) Y ∧ ∃ c : Module.End (PadicInt p) Y,
        Continuous c ∧ (∃ g : G, π g = .ofAdd 1 ∧ ∀ x, c (j x) = j (MulAut.conjNormal g x)) ∧
        ∃ J : ℕ → Submodule (PadicInt p) Y, ∀ k : ℕ, 0 < k →
          let L := procyclicLayer π k
          (∃ h : π.ker ≤ L, ∃ f : Y →+ unramifiedModule K Ω p L,
            Continuous f ∧ Function.Surjective f ∧
            (∀ x, f (j x) = .ofMul (QuotientGroup.mk (Subgroup.inclusion h x))) ∧
            f.ker = (J k).toAddSubgroup) ∧
          ∀ l : ℕ, 0 < l → J (k * l) = (J k).map (∑ i ∈ Finset.range l, c ^ (k * i))

end B0193.Statements

namespace B0193.Statements

def RadicalDivisibility : Prop :=
  ∀ (R M : Type) [CommRing R] [TopologicalSpace R] [CompactSpace R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M] [ContinuousSMul R M]
    (Z : Submodule R M), IsClosed (Z : Set M) → ∀ S : Set M,
    (∀ x ∈ S, ∃ y ∈ S, ∃ r ∈ Ring.jacobson R, x - r • y ∈ Z) → S ⊆ Z

def OrdinaryStabilization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p)), Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, π w ≠ 1) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal →
      (Q.inertia G).map π ≠ ⊥ → (Q.inertia G).map π = ⊤) →
    let Y := unramifiedModule K Ω p π.ker
    let L := fun n : ℕ => procyclicLayer π (p ^ n)
    let A := fun n => unramifiedModule K Ω p (L n)
    let E := fun n => Finite (A n) ∧ Finite (A (n + 1)) ∧ Nat.card (A n) = Nat.card (A (n + 1))
    (Finite Y ↔ ∃ n, E n) ∧ ∀ n, E n → ∀ m ≥ n,
      ∃ h : π.ker ≤ L m, ∃ e : Y ≃+ A m, ∀ x : π.ker,
        e (.ofMul (QuotientGroup.mk x)) = .ofMul (QuotientGroup.mk (Subgroup.inclusion h x))

end B0193.Statements

namespace B0193.Statements

def RadicalContraction : Prop :=
  ∀ (R M : Type) [CommRing R] [TopologicalSpace R] [CompactSpace R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M] [ContinuousSMul R M]
    (S : ℕ → Set M), Antitone S →
    (∀ n, ∀ x ∈ S (n + 1), ∃ y ∈ S n, ∃ r ∈ Ring.jacobson R, x = r • y) →
    ∀ U : AddSubgroup M, IsOpen (U : Set M) → ∃ n, S n ⊆ U

def QuotientLimit : Prop :=
  ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
    (J : ℕ → AddSubgroup M), Antitone J → (∀ n, IsClosed (J n : Set M)) →
    (∀ U : AddSubgroup M, IsOpen (U : Set M) → ∃ n, J n ≤ U) →
    ∀ Z : AddSubgroup M, IsClosed (Z : Set M) → ∀ x : ℕ → M,
    (∀ n, x (n + 1) - x n ∈ J n ⊔ Z) →
    ∃! a : M ⧸ Z, ∃ y : M, QuotientAddGroup.mk y = a ∧ ∀ n, y - x n ∈ J n ⊔ Z

def OrdinaryQuotientLimit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p)), Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, π w ≠ 1) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal →
      (Q.inertia G).map π ≠ ⊥ → (Q.inertia G).map π = ⊤) →
    let Y := unramifiedModule K Ω p π.ker
    let L := fun n : ℕ => procyclicLayer π (p ^ n)
    let A := fun n => unramifiedModule K Ω p (L n)
    ∃ h : ∀ n, π.ker ≤ L n, ∃ f : ∀ n, Y →+ A n,
      (∀ n, Continuous (f n) ∧ Function.Surjective (f n) ∧ ∀ x : π.ker,
        f n (.ofMul (QuotientGroup.mk x)) =
          .ofMul (QuotientGroup.mk (Subgroup.inclusion (h n) x))) ∧
      Antitone (fun n => (f n).ker) ∧
      (∀ U : AddSubgroup Y, IsOpen (U : Set Y) → ∃ n, (f n).ker ≤ U) ∧
      ∀ Z : AddSubgroup Y, IsClosed (Z : Set Y) →
        let B := fun n => A n ⧸ Z.map (f n)
        let q := fun n y => (QuotientAddGroup.mk (f n y) : B n)
        ∀ x : (n : ℕ) → B n, (∀ n, ∃ y, q n y = x n ∧ q (n + 1) y = x (n + 1)) →
          ∃! a : Y ⧸ Z, ∃ y : Y, QuotientAddGroup.mk y = a ∧ ∀ n, q n y = x n

end B0193.Statements

namespace B0193.Statements

def OrdinaryQuotientStabilization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p)), Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, π w ≠ 1) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal →
      (Q.inertia G).map π ≠ ⊥ → (Q.inertia G).map π = ⊤) →
    let Y := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
    let L := fun n : ℕ => procyclicLayer π (p ^ n)
    let A := fun n => unramifiedModule K Ω p (L n)
    ∀ Z : AddSubgroup Y, IsClosed (Z : Set Y) →
      (∀ g : G, π g = .ofAdd 1 → ∀ x : π.ker, j x ∈ Z → j (MulAut.conjNormal g x) ∈ Z) →
      ∀ (h : ∀ n, π.ker ≤ L n) (f : ∀ n, Y →+ A n),
      (∀ n, ∀ x : π.ker, f n (j x) = .ofMul (QuotientGroup.mk (Subgroup.inclusion (h n) x))) →
      let B := fun n => A n ⧸ Z.map (f n)
      let E := fun n => Finite (B n) ∧ Finite (B (n + 1)) ∧ Nat.card (B n) = Nat.card (B (n + 1))
      (Finite (Y ⧸ Z) ↔ ∃ n, E n) ∧ ∀ n, E n → ∀ m ≥ n,
        ∃ e : (Y ⧸ Z) ≃+ B m, ∀ y, e (QuotientAddGroup.mk y) = QuotientAddGroup.mk (f m y)

end B0193.Statements

namespace B0193.Statements

def AbsoluteTransport : Prop :=
  ∀ (E K Ω : Type) [Field E] [Field K] [Field Ω] [Algebra E Ω] [Algebra K Ω]
    [CharZero E] [CharZero K] [IsAlgClosure E Ω] [IsAlgClosure K Ω]
    (τ : Ω ≃+* Ω) (f : (Ω ≃ₐ[E] Ω) → (Ω ≃ₐ[K] Ω)),
    (∀ g x, f g (τ x) = τ (g x)) →
    Continuous f ∧ (∀ g, f g ∈ finiteInertia K Ω ↔ g ∈ finiteInertia E Ω) ∧
      ∀ g, f g ∈ realConjugations K Ω ↔ g ∈ realConjugations E Ω

def OrdinaryBaseChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω] (E : IntermediateField K Ω)
    (H : Subgroup (Ω ≃ₐ[K] Ω)), H ≤ E.fixingSubgroup →
    let f := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
    let J := H.comap f
    ∃ e : unramifiedModule E Ω p J ≃+ unramifiedModule K Ω p H,
      Continuous e ∧ Continuous e.symm ∧ ∀ x : J,
        e (.ofMul (QuotientGroup.mk x)) =
          .ofMul (QuotientGroup.mk (⟨f x.val, x.property⟩ : H))

def OrdinaryTraceStabilization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p)), Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, π w ≠ 1) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal →
      (Q.inertia G).map π ≠ ⊥ → (Q.inertia G).map π = ⊤) →
    ∀ (τ : Ω ≃+* Ω) (α : G →* G), (∀ g x, α g (τ x) = τ (g x)) →
    (∀ g, π (α g) = π g) → ∀ r : ℕ,
    let Y := unramifiedModule K Ω p π.ker
    let L := fun n : ℕ => procyclicLayer π (p ^ n)
    let A := fun n => unramifiedModule K Ω p (L n)
    let j := fun (H : Subgroup G) (x : H) =>
      (Additive.ofMul (QuotientGroup.mk x) : unramifiedModule K Ω p H)
    ∃ h : ∀ n, π.ker ≤ L n, ∃ f : ∀ n, Y →+ A n,
    ∃ P : Y →+ Y, ∃ Q : ∀ n, A n →+ A n,
      Continuous P ∧ (∀ x : π.ker, ∃ y : ℕ → π.ker,
        (∀ i, (y i).val = α^[i] x.val) ∧ P (j π.ker x) = ∑ i ∈ Finset.range r, j π.ker (y i)) ∧
      (∀ n, Continuous (f n) ∧ Function.Surjective (f n) ∧ Continuous (Q n) ∧
        (∀ x : π.ker, f n (j π.ker x) = j (L n) (Subgroup.inclusion (h n) x)) ∧
        (∀ x : L n, ∃ y : ℕ → L n, (∀ i, (y i).val = α^[i] x.val) ∧
          Q n (j (L n) x) = ∑ i ∈ Finset.range r, j (L n) (y i)) ∧
        ∀ x, f n (P x) = Q n (f n x)) ∧
      let B := fun n => A n ⧸ (Q n).range
      let D := fun n => Finite (B n) ∧ Finite (B (n + 1)) ∧ Nat.card (B n) = Nat.card (B (n + 1))
      (Finite (Y ⧸ P.range) ↔ ∃ n, D n) ∧ ∀ n, D n → ∀ m ≥ n,
        ∃ e : (Y ⧸ P.range) ≃+ B m, ∀ y, e (QuotientAddGroup.mk y) = QuotientAddGroup.mk (f m y)

end B0193.Statements

namespace B0193.Statements

def AbelianConjugation : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω)
    (D C : Type) [CommGroup D] [Group C] (q : (Ω ≃ₐ[K] Ω) →* D),
    q.ker ≤ E.fixingSubgroup →
    let f := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
    ∀ π : (Ω ≃ₐ[E] Ω) →* C, (∀ g h, q (f g) = q (f h) → π g = π h) →
    ∀ τ : Ω ≃ₐ[K] Ω, ∃! α : MulAut (Ω ≃ₐ[E] Ω),
      (∀ g x, α g (τ x) = τ (g x)) ∧ ∀ g, π (α g) = π g

def FinitePadicImage : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M N : Type) [AddCommGroup M] [Module (PadicInt p) M]
    [AddCommGroup N] [Finite N] (f : M →+ N), Function.Surjective f →
    ∃ k : ℕ, Nat.card N = p ^ k

def OrdinaryQuotientGrowth : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p)), Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, π w ≠ 1) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal →
      (Q.inertia G).map π ≠ ⊥ → (Q.inertia G).map π = ⊤) →
    let Y := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
    let L := fun n : ℕ => procyclicLayer π (p ^ n)
    let A := fun n => unramifiedModule K Ω p (L n)
    ∀ Z : AddSubgroup Y, IsClosed (Z : Set Y) →
      (∀ g : G, π g = .ofAdd 1 → ∀ x : π.ker, j x ∈ Z → j (MulAut.conjNormal g x) ∈ Z) →
      ∀ (h : ∀ n, π.ker ≤ L n) (f : ∀ n, Y →+ A n),
      (∀ n, ∀ x : π.ker, f n (j x) = .ofMul (QuotientGroup.mk (Subgroup.inclusion (h n) x))) →
      let B := fun n => A n ⧸ Z.map (f n)
      Infinite (Y ⧸ Z) → ∀ n, Finite (B (n + 1)) →
        Finite (B n) ∧ p * Nat.card (B n) ≤ Nat.card (B (n + 1))

end B0193.Statements

namespace B0193

noncomputable def axisHom (p : ℕ) [Fact p.Prime] (D : Type) [CommGroup D] (n : ℕ) :
    Multiplicative (PadicInt p) →* Multiplicative (PadicInt p) × D where
  toFun x := (.ofAdd ((p : PadicInt p) ^ n * x.toAdd), 1)
  map_one' := by simp
  map_mul' x y := by simp [mul_add]

noncomputable def axisSubgroup {p : ℕ} [Fact p.Prime] {D G : Type} [CommGroup D] [Group G]
    (q : G →* Multiplicative (PadicInt p) × D) (n : ℕ) : Subgroup G :=
  (axisHom p D n).range.comap q

namespace Statements

def AxisFixedField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    ∀ n : ℕ, let H := axisSubgroup q n
    let E := IntermediateField.fixedField H
    E.fixingSubgroup = H ∧ FiniteDimensional K E ∧ IsGalois K E

def AxisRestriction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → ∀ n : ℕ,
    let E := IntermediateField.fixedField (axisSubgroup q n)
    let f := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
    ∃! π : (Ω ≃ₐ[E] Ω) →* Multiplicative (PadicInt p),
      Continuous π ∧ Function.Surjective π ∧
      (∀ g, axisHom p D n (π g) = q (f g)) ∧ π.ker = q.ker.comap f ∧
      (∀ j : ℕ, procyclicLayer π (p ^ j) = (axisSubgroup q (n + j)).comap f) ∧
      ∀ P : Ideal (integralClosure ℤ Ω),
        (P.inertia (Ω ≃ₐ[E] Ω)).map π =
          ((P.inertia (Ω ≃ₐ[K] Ω)).map q).comap (axisHom p D n)

end Statements

end B0193

namespace B0193

def traceImage {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p r : ℕ)
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (α : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[K] Ω)) :
    AddSubgroup (unramifiedModule K Ω p H) :=
  AddSubgroup.closure {z | ∃ x : H, ∃ y : ℕ → H, (∀ i, (y i).val = α^[i] x.val) ∧
    z = ∑ i ∈ Finset.range r, Additive.ofMul (QuotientGroup.mk (y i))}

abbrev traceCokernel {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p r : ℕ)
    (H : Subgroup (Ω ≃ₐ[K] Ω)) (α : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[K] Ω)) :=
  unramifiedModule K Ω p H ⧸ traceImage p r H α

def traceOrders (p : ℕ) (Y : Type) (B : ℕ → Type) : Prop :=
  let D := fun n => Finite (B n) ∧ Finite (B (n + 1)) ∧ Nat.card (B n) = Nat.card (B (n + 1))
  (Finite Y ↔ ∃ n, D n) ∧
  (∀ n, D n → ∀ j ≥ n, Finite (B j) ∧ Nat.card (B j) = Nat.card Y) ∧
  (Infinite Y → ∀ n, Finite (B (n + 1)) → Finite (B n) ∧ p * Nat.card (B n) ≤ Nat.card (B (n + 1)))

namespace Statements

def TraceBaseChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω] (E : IntermediateField K Ω)
    (H : Subgroup (Ω ≃ₐ[K] Ω)), H ≤ E.fixingSubgroup →
    let f := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
    ∀ (α : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[E] Ω)) (β : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[K] Ω)),
      (∀ g, f (α g) = β (f g)) →
      Nonempty (traceCokernel p r (H.comap f) α ≃+ traceCokernel p r H β)

def ProcyclicTraceOrders : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p)), Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, π w ≠ 1) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal →
      (Q.inertia G).map π ≠ ⊥ → (Q.inertia G).map π = ⊤) →
    ∀ (τ : Ω ≃+* Ω) (α : G →* G), (∀ g x, α g (τ x) = τ (g x)) →
    (∀ g, π (α g) = π g) → ∀ r : ℕ,
    traceOrders p (traceCokernel p r π.ker α)
      (fun j => traceCokernel p r (procyclicLayer π (p ^ j)) α)

def AxisTraceOrders : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → ∀ n : ℕ,
    let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
      (P.inertia G).map q ≠ ⊥ → (axisHom p D n).range ≤ (P.inertia G).map q) →
    ∀ (τ : G) (r : ℕ), let β := (MulAut.conj τ).toMonoidHom
    traceOrders p (traceCokernel p r q.ker β)
      (fun j => traceCokernel p r (axisSubgroup q (n + j)) β)

end Statements

end B0193

namespace B0193.Statements

def TraceLift : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) [Fact p.Prime] (r : ℕ)
    (H : Subgroup (Ω ≃ₐ[K] Ω)) [H.Normal] (τ σ : Ω ≃ₐ[K] Ω),
    (QuotientGroup.mk τ : (Ω ≃ₐ[K] Ω) ⧸ H) = QuotientGroup.mk σ →
    traceImage p r H (MulAut.conj τ).toMonoidHom =
      traceImage p r H (MulAut.conj σ).toMonoidHom

end B0193.Statements

namespace B0193.Statements

open NumberField
open scoped Pointwise

def DecompositionCosets : Prop :=
  ∀ (G D X : Type) [Group G] [CommGroup D] [MulAction G X] (q : G →* D),
    Function.Surjective q → ∀ (x : X) (H : Subgroup G), q.ker ≤ H →
    H.map q ≤ (MulAction.stabilizer G x).map q → ∀ g k : G,
    (QuotientGroup.mk (q g) : D ⧸ (MulAction.stabilizer G x).map q) =
      QuotientGroup.mk (q k) ↔ ∃ h : H, k • x = h.val • (g • x)

def DecompositionPrimes : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (D : Type) [CommGroup D] (q : (Ω ≃ₐ[K] Ω) →* D), Function.Surjective q →
    ∀ (H : Subgroup (Ω ≃ₐ[K] Ω)), IsClosed (H : Set (Ω ≃ₐ[K] Ω)) → q.ker ≤ H →
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
    let J := (MulAction.stabilizer (Ω ≃ₐ[K] Ω) P).map q
    H.map q ≤ J →
    let E := IntermediateField.fixedField H
    let v := P.comap (integerEmbedding K Ω)
    ∃ e : (D ⧸ J) ≃ v.primesOver (𝓞 E), ∀ g : Ω ≃ₐ[K] Ω,
      (e (QuotientGroup.mk (q g))).val = (g • P).comap (integerEmbedding E Ω)

end B0193.Statements

namespace B0193.Statements

open NumberField
open scoped Pointwise

def AxisPrimes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → ∀ (n : ℕ) (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
    let J := (MulAction.stabilizer (Ω ≃ₐ[K] Ω) P).map q
    (axisHom p D n).range ≤ J →
    let L := IntermediateField.fixedField q.ker
    let E := IntermediateField.fixedField (axisSubgroup q n)
    let v := P.comap (integerEmbedding K Ω)
    J.FiniteIndex ∧ Nat.card (v.primesOver (𝓞 L)) = J.index ∧
      Nat.card (v.primesOver (𝓞 E)) = J.index ∧
      ∃ e : v.primesOver (𝓞 L) ≃ v.primesOver (𝓞 E),
        ∀ w : v.primesOver (𝓞 L), ∃ g : Ω ≃ₐ[K] Ω,
          w.val = (g • P).comap (integerEmbedding L Ω) ∧
          (e w).val = (g • P).comap (integerEmbedding E Ω)

def AxisThreshold : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Type) [CommGroup D] (m b : ℕ),
    (∀ y : D, y ^ (p ^ m) = 1) → ∀ I : Subgroup (Multiplicative (PadicInt p) × D),
    (∀ x : PadicInt p, ∃ y : D, (Multiplicative.ofAdd ((p : PadicInt p) ^ b * x), y) ∈ I) →
    ∀ n ≥ m + b, (axisHom p D n).range ≤ I

end B0193.Statements

namespace B0193

abbrev PadicPlane (p : ℕ) [Fact p.Prime] :=
  Multiplicative (PadicInt p) × Multiplicative (PadicInt p)

noncomputable def planeReduction (p m : ℕ) [Fact p.Prime] :
    PadicPlane p →* Multiplicative (PadicInt p) × Multiplicative (ZMod (p ^ m)) where
  toFun x := (x.1, .ofAdd (PadicInt.toZModPow m x.2.toAdd))
  map_one' := by simp
  map_mul' x y := by simp

namespace Statements

open NumberField
open scoped Pointwise

def PlaneReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) [TopologicalSpace (Multiplicative (ZMod (p ^ m)))]
    [DiscreteTopology (Multiplicative (ZMod (p ^ m)))],
    let f := planeReduction p m
    Continuous f ∧ Function.Surjective f ∧
      ∀ x : PadicPlane p, x ∈ f.ker ↔ x.1 = 1 ∧ (p : PadicInt p) ^ m ∣ x.2.toAdd

def ReductionIndex : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Subgroup (PadicPlane p)) (m : ℕ),
    let U := J.map (planeReduction p m)
    U.index ∣ J.index ∧ ∀ l : ℕ,
      (∀ y : PadicInt p, (1, Multiplicative.ofAdd ((p : PadicInt p) ^ l * y)) ∈ J) →
      (l ≤ m → U.index = J.index) ∧
      (l < m → (1, Multiplicative.ofAdd ((p : ZMod (p ^ m)) ^ (m - 1))) ∈ U)

def RectangularPrimes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (q : (Ω ≃ₐ[K] Ω) →* PadicPlane p),
    Continuous q → Function.Surjective q →
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal] (b : ℕ),
    let G := Ω ≃ₐ[K] Ω
    let J := (MulAction.stabilizer G P).map q
    (∀ x : PadicInt p, ∃ y, (Multiplicative.ofAdd ((p : PadicInt p) ^ b * x), y) ∈
      (P.inertia G).map q) →
    ∀ (m n : ℕ), m + b ≤ n →
    let f := (planeReduction p m).comp q
    let E := IntermediateField.fixedField (axisSubgroup f n)
    let v := P.comap (integerEmbedding K Ω)
    let s := Nat.card (v.primesOver (𝓞 E))
    (axisHom p (Multiplicative (ZMod (p ^ m))) n).range ≤ (P.inertia G).map f ∧
      0 < s ∧ s ∣ J.index ∧ ∀ l : ℕ,
      (∀ y : PadicInt p, (1, Multiplicative.ofAdd ((p : PadicInt p) ^ l * y)) ∈ J) →
      (l ≤ m → s = J.index) ∧
      (l < m → (1, Multiplicative.ofAdd ((p : ZMod (p ^ m)) ^ (m - 1))) ∈
        (MulAction.stabilizer G P).map f)

end Statements

end B0193

namespace B0193

noncomputable def planeDet {p : ℕ} [Fact p.Prime] (x y : PadicPlane p) : PadicInt p :=
  x.1.toAdd * y.2.toAdd - y.1.toAdd * x.2.toAdd

namespace Statements

open scoped Pointwise

def PlaneValuations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Subgroup (PadicPlane p)), IsClosed (J : Set (PadicPlane p)) →
    ∀ x ∈ J, x.1.toAdd ≠ 0 →
    (∀ z : PadicInt p, ∃ y,
      (Multiplicative.ofAdd ((p : PadicInt p) ^ x.1.toAdd.valuation * z), y) ∈ J) ∧
    ∀ y ∈ J, planeDet x y ≠ 0 → ∀ z : PadicInt p,
      (1, Multiplicative.ofAdd ((p : PadicInt p) ^ (planeDet x y).valuation * z)) ∈ J

open NumberField

def RectangularValuations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (q : (Ω ≃ₐ[K] Ω) →* PadicPlane p),
    Continuous q → Function.Surjective q →
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
    let G := Ω ≃ₐ[K] Ω
    let J := (MulAction.stabilizer G P).map q
    ∀ x ∈ (P.inertia G).map q, x.1.toAdd ≠ 0 →
    ∀ (m n : ℕ), m + x.1.toAdd.valuation ≤ n →
    let f := (planeReduction p m).comp q
    let E := IntermediateField.fixedField (axisSubgroup f n)
    let v := P.comap (integerEmbedding K Ω)
    let s := Nat.card (v.primesOver (𝓞 E))
    (axisHom p (Multiplicative (ZMod (p ^ m))) n).range ≤ (P.inertia G).map f ∧
      0 < s ∧ s ∣ J.index ∧ ∀ y ∈ J, planeDet x y ≠ 0 →
      let l := (planeDet x y).valuation
      (l ≤ m → s = J.index) ∧
      (l < m → (1, Multiplicative.ofAdd ((p : ZMod (p ^ m)) ^ (m - 1))) ∈
        (MulAction.stabilizer G P).map f)

def RectangularTraceOrders : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω ι : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] [Fintype ι] [Nonempty ι]
    (q : (Ω ≃ₐ[K] Ω) →* PadicPlane p), Continuous q → Function.Surjective q →
    ∀ (P : ι → Ideal (integralClosure ℤ Ω)) (x : ι → PadicPlane p),
    let G := Ω ≃ₐ[K] Ω
    (∀ i, (P i).IsMaximal) →
    (∀ i, x i ∈ ((P i).inertia G).map q ∧ (x i).1.toAdd ≠ 0) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (Q.inertia G).map q ≠ ⊥ →
      ∃ i, (P i).comap (integerEmbedding K Ω) = Q.comap (integerEmbedding K Ω)) →
    let b := Finset.univ.sup fun i => (x i).1.toAdd.valuation
    ∀ (m n : ℕ), m + b ≤ n →
    let f := (planeReduction p m).comp q
    ∀ (τ : G) (r : ℕ), let β := (MulAut.conj τ).toMonoidHom
    traceOrders p (traceCokernel p r f.ker β)
      (fun j => traceCokernel p r (axisSubgroup f (n + j)) β)

end Statements

end B0193

namespace B0193.Statements

open NumberField
open scoped Pointwise

def InertiaLifting : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [IsAlgClosure K Ω]
    (H : Subgroup (Ω ≃ₐ[K] Ω)), IsClosed (H : Set (Ω ≃ₐ[K] Ω)) →
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsPrime] (g : Ω ≃ₐ[K] Ω),
    let G := Ω ≃ₐ[K] Ω
    let B := integralClosure ℤ Ω
    ((∃ h : H, g * h.val ∈ MulAction.stabilizer G P) ↔
      ∀ x : B, (∀ h : H, h.val • x = x) → (g • x ∈ P ↔ x ∈ P)) ∧
    ((∃ h : H, g * h.val ∈ P.inertia G) ↔
      ∀ x : B, (∀ h : H, h.val • x = x) → g • x - x ∈ P)

def InertiaRestriction : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [IsAlgClosure K Ω]
    (E : IntermediateField K Ω) [Normal K E]
    (P : Ideal (integralClosure ℤ Ω)) [P.IsPrime],
    let G := Ω ≃ₐ[K] Ω
    let D := E ≃ₐ[K] E
    let f : G →* D := AlgEquiv.restrictNormalHom E
    let Q := P.comap (integerEmbedding E Ω)
    (MulAction.stabilizer G P).map f = MulAction.stabilizer D Q ∧
      (P.inertia G).map f = Q.inertia D

def RealRestriction : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [IsAlgClosure K Ω]
    (E : IntermediateField K Ω) [Normal K E],
    (AlgEquiv.restrictNormalHom E : (Ω ≃ₐ[K] Ω) →* (E ≃ₐ[K] E)) ''
      realConjugations K Ω = realConjugations K E

def OrdinaryRelationsRestriction : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] [IsAlgClosure K Ω]
    (E : IntermediateField K Ω) [Normal K E],
    let f : (Ω ≃ₐ[K] Ω) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
    f '' finiteInertia K Ω = finiteInertia K E ∧
      f '' ordinaryRelations K Ω = ordinaryRelations K E

end B0193.Statements

namespace B0193

def OrdinaryAbelianExtension (p : ℕ) {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (E : IntermediateField K Ω) : Prop :=
  FiniteDimensional K E ∧ IsGalois K E ∧ IsMulCommutative (E ≃ₐ[K] E) ∧
    IsPGroup p (E ≃ₐ[K] E) ∧ ∀ g ∈ ordinaryRelations K E, g = 1

namespace Statements

def OrdinarySubextension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω] (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E],
    abelianProPKernel p (ordinaryRelations K Ω) ≤ E.fixingSubgroup ↔
      IsMulCommutative (E ≃ₐ[K] E) ∧ IsPGroup p (E ≃ₐ[K] E) ∧
        ∀ g ∈ ordinaryRelations K E, g = 1

def OrdinaryIntersection : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω],
    abelianProPKernel p (ordinaryRelations K Ω) =
      ⨅ E : {E : IntermediateField K Ω // OrdinaryAbelianExtension p E}, E.val.fixingSubgroup

def OrdinaryPrimaryComponent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [CharZero K] [IsAlgClosure K Ω] (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E] [IsMulCommutative (E ≃ₐ[K] E)],
    (∀ g ∈ ordinaryRelations K E, g = 1) →
    let G := Ω ≃ₐ[K] Ω
    let D := E ≃ₐ[K] E
    letI : CommGroup D :=
      { (inferInstance : Group D) with mul_comm := isMulCommutative_iff.mp inferInstance }
    let f : G →* D := AlgEquiv.restrictNormalHom E
    let P := CommGroup.primaryComponent D p
    (∀ L : IntermediateField K Ω, OrdinaryAbelianExtension p L → L ≤ E) ↔
      ∃! e : G ⧸ abelianProPKernel p (ordinaryRelations K Ω) ≃* P,
        ∀ g : G, f g ∈ P → (e (QuotientGroup.mk g)).val = f g

end Statements

end B0193

namespace B0193.Statements

open NumberField

def FiniteUnramified : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L],
    (∀ g ∈ finiteInertia K L, g = 1) ↔ Algebra.FormallyUnramified (𝓞 K) (𝓞 L)

def InfiniteUnramified : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [Normal K L],
    (∀ g ∈ realConjugations K L, g = 1) ↔ IsUnramifiedAtInfinitePlaces K L

def OrdinaryUnramified : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L],
    (∀ g ∈ ordinaryRelations K L, g = 1) ↔
      Algebra.FormallyUnramified (𝓞 K) (𝓞 L) ∧ IsUnramifiedAtInfinitePlaces K L

end B0193.Statements

namespace B0193.Statements

def RationalUnramified : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω],
    abelianProPKernel p (ordinaryRelations ℚ Ω) = ⊤

def AbelianExponent : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (π : G →* Multiplicative (Fin d → PadicInt p)), Continuous π → Function.Surjective π →
    ∀ (S : Set π.ker) (V : Subgroup G), IsOpen (V : Set G) → commutator G ≤ V →
    abelianProPKernel p S ≤ V.comap π.ker.subtype →
      ∃ n : ℕ, ∀ x : G, x ^ (p ^ n) ∈ V

def SinglePrimeRamification : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
    let G := Ω ≃ₐ[K] Ω
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (Q.inertia G).map π ≠ ⊥ →
      Q.comap (integerEmbedding K Ω) = P.comap (integerEmbedding K Ω)) →
    (abelianProPKernel p (ordinaryRelations K Ω) = ⊤ ↔
      (P.inertia G).map π = ⊤ ∧ Subsingleton (unramifiedModule K Ω p π.ker))

def RationalSinglePrime : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (π : (Ω ≃ₐ[ℚ] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
    let G := Ω ≃ₐ[ℚ] Ω
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (Q.inertia G).map π ≠ ⊥ →
      Q.comap (integerEmbedding ℚ Ω) = P.comap (integerEmbedding ℚ Ω)) →
    (P.inertia G).map π = ⊤ ∧ Subsingleton (unramifiedModule ℚ Ω p π.ker)

end B0193.Statements

namespace B0193.Statements

open NumberField

def SinglePrimeLayers : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
    let G := Ω ≃ₐ[K] Ω
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (Q.inertia G).map π ≠ ⊥ →
      Q.comap (integerEmbedding K Ω) = P.comap (integerEmbedding K Ω)) →
    abelianProPKernel p (ordinaryRelations K Ω) = ⊤ →
    ∀ J : Subgroup G, π.ker ≤ J → Subsingleton (unramifiedModule K Ω p J)

def OrdinaryEmbeddings : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E] [IsMulCommutative (E ≃ₐ[K] E)],
    Algebra.FormallyUnramified (𝓞 K) (𝓞 E) → IsUnramifiedAtInfinitePlaces K E →
    let G := Ω ≃ₐ[K] Ω
    let D := E ≃ₐ[K] E
    letI : CommGroup D :=
      { (inferInstance : Group D) with mul_comm := isMulCommutative_iff.mp inferInstance }
    let f : G →* D := AlgEquiv.restrictNormalHom E
    let P := CommGroup.primaryComponent D p
    (∀ (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L],
      IsMulCommutative (L ≃ₐ[K] L) → IsPGroup p (L ≃ₐ[K] L) →
      Algebra.FormallyUnramified (𝓞 K) (𝓞 L) → IsUnramifiedAtInfinitePlaces K L →
      Nonempty (L →ₐ[K] E)) ↔
      ∃! e : G ⧸ abelianProPKernel p (ordinaryRelations K Ω) ≃* P,
        ∀ g : G, f g ∈ P → (e (QuotientGroup.mk g)).val = f g

end B0193.Statements

namespace B0193.Statements

open NumberField

def DiscriminantBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], 4 ≤ Module.finrank ℚ L →
    2 ^ Module.finrank ℚ L < (discr L).natAbs

def UnramifiedDegree : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L],
    2 ≤ Module.finrank ℚ K → (discr K).natAbs ≤ 2 ^ Module.finrank ℚ K →
    Algebra.FormallyUnramified (𝓞 K) (𝓞 L) → Module.finrank K L = 1

def SmallDiscriminantKernel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω], 2 ≤ Module.finrank ℚ K →
    (discr K).natAbs ≤ 2 ^ Module.finrank ℚ K →
    abelianProPKernel p (ordinaryRelations K Ω) = ⊤

def GaussianTowers : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] [IsCyclotomicExtension {4} ℚ K],
    let G := Ω ≃ₐ[K] Ω
    abelianProPKernel p (ordinaryRelations K Ω) = ⊤ ∧
    ∀ (π : G →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (Q.inertia G).map π ≠ ⊥ →
      Q.comap (integerEmbedding K Ω) = P.comap (integerEmbedding K Ω)) →
    (P.inertia G).map π = ⊤ ∧
      ∀ J : Subgroup G, π.ker ≤ J → Subsingleton (unramifiedModule K Ω p J)

end B0193.Statements

namespace B0193.Statements

open NumberField
open scoped Pointwise

def GradedInertia : Prop :=
  ∀ (S G : Type) [CommRing S] [IsDedekindDomain S] [Group G] [MulSemiringAction G S]
    (P : Ideal S) [P.IsPrime], P ≠ ⊥ →
    ∀ (σ τ : G) (q : ℕ), 1 ≤ q → σ ∈ P.inertia G → τ ∈ MulAction.stabilizer G P →
    Commute σ τ → (∀ x : S, τ • x - x ^ q ∈ P) →
    ∀ (i : ℕ) (x : S), x ∈ P ^ i → σ ^ (q - 1) • x - x ∈ P ^ (i + 1)

def GradedRigidity : Prop :=
  ∀ (S G : Type) [CommRing S] [IsDedekindDomain S] [Group G] [MulSemiringAction G S]
    (P : Ideal S) [P.IsPrime], P ≠ ⊥ →
    ∀ (σ : G) (b : ℕ), 0 < b → σ ^ b = 1 → (b : S) ∉ P →
    (∀ (i : ℕ) (x : S), x ∈ P ^ i → σ • x - x ∈ P ^ (i + 1)) →
    ∀ x : S, σ • x = x

def TameInertia : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [IsMulCommutative (L ≃ₐ[K] L)], IsPGroup p (L ≃ₐ[K] L) →
    ∀ (P : Ideal (𝓞 L)) [P.IsMaximal], (p : 𝓞 L) ∉ P →
    ∀ σ ∈ P.inertia (L ≃ₐ[K] L), σ ^ (Nat.card (𝓞 K ⧸ P.under (𝓞 K)) - 1) = 1

def LatticeRamification : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal], (p : integralClosure ℤ Ω) ∉ P →
      (P.inertia (Ω ≃ₐ[K] Ω)).map π = ⊥

end B0193.Statements

namespace B0193.Statements

open NumberField

def UniquePrimeLayers : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω],
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 →
    abelianProPKernel p (ordinaryRelations K Ω) = ⊤ →
    ∀ (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    (∀ J : Subgroup (Ω ≃ₐ[K] Ω), π.ker ≤ J → Subsingleton (unramifiedModule K Ω p J)) ∧
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal], (p : integralClosure ℤ Ω) ∈ P →
      (P.inertia (Ω ≃ₐ[K] Ω)).map π = ⊤

def RationalLattices : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (π : (Ω ≃ₐ[ℚ] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    (∀ J : Subgroup (Ω ≃ₐ[ℚ] Ω), π.ker ≤ J → Subsingleton (unramifiedModule ℚ Ω p J)) ∧
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal], (p : integralClosure ℤ Ω) ∈ P →
      (P.inertia (Ω ≃ₐ[ℚ] Ω)).map π = ⊤

def GaussianLattices : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] [IsCyclotomicExtension {4} ℚ K],
    p = 2 ∨ p % 4 = 3 →
    ∀ (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    (∀ J : Subgroup (Ω ≃ₐ[K] Ω), π.ker ≤ J → Subsingleton (unramifiedModule K Ω p J)) ∧
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal], (p : integralClosure ℤ Ω) ∈ P →
      (P.inertia (Ω ≃ₐ[K] Ω)).map π = ⊤

end B0193.Statements

namespace B0193.Statements

open NumberField

def EisensteinLattices : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] [IsCyclotomicExtension {3} ℚ K],
    p = 3 ∨ p % 3 = 2 →
    ∀ (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    (∀ J : Subgroup (Ω ≃ₐ[K] Ω), π.ker ≤ J → Subsingleton (unramifiedModule K Ω p J)) ∧
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal], (p : integralClosure ℤ Ω) ∈ P →
      (P.inertia (Ω ≃ₐ[K] Ω)).map π = ⊤

end B0193.Statements

namespace B0193.Statements

open NumberField

def BoundedUnramifiedExtensions : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (n : ℕ), {E : IntermediateField K Ω | FiniteDimensional K E ∧
      Module.finrank K E ≤ n ∧ Algebra.FormallyUnramified (𝓞 K) (𝓞 E)}.Finite

def UnramifiedOpenSubgroups : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (n : ℕ), {H : Subgroup (Ω ≃ₐ[K] Ω) | IsOpen (H : Set (Ω ≃ₐ[K] Ω)) ∧
      H.Normal ∧ H.index ≤ n ∧ finiteInertia K Ω ⊆ H}.Finite

end B0193.Statements

namespace B0193.Statements

def PrimeCharacterSeparation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
    (H : AddSubgroup M), IsClosed (H : Set M) → (∀ x : M, p • x ∈ H) →
    ∀ x ∉ H, ∃ f : M →+ ZMod p, IsOpen (f.ker : Set M) ∧ H ≤ f.ker ∧ f x = 1

def InertiaGeneration : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω M : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] [AddCommGroup M] [Module (PadicInt p) M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M]
    [TotallyDisconnectedSpace M] [ContinuousSMul (PadicInt p) M]
    (f : (Ω ≃ₐ[K] Ω) →* Multiplicative M), Continuous f → Function.Surjective f →
    ∀ D : Submodule (PadicInt p) M, D.FG →
    (∀ g ∈ finiteInertia K Ω, (f g).toAdd ∈ D) → Module.Finite (PadicInt p) M

def LatticeAbelianQuotient : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω A : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    ∀ f : (Ω ≃ₐ[K] Ω) →* A, Continuous f → Function.Surjective f →
    unramifiedKernel K Ω p π.ker ≤ f.ker.comap π.ker.subtype →
    ∃! μ : Module (PadicInt p) (Additive A), letI := μ
      ContinuousSMul (PadicInt p) (Additive A) ∧ Module.Finite (PadicInt p) (Additive A)

def UnramifiedFiniteGeneration : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ContinuousSMul (PadicInt p) X ∧
      ∃! μ : Module (Series p d) X, letI := μ
        ContinuousSMul (Series p d) X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : Series p d) • x = a • x) ∧
        (∀ (i : Fin d) (g : Ω ≃ₐ[K] Ω), π g = .ofAdd (Pi.single i 1) → ∀ x : π.ker,
          ((1 : Series p d) + (MvPowerSeries.X i : Series p d)) • j x =
            j (MulAut.conjNormal g x)) ∧ Module.Finite (Series p d) X

end B0193.Statements

namespace B0193.Statements

def CompactImageSpan : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G M : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup M] [Module (PadicInt p) M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M] [ContinuousSMul (PadicInt p) M]
    (f : G →* Multiplicative M), Continuous f → ∀ H : Subgroup G, IsClosed (H : Set G) →
    let S := (fun x => (f x).toAdd) '' (H : Set G)
    (Submodule.span (PadicInt p) S : Set M) = S

def AbelianKernelImage : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (S : Set G)
    (f : G →* Multiplicative (Fin d → PadicInt p)), Continuous f →
    let u := fun x => (f x).toAdd
    u '' (abelianProPKernel p S : Set G) =
      (Submodule.span (PadicInt p) (u '' S) : Set (Fin d → PadicInt p))

end B0193.Statements

namespace B0193

noncomputable def latticeImage {p d : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (π : G →* Multiplicative (Fin d → PadicInt p)) (J : Subgroup G) :=
  Submodule.span (PadicInt p) ((fun x => (π x).toAdd) '' (J : Set G))

namespace Statements

def UnramifiedCokernel : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ J : Subgroup (Ω ≃ₐ[K] Ω), IsClosed (J : Set (Ω ≃ₐ[K] Ω)) → π.ker ≤ J →
    let Y := unramifiedModule K Ω p J
    let j := fun x : J => (Additive.ofMul (QuotientGroup.mk x) : Y)
    let U := latticeImage π J
    let u := fun x : J => (⟨(π x.val).toAdd, Submodule.subset_span
      (show (π x.val).toAdd ∈ (fun g => (π g).toAdd) '' (J : Set (Ω ≃ₐ[K] Ω)) from
        ⟨x.val, x.property, rfl⟩)⟩ : U)
    let S := {x : J | ∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
      (p : integralClosure ℤ Ω) ∈ P ∧ x.val ∈ P.inertia (Ω ≃ₐ[K] Ω)}
    ∀ μ : Module (PadicInt p) Y, letI := μ
      ContinuousSMul (PadicInt p) Y →
      let D := Submodule.span (PadicInt p) (j '' {x : J | π x.val = 1})
      Module.Finite (PadicInt p) (Y ⧸ D) ∧
        ∃ f : U →ₗ[PadicInt p] (Y ⧸ D), Continuous f ∧ Function.Surjective f ∧
          (∀ x, f (u x) = D.mkQ (j x)) ∧ LinearMap.ker f = Submodule.span (PadicInt p) (u '' S)

end Statements

end B0193

namespace B0193.Statements

def InertiaIntersectionRank : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G D : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group D] [Finite D] [TopologicalSpace D]
    [DiscreteTopology D] (π : G →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ (ℓ : (Fin d → PadicInt p) →ₗ[PadicInt p] PadicInt p) (δ : G →* D), Continuous δ →
    ∀ I J : Subgroup G, IsClosed (I : Set G) →
    (∀ g, g ∈ J ↔ ℓ (π g).toAdd = 0 ∧ δ g = 1) →
    (∃ g ∈ I, ℓ (π g).toAdd ≠ 0) →
    Module.finrank (PadicInt p) (latticeImage π (I ⊓ J)) + 1 =
      Module.finrank (PadicInt p) (latticeImage π I)

end B0193.Statements

namespace B0193.Statements

def RestrictionGenerators : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    Function.Surjective π → ∀ (F : Type) [Group F] [Finite F] [TopologicalSpace F]
    [DiscreteTopology F] (δ : (Ω ≃ₐ[K] Ω) →* F), Continuous δ →
    ∀ ℓ : (Fin d → PadicInt p) →ₗ[PadicInt p] PadicInt p, ℓ ≠ 0 →
    ∀ (J : Subgroup (Ω ≃ₐ[K] Ω)) [J.Normal], IsClosed (J : Set (Ω ≃ₐ[K] Ω)) →
    ∀ h : π.ker ≤ J, (∀ g, g ∈ J ↔ ℓ (π g).toAdd = 0 ∧ δ g = 1) →
    let X := unramifiedModule K Ω p π.ker
    let Y := unramifiedModule K Ω p J
    let j := fun x : J => (Additive.ofMul (QuotientGroup.mk x) : Y)
    ∃ r : X →+ Y, Continuous r ∧ IsClosed (Set.range r) ∧
      (∀ x : π.ker, r (.ofMul (QuotientGroup.mk x)) = j (Subgroup.inclusion h x)) ∧
      ∀ μ : Module (PadicInt p) Y, letI := μ
        ContinuousSMul (PadicInt p) Y →
        let D := Submodule.span (PadicInt p) (j '' {x : J | π x.val = 1})
        Set.range r = (D : Set Y) ∧
          (∀ (g : Ω ≃ₐ[K] Ω) (x : J), D.mkQ (j (MulAut.conjNormal g x)) = D.mkQ (j x)) ∧
          ∃ b : Fin (d - 1) → Y ⧸ D, Submodule.span (PadicInt p) (Set.range b) = ⊤

end B0193.Statements

namespace B0193.Statements

def CoinvariantNormBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M] (n k : ℕ),
    let U := Ideal.span {normElement p n} • (⊤ : Submodule (Series p 1) M)
    let T : Series p 1 := MvPowerSeries.X 0
    let c := quotientRank p (Ideal.span {T} • (⊤ : Submodule (Series p 1) M))
    (Infinite (M ⧸ multiples p (Series p 1) M) ∨
      k ≤ quotientRank p (⊥ : Submodule (Series p 1) M)) →
    Finite (M ⧸ U) → max c (min k ((p - 1) * p ^ n + (c - 1))) ≤ quotientRank p U

end B0193.Statements

namespace B0193

abbrev abelianProPModule (p : ℕ) {G : Type} [Group G] [TopologicalSpace G] (S : Set G) :=
  Additive (G ⧸ abelianProPKernel p S)

abbrev relativeRelations {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {D : Type} [Group D] (π : (Ω ≃ₐ[K] Ω) →* D) (J : Subgroup (Ω ≃ₐ[K] Ω)) :=
  {x : J | π x.val = 1 ∧ x.val ∈ ordinaryRelations K Ω}

namespace Statements

open scoped Pointwise

def AbelianRelationKernel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (S T : Set G), S ⊆ T →
    let W := abelianProPModule p S
    let Y := abelianProPModule p T
    let w := fun x : G => (Additive.ofMul (QuotientGroup.mk x) : W)
    ∃! μ : Module (PadicInt p) W, letI := μ
      ContinuousSMul (PadicInt p) W ∧
        ∀ ν : Module (PadicInt p) Y, letI := ν
          ContinuousSMul (PadicInt p) Y →
          ∃ f : W →ₗ[PadicInt p] Y, Continuous f ∧ Function.Surjective f ∧
            (∀ x, f (w x) = .ofMul (QuotientGroup.mk x)) ∧
            (LinearMap.ker f : Set W) = closure (Submodule.span (PadicInt p) (w '' T) : Set W)

def RelativeInertiaImage : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ J : Subgroup (Ω ≃ₐ[K] Ω), IsClosed (J : Set (Ω ≃ₐ[K] Ω)) →
    let W := abelianProPModule p (relativeRelations π J)
    let w := fun x : J => (Additive.ofMul (QuotientGroup.mk x) : W)
    ∀ μ : Module (PadicInt p) W, letI := μ
      ContinuousSMul (PadicInt p) W →
      ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
      let I := P.inertia (Ω ≃ₐ[K] Ω)
      let H := I.comap J.subtype
      let L := Submodule.span (PadicInt p) (w '' (H : Set J))
      (L : Set W) = w '' (H : Set J) ∧
        ∃ e : L ≃ₗ[PadicInt p] latticeImage π (I ⊓ J),
          ∀ (x : J) (hx : x ∈ H),
            (e ⟨w x, Submodule.subset_span ⟨x, hx, rfl⟩⟩).val = (π x.val).toAdd

def RelativeInertiaAction : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ (J : Subgroup (Ω ≃ₐ[K] Ω)) [J.Normal], IsClosed (J : Set (Ω ≃ₐ[K] Ω)) →
    let G := Ω ≃ₐ[K] Ω
    let W := abelianProPModule p (relativeRelations π J)
    let w := fun x : J => (Additive.ofMul (QuotientGroup.mk x) : W)
    ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → ∀ g : G,
      ((P.inertia G ⊓ J).map π = ⊥ ∨
        ∃ j : J, ∃ t ∈ MulAction.stabilizer G P, g = j.val * t) →
      ∀ x : J, x.val ∈ P.inertia G → w (MulAut.conjNormal g x) = w x

def OrdinaryDescentKernel : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ (D : Type) [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
      (δ : (Ω ≃ₐ[K] Ω) →* D), Continuous δ →
    ∀ (ℓ : (Fin d → PadicInt p) →ₗ[PadicInt p] PadicInt p)
      (J : Subgroup (Ω ≃ₐ[K] Ω)), IsClosed (J : Set (Ω ≃ₐ[K] Ω)) →
      (∀ g, g ∈ J ↔ ℓ (π g).toAdd = 0 ∧ δ g = 1) →
    let G := Ω ≃ₐ[K] Ω
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal (integralClosure ℤ Ω)),
      (∀ i, (P i).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ P i ∧
        ∃ g ∈ (P i).inertia G, ℓ (π g).toAdd ≠ 0) →
      (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (p : integralClosure ℤ Ω) ∈ Q →
        (Q.inertia G).map π ≠ ⊥ → ∃ i, ∃ j : J, P i = j.val • Q) →
      let W := abelianProPModule p (relativeRelations π J)
      let Y := unramifiedModule K Ω p J
      let w := fun x : J => (Additive.ofMul (QuotientGroup.mk x) : W)
      ∃ μ : Module (PadicInt p) W, letI := μ
        ContinuousSMul (PadicInt p) W ∧
        ∀ ν : Module (PadicInt p) Y, letI := ν
          ContinuousSMul (PadicInt p) Y →
          ∃ f : W →ₗ[PadicInt p] Y, Continuous f ∧ Function.Surjective f ∧
            (∀ x, f (w x) = .ofMul (QuotientGroup.mk x)) ∧
            LinearMap.ker f = (⨆ i, Submodule.span (PadicInt p)
              (w '' {x : J | x.val ∈ (P i).inertia G})) ∧
            Module.Finite (PadicInt p) (LinearMap.ker f) ∧
            Module.finrank (PadicInt p) (LinearMap.ker f) ≤
              ∑ i, (Module.finrank (PadicInt p) (latticeImage π ((P i).inertia G)) - 1)

end Statements

end B0193

namespace B0193.Statements

open scoped Pointwise

def RelativeAbelianization : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ J : Subgroup (Ω ≃ₐ[K] Ω), IsClosed (J : Set (Ω ≃ₐ[K] Ω)) → π.ker ≤ J →
    let N := ((unramifiedKernel K Ω p π.ker).map π.ker.subtype).comap J.subtype
    IsClosed (N : Set J) ∧ ∃ h : N.Normal, letI := h
      ∃ e : (J ⧸ abelianProPKernel p (relativeRelations π J)) ≃*
          TopologicalAbelianization (J ⧸ N),
        Continuous e ∧ Continuous e.symm ∧
          ∀ x : J, e (QuotientGroup.mk x) = QuotientGroup.mk (QuotientGroup.mk' N x)

def RelativeInertiaRepresentatives : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p))
    (D : Type) [CommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → ∀ (n : ℕ) (ι : Type) [Fintype ι]
      (P : ι → Ideal (integralClosure ℤ Ω)),
    let G := Ω ≃ₐ[K] Ω
    let B := fun i => (MulAction.stabilizer G (P i)).map q
    (∀ i, (P i).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ P i ∧
      (axisHom p D n).range ≤ B i) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (p : integralClosure ℤ Ω) ∈ Q →
      (Q.inertia G).map π ≠ ⊥ → ∃ i, ∃ g : G, Q = g • P i) →
    ∃ R : (Σ i, Fin (B i).index) → Ideal (integralClosure ℤ Ω),
      (∀ a, (R a).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ R a ∧
        (∃ g : G, R a = g • P a.1) ∧
        ((R a).inertia G).map π = ((P a.1).inertia G).map π) ∧
      ∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (p : integralClosure ℤ Ω) ∈ Q →
        (Q.inertia G).map π ≠ ⊥ → ∃ a, ∃ j : q.ker, R a = j.val • Q

end B0193.Statements

namespace B0193

def relativeTraceImage {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {D : Type} [Group D] (p r : ℕ) (π : (Ω ≃ₐ[K] Ω) →* D)
    (J : Subgroup (Ω ≃ₐ[K] Ω)) [J.Normal] (τ : Ω ≃ₐ[K] Ω) :
    AddSubgroup (abelianProPModule p (relativeRelations π J)) :=
  AddSubgroup.closure (Set.range fun x : J =>
    ∑ i ∈ Finset.range r, Additive.ofMul (QuotientGroup.mk (MulAut.conjNormal (τ ^ i) x)))

namespace Statements

open scoped Pointwise

def WeightedInertiaBound : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ (D : Type) [CommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
      (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → ∀ ℓ : (Fin d → PadicInt p) →ₗ[PadicInt p] PadicInt p,
    (∀ g, (q g).1.toAdd = ℓ (π g).toAdd) →
    ∀ (n : ℕ) (ι : Type) [Fintype ι] (P : ι → Ideal (integralClosure ℤ Ω)),
    let G := Ω ≃ₐ[K] Ω
    let B := fun i => (MulAction.stabilizer G (P i)).map q
    (∀ i, (P i).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ P i ∧
      (axisHom p D n).range ≤ B i ∧ ∃ g ∈ (P i).inertia G, (q g).1 ≠ 1) →
    (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (p : integralClosure ℤ Ω) ∈ Q →
      (Q.inertia G).map π ≠ ⊥ → ∃ i, ∃ g : G, Q = g • P i) →
    let W := abelianProPModule p (relativeRelations π q.ker)
    let Y := unramifiedModule K Ω p q.ker
    ∀ μ : Module (PadicInt p) W, letI := μ
      ContinuousSMul (PadicInt p) W →
      ∀ ν : Module (PadicInt p) Y, letI := ν
        ContinuousSMul (PadicInt p) Y →
        ∃ f : W →ₗ[PadicInt p] Y, Continuous f ∧ Function.Surjective f ∧
          (∀ x : q.ker, f (.ofMul (QuotientGroup.mk x)) = .ofMul (QuotientGroup.mk x)) ∧
          Module.Finite (PadicInt p) (LinearMap.ker f) ∧
          Module.finrank (PadicInt p) (LinearMap.ker f) ≤
            ∑ i, (B i).index * (Module.finrank (PadicInt p) (latticeImage π
              ((P i).inertia G)) - 1)

def RelativeTraceComparison : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ (J : Subgroup (Ω ≃ₐ[K] Ω)) [J.Normal], IsClosed (J : Set (Ω ≃ₐ[K] Ω)) →
    let G := Ω ≃ₐ[K] Ω
    let W := abelianProPModule p (relativeRelations π J)
    let Y := unramifiedModule K Ω p J
    ∀ (τ : G) (r : ℕ), 0 < r →
    (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
      (P.inertia G ⊓ J).map π = ⊥ ∨
        ∃ j : J, ∃ t ∈ MulAction.stabilizer G P, τ = j.val * t) →
    ∀ μ : Module (PadicInt p) W, letI := μ
      ContinuousSMul (PadicInt p) W →
      ∀ ν : Module (PadicInt p) Y, letI := ν
        ContinuousSMul (PadicInt p) Y →
        ∀ f : W →ₗ[PadicInt p] Y,
          (∀ x : J, f (.ofMul (QuotientGroup.mk x)) = .ofMul (QuotientGroup.mk x)) →
          Module.Finite (PadicInt p) (LinearMap.ker f) →
          (Finite (W ⧸ relativeTraceImage p r π J τ) ↔
            Finite (traceCokernel p r J (MulAut.conj τ).toMonoidHom))

end Statements

end B0193

namespace B0193.Statements

open scoped Pointwise

def RelativeTraceOrders : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ (D : Type) [CommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
      (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → π.ker ≤ q.ker →
    ∀ ℓ : (Fin d → PadicInt p) →ₗ[PadicInt p] PadicInt p,
    (∀ g, (q g).1.toAdd = ℓ (π g).toAdd) →
    ∀ n : ℕ, let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
      (axisHom p D n).range ≤ (P.inertia G).map q) →
    ∀ (τ : G) (r : ℕ), 0 < r →
    (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
      (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q τ ∈ (MulAction.stabilizer G P).map q) →
    let W := abelianProPModule p (relativeRelations π q.ker)
    let B := fun j => traceCokernel p r (axisSubgroup q (n + j)) (MulAut.conj τ).toMonoidHom
    let C := W ⧸ relativeTraceImage p r π q.ker τ
    (Finite C ↔ ∃ j, Finite (B j) ∧ Finite (B (j + 1)) ∧ Nat.card (B j) = Nat.card (B (j + 1))) ∧
      (Infinite C → ∀ j, Finite (B (j + 1)) → Finite (B j) ∧
        p * Nat.card (B j) ≤ Nat.card (B (j + 1)))

end B0193.Statements

namespace B0193.Statements

def RelativeCoinvariants : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ J : Subgroup (Ω ≃ₐ[K] Ω), IsClosed (J : Set (Ω ≃ₐ[K] Ω)) → ∀ h : π.ker ≤ J,
    let N := ((unramifiedKernel K Ω p π.ker).map π.ker.subtype).comap J.subtype
    let V := latticeImage π J
    let X := unramifiedModule K Ω p π.ker
    let W := abelianProPModule p (relativeRelations π J)
    let i := Subgroup.inclusion h
    ∃ hn : N.Normal, letI := hn
      ∃ ρ : J ⧸ N →* Multiplicative ↥V, Continuous ρ ∧ Function.Surjective ρ ∧
        (∀ x : J, (ρ (QuotientGroup.mk x)).toAdd.val = (π x.val).toAdd) ∧
        ∃ e : Multiplicative X ≃* ρ.ker, Continuous e ∧
          (∀ x : π.ker, (e (QuotientGroup.mk x)).val = QuotientGroup.mk (i x)) ∧
          ∀ μ : Module (PadicInt p) X, letI := μ
            ∀ cμ : ContinuousSMul (PadicInt p) X, letI := cμ
            ∀ ν : Module (PadicInt p) W, letI := ν
              ContinuousSMul (PadicInt p) W →
              let D := conjugationDifferences p e
              let M := X ⧸ D
              let R := PadicInt p
              (Module.Finite R M ↔ Module.Finite R W) ∧
              ∃ a : M →ₗ[R] W, Continuous a ∧
                (∀ x : π.ker, a (D.mkQ (.ofMul (QuotientGroup.mk x))) =
                  .ofMul (QuotientGroup.mk (i x))) ∧
                Module.Finite R (LinearMap.ker a) ∧
                Module.finrank R (LinearMap.ker a) ≤ (Module.finrank R V).choose 2 ∧
                Nonempty ((W ⧸ LinearMap.range a) ≃ₗ[R] V) ∧
                (Module.Finite R M → Module.finrank R M + Module.finrank R V =
                  Module.finrank R W + Module.finrank R (LinearMap.ker a))

end B0193.Statements

namespace B0193.Statements

def CoinvariantEndomorphisms : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G V X W : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [AddCommGroup V] [Module (PadicInt p) V] [Module.Free (PadicInt p) V]
    [Module.Finite (PadicInt p) V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [T2Space V] [ContinuousSMul (PadicInt p) V]
    [AddCommGroup X] [Module (PadicInt p) X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [ContinuousSMul (PadicInt p) X]
    [AddCommGroup W] [Module (PadicInt p) W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [T2Space W] [ContinuousSMul (PadicInt p) W]
    (ρ : G →* Multiplicative V), Continuous ρ → Function.Surjective ρ →
    ∀ e : Multiplicative X ≃* ρ.ker, Continuous e →
    ∀ w : TopologicalAbelianization G ≃* Multiplicative W, Continuous w →
    ∀ (r : ℕ), 0 < r → ∀ f : ℕ → G →* G, (∀ i, Continuous (f i)) →
    (∀ i x, ρ (f i x) = ρ x) →
    let D := conjugationDifferences p e
    let M := X ⧸ D
    let R := PadicInt p
    let k := fun x : ρ.ker => D.mkQ (e.symm x).toAdd
    let b := fun x : G => (w (QuotientGroup.mk x)).toAdd
    ∃ (a : M →ₗ[R] W) (F : ℕ → Module.End R M) (H : ℕ → Module.End R W),
      Continuous a ∧ (∀ x : ρ.ker, a (k x) = b x.val) ∧
      (∀ i, Continuous (F i) ∧ Continuous (H i) ∧
        (∀ x y : ρ.ker, (f i) x.val = y.val → F i (k x) = k y) ∧
        (∀ x, H i (b x) = b (f i x)) ∧ (∀ x, a (F i x) = H i (a x)) ∧
        (∀ x ∈ LinearMap.ker a, F i x = x) ∧
        (∀ y, H i y - y ∈ LinearMap.range a)) ∧
      (Finite (M ⧸ LinearMap.range (∑ i ∈ Finset.range r, F i)) ↔
        Finite (W ⧸ LinearMap.range (∑ i ∈ Finset.range r, H i)))

end B0193.Statements

namespace B0193

noncomputable def unramifiedDifferences {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {D : Type} [Group D] (p : ℕ) [Fact p.Prime] (π : (Ω ≃ₐ[K] Ω) →* D)
    (J : Subgroup (Ω ≃ₐ[K] Ω)) [Module (PadicInt p) (unramifiedModule K Ω p π.ker)]
    [ContinuousSMul (PadicInt p) (unramifiedModule K Ω p π.ker)] :
    Submodule (PadicInt p) (unramifiedModule K Ω p π.ker) :=
  let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) :
    unramifiedModule K Ω p π.ker)
  (Submodule.span (PadicInt p)
    {z | ∃ (g : J) (x : π.ker), z = j (MulAut.conjNormal g.val x) - j x}).topologicalClosure

abbrev coinvariantTraceCokernel {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {D : Type} [Group D] (p r : ℕ) [Fact p.Prime] (π : (Ω ≃ₐ[K] Ω) →* D)
    (J : Subgroup (Ω ≃ₐ[K] Ω)) (τ : Ω ≃ₐ[K] Ω)
    [Module (PadicInt p) (unramifiedModule K Ω p π.ker)]
    [ContinuousSMul (PadicInt p) (unramifiedModule K Ω p π.ker)] :=
  let X := unramifiedModule K Ω p π.ker
  let L := unramifiedDifferences p π J
  let j := fun x : π.ker => L.mkQ (.ofMul (QuotientGroup.mk x))
  (X ⧸ L) ⧸ AddSubgroup.closure (Set.range fun x : π.ker =>
    ∑ i ∈ Finset.range r, j (MulAut.conjNormal (τ ^ i) x))

namespace Statements

def CoinvariantTraceComparison : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ J : Subgroup (Ω ≃ₐ[K] Ω), ∀ [J.Normal], IsClosed (J : Set (Ω ≃ₐ[K] Ω)) →
    π.ker ≤ J → ∀ (τ : Ω ≃ₐ[K] Ω) (r : ℕ), 0 < r →
    ∀ μ : Module (PadicInt p) (unramifiedModule K Ω p π.ker), letI := μ
      ∀ cμ : ContinuousSMul (PadicInt p) (unramifiedModule K Ω p π.ker), letI := cμ
        Finite (coinvariantTraceCokernel p r π J τ) ↔
          Finite (abelianProPModule p (relativeRelations π J) ⧸ relativeTraceImage p r π J τ)

end Statements

end B0193

namespace B0193.Statements

open scoped Pointwise

def CoinvariantTraceOrders : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)), Continuous π →
    ∀ (D : Type) [CommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
      (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → π.ker ≤ q.ker →
    ∀ ℓ : (Fin d → PadicInt p) →ₗ[PadicInt p] PadicInt p,
    (∀ g, (q g).1.toAdd = ℓ (π g).toAdd) →
    ∀ n : ℕ, let G := Ω ≃ₐ[K] Ω
    (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
      (axisHom p D n).range ≤ (P.inertia G).map q) →
    ∀ (τ : G) (r : ℕ), 0 < r →
    (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
      (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q τ ∈ (MulAction.stabilizer G P).map q) →
    ∀ μ : Module (PadicInt p) (unramifiedModule K Ω p π.ker), letI := μ
      ∀ cμ : ContinuousSMul (PadicInt p) (unramifiedModule K Ω p π.ker), letI := cμ
        let B := fun j => traceCokernel p r (axisSubgroup q (n + j)) (MulAut.conj τ).toMonoidHom
        let C := coinvariantTraceCokernel p r π q.ker τ
        (Finite C ↔ ∃ j, Finite (B j) ∧ Finite (B (j + 1)) ∧ Nat.card (B j) =
          Nat.card (B (j + 1))) ∧
          (Infinite C → ∀ j, Finite (B (j + 1)) → Finite (B j) ∧
            p * Nat.card (B j) ≤ Nat.card (B (j + 1)))

end B0193.Statements

namespace B0193

def latticePreimage {p d : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (π : G →* Multiplicative (Fin d → PadicInt p))
    (U : Submodule (PadicInt p) (Fin d → PadicInt p)) : Subgroup G where
  carrier := {g | (π g).toAdd ∈ U}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change (π (x * y)).toAdd ∈ U
    rw [map_mul, toAdd_mul]
    exact U.add_mem hx hy
  inv_mem' := by
    intro x hx
    change (π x⁻¹).toAdd ∈ U
    rw [map_inv, toAdd_inv]
    exact U.neg_mem hx

namespace Statements

def UnramifiedCyclotomicCriterion : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let V := Fin (d + 2) → PadicInt p
    let R := Series p (d + 2)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ cν : ContinuousSMul (PadicInt p) X, letI := cν
        ∃ μ : Module R X, letI := μ
          let F := fun (u : Fin d → V) (h : V) (m : ℕ) (τ : Ω ≃ₐ[K] Ω) =>
            let U := Submodule.span (PadicInt p) (Set.range u ∪ {(p ^ (m + 1)) • h})
            Finite (coinvariantTraceCokernel p p π (latticePreimage π U) τ)
          ContinuousSMul R X ∧
          (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
          (∀ (i : Fin (d + 2)) (g : Ω ≃ₐ[K] Ω), π g = .ofAdd (Pi.single i 1) →
            ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
          Module.Finite R X ∧
          (PseudoNull R X ↔ ∃ u h m τ, π τ = .ofAdd ((p ^ m) • h) ∧ F u h m τ) ∧
          (PseudoNull R X ↔
            ∃ b : Module.Basis (Fin (d + 2)) (PadicInt p) V,
              (∀ i, ∃ v : V, b i = (Pi.single i 1 : V) + (p : PadicInt p) • v) ∧
              ∃ m₀, ∀ m ≥ m₀, ∀ τ, π τ = .ofAdd ((p ^ m) • b 1) →
                F (fun i => b i.succ.succ) (b 1) m τ)

end Statements

end B0193

namespace B0193.Statements

open scoped Pointwise

def CyclotomicTraceGrowth : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let V := Fin (d + 2) → PadicInt p
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    let T := fun (u : Fin d → V) (h : V) (m : ℕ) (A : (ℕ → Type) → Prop) =>
      ∀ (D : Type) [CommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
        (q : G →* Multiplicative (PadicInt p) × D), Continuous q →
      Function.Surjective q →
      q.ker = latticePreimage π
        (Submodule.span (PadicInt p) (Set.range u ∪ {(p ^ (m + 1)) • h})) →
      ∀ ℓ : V →ₗ[PadicInt p] PadicInt p, (∀ g, (q g).1.toAdd = ℓ (π g).toAdd) →
      ∀ n : ℕ, (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
      (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
        (axisHom p D n).range ≤ (P.inertia G).map q) →
      ∀ τ : G, π τ = .ofAdd ((p ^ m) • h) →
      (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
        (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q τ ∈ (MulAction.stabilizer G P).map q) →
      A (fun k => traceCokernel p p (axisSubgroup q (n + k)) (MulAut.conj τ).toMonoidHom)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ μ : Module R X, letI := μ
        ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
        (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
          ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
        Module.Finite R X ∧
        (¬ PseudoNull R X → ∀ u h m, T u h m fun B =>
          ∀ k, Finite (B (k + 1)) → Finite (B k) ∧
            p * Nat.card (B k) ≤ Nat.card (B (k + 1))) ∧
        (PseudoNull R X →
          ∃ b : Module.Basis (Fin (d + 2)) (PadicInt p) V,
            (∀ i, ∃ v : V, b i = (Pi.single i 1 : V) + (p : PadicInt p) • v) ∧
            ∃ m₀, ∀ m ≥ m₀, T (fun i => b i.succ.succ) (b 1) m fun B =>
              ∃ k, Finite (B k) ∧ Finite (B (k + 1)) ∧ Nat.card (B k) = Nat.card (B (k + 1)))

end B0193.Statements

namespace B0193.Statements

def CyclicCoordinateLift : Prop :=
  ∀ (p d m : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G],
    let V := Fin (d + 2) → PadicInt p
    let D := Multiplicative (ZMod (p ^ (m + 1)))
    ∀ [TopologicalSpace D] [DiscreteTopology D]
      (π : G →* Multiplicative V) (q : G →* Multiplicative (PadicInt p) × D),
    Continuous π → Function.Surjective π → Continuous q → Function.Surjective q →
    π.ker ≤ q.ker →
    ∃ (f : V →ₗ[PadicInt p] PadicInt p × PadicInt p) (h : V) (u : Fin d → V),
      Continuous f ∧ Function.Surjective f ∧ f h = (0, 1) ∧
      (∀ g, let y := f (π g).toAdd
        q g = planeReduction p (m + 1) (.ofAdd y.1, .ofAdd y.2)) ∧
      LinearMap.ker f = Submodule.span (PadicInt p) (Set.range u) ∧
      q.ker = latticePreimage π
        (Submodule.span (PadicInt p) (Set.range u ∪ {(p ^ (m + 1)) • h}))

open scoped Pointwise

def CyclicTraceLowerBound : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ μ : Module R X, letI := μ
        ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
        (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
          ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
        Module.Finite R X ∧
        (¬ PseudoNull R X → ∀ m : ℕ, let D := Multiplicative (ZMod (p ^ (m + 1)))
          ∀ [TopologicalSpace D] [DiscreteTopology D]
            (q : G →* Multiplicative (PadicInt p) × D), Continuous q →
          Function.Surjective q → π.ker ≤ q.ker →
          ∀ n : ℕ, (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
          (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
            (axisHom p D n).range ≤ (P.inertia G).map q) →
          ∀ τ : G, q τ = (1, .ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) →
          (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
            (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q τ ∈ (MulAction.stabilizer G P).map q) →
          let β := (MulAut.conj τ).toMonoidHom
          let B := fun k => traceCokernel p p (axisSubgroup q (n + k)) β
          Infinite (traceCokernel p p q.ker β) ∧
            ∀ k, Finite (B (k + 1)) → Finite (B k) ∧
              p * Nat.card (B k) ≤ Nat.card (B (k + 1)))

end B0193.Statements

namespace B0193.Statements

def CyclotomicKernelStabilization : Prop :=
  ∀ (p n m : ℕ) [Fact p.Prime] (M Y : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M] [AddCommGroup Y] [Module (Series p 1) Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [ContinuousSMul (Series p 1) Y]
    (J : Submodule (Series p 1) M), Nonempty (J ≃+ Y) →
    let S := Series p 1
    let I := Ideal.span {normElement p n}
    let t := quotientRank p (I • (⊤ : Submodule S J))
    Ideal.span {normElement p m} • (⊤ : Submodule S Y) = ⊥ →
    Finite (M ⧸ (I • J)) → t < min ((p - 1) * p ^ n) ((p - 1) * p ^ m) →
      Ideal.span {(p : S)} • J = ⊥ ∧ I • J = ⊥ ∧
        Finite M ∧ Nat.card M = p ^ t * Nat.card (M ⧸ J)

end B0193.Statements

namespace B0193.Statements

def PlaneBasis (p d : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
    [Module (Series p (d + 2)) M]
    (S : Set (Submodule (Padic p) (Fin (d + 2) → Padic p)))
    (b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p))
    (r : Fin d → Series p (d + 2)) (t : Series p (d + 2)) : Prop :=
  let R := Series p (d + 2)
  let v := fun i j => (b i j : Padic p)
  let U := Submodule.span (Padic p) (Set.range fun i : Fin d => v i.succ.succ)
  let W := U ⊔ Submodule.span (Padic p) {v 1}
  let J := Ideal.span (Set.range fun i => r i - 1)
  let T := (⊤ : Submodule R M)
  (∀ i, ∃ z : Fin (d + 2) → PadicInt p, b i = Pi.single i 1 + (p : PadicInt p) • z) ∧
    Module.finrank (Padic p) U = d ∧ (∀ V ∈ S, Disjoint U V) ∧
    Module.finrank (Padic p) W = d + 1 ∧
    (∀ V ∈ S, Module.finrank (Padic p) V = 1 → Disjoint W V) ∧
    Finite (M ⧸ ((J ⊔ Ideal.span {(p : R), t - 1}) • T)) ∧
    UniformIndices p R (M ⧸ (J • T)) t

def LatticeSpecialization : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (PadicInt p) M]
    [Module (Series p (d + 2)) M] [IsScalarTower (PadicInt p) (Series p (d + 2)) M]
    [Module.Finite (Series p (d + 2)) M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [T2Space M] [ContinuousSMul (Series p (d + 2)) M]
    (ρ : Multiplicative (Fin (d + 2) → PadicInt p) →* Module.End (PadicInt p) M),
    Continuous (fun z : (Fin (d + 2) → PadicInt p) × M => ρ (.ofAdd z.1) z.2) →
    (∀ i x, ρ (.ofAdd (Pi.single i 1)) x = (1 + MvPowerSeries.X i : Series p (d + 2)) • x) →
    ∀ S : Set (Submodule (Padic p) (Fin (d + 2) → Padic p)), S.Finite →
    (∀ V ∈ S, Module.finrank (Padic p) V ≤ 2) →
    (PseudoNull (Series p (d + 2)) M ↔
      ∃ (b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p))
        (r : Fin d → Series p (d + 2)) (t : Series p (d + 2)),
        PlaneBasis p d M S b r t ∧
        (∀ i : Fin d, ∀ x, ρ (.ofAdd (b i.succ.succ)) x = r i • x) ∧
        (∀ x, ρ (.ofAdd (b 1)) x = t • x) ∧
        ∃ n₀, ∀ n ≥ n₀, Finite (M ⧸
          cyclotomicRelations p ρ (fun i => b i.succ.succ) (b 1) n))

end B0193.Statements

namespace B0193.Statements

def UnramifiedSpecialization : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let V := Fin (d + 2) → PadicInt p
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ cν : ContinuousSMul (PadicInt p) X, letI := cν
        ∃ μ : Module R X, letI := μ
          ContinuousSMul R X ∧
          (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
          (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
            ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
          Module.Finite R X ∧
          ∀ S : Set (Submodule (Padic p) (Fin (d + 2) → Padic p)), S.Finite →
          (∀ W ∈ S, Module.finrank (Padic p) W ≤ 2) →
          (PseudoNull R X ↔
            ∃ (b : Module.Basis (Fin (d + 2)) (PadicInt p) V) (r : Fin d → R) (t : R),
              PlaneBasis p d X S b r t ∧
              (∀ (i : Fin d) (g : G), π g = .ofAdd (b i.succ.succ) →
                ∀ x : π.ker, r i • j x = j (MulAut.conjNormal g x)) ∧
              (∀ g : G, π g = .ofAdd (b 1) →
                ∀ x : π.ker, t • j x = j (MulAut.conjNormal g x)) ∧
              ∃ m₀, ∀ m ≥ m₀, ∀ τ : G, π τ = .ofAdd ((p ^ m) • b 1) →
                let U := Submodule.span (PadicInt p)
                  (Set.range (fun i : Fin d => b i.succ.succ) ∪ {(p ^ (m + 1)) • b 1})
                Finite (coinvariantTraceCokernel p p π (latticePreimage π U) τ))

end B0193.Statements

namespace B0193

noncomputable def planeCoordinates {p d : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (π : G →* Multiplicative (Fin (d + 2) → PadicInt p))
    (b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p)) :
    G →* PadicPlane p where
  toFun g := (.ofAdd (b.coord 0 (π g).toAdd), .ofAdd (b.coord 1 (π g).toAdd))
  map_one' := by simp
  map_mul' x y := by simp

namespace Statements

def PlaneCoordinates : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (π : G →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    ∀ b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p),
    let q := planeCoordinates π b
    Continuous q ∧ Function.Surjective q ∧ ∀ m : ℕ,
      let f := (planeReduction p m).comp q
      Function.Surjective f ∧
        f.ker = latticePreimage π (Submodule.span (PadicInt p)
          (Set.range (fun i : Fin d => b i.succ.succ) ∪ {(p ^ m) • b 1})) ∧
        ∀ (a : PadicInt p) (τ : G), π τ = .ofAdd (a • b 1) →
          f τ = (1, .ofAdd (PadicInt.toZModPow m a))

end Statements

end B0193

namespace B0193.Statements

def SubgroupProjections : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G ι : Type) [Group G] [Finite ι]
    (π : G →* Multiplicative (Fin (d + 2) → PadicInt p)) (I : ι → Subgroup G),
    (∀ i, ∃ x ∈ I i, π x ≠ 1) →
    ∃ S : Set (Submodule (Padic p) (Fin (d + 2) → Padic p)), S.Finite ∧
      (∀ L ∈ S, Module.finrank (Padic p) L ≤ 2) ∧
      ∀ b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p),
        let v := fun i j => (b i j : Padic p)
        let U := Submodule.span (Padic p) (Set.range fun i : Fin d => v i.succ.succ)
        let W := U ⊔ Submodule.span (Padic p) {v 1}
        let q := planeCoordinates π b
        (∀ L ∈ S, Disjoint U L) →
        (∀ L ∈ S, Module.finrank (Padic p) L = 1 → Disjoint W L) →
        ∀ i, ∃ x ∈ I i, (q x).1.toAdd ≠ 0 ∧
          ((∀ g ∈ I i, (q g).1.toAdd = 0 → π g = 1) ∨
            ∃ y ∈ I i, planeDet (q x) (q y) ≠ 0)

end B0193.Statements

namespace B0193.Statements

open scoped Pointwise

def PlaneInertia : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    ∃ S : Set (Submodule (Padic p) (Fin (d + 2) → Padic p)), S.Finite ∧
      (∀ L ∈ S, Module.finrank (Padic p) L ≤ 2) ∧
      ∀ b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p),
        let v := fun i j => (b i j : Padic p)
        let U := Submodule.span (Padic p) (Set.range fun i : Fin d => v i.succ.succ)
        let W := U ⊔ Submodule.span (Padic p) {v 1}
        (∀ L ∈ S, Disjoint U L) →
        (∀ L ∈ S, Module.finrank (Padic p) L = 1 → Disjoint W L) →
        ∃ B L : ℕ, ∀ m n : ℕ, m + B ≤ n →
          let D := Multiplicative (ZMod (p ^ m))
          let f := (planeReduction p m).comp (planeCoordinates π b)
          ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
            (axisHom p D n).range ≤ (P.inertia G).map f ∧
              (L < m → (P.inertia G ⊓ f.ker).map π = ⊥ ∨
                (1, .ofAdd ((p : ZMod (p ^ m)) ^ (m - 1))) ∈ (P.inertia G).map f)

end B0193.Statements

namespace B0193.Statements

open scoped Pointwise

def AdjacentTraceCriterion : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π → (∃ w ∈ finiteInertia K Ω, π w ≠ 1) →
    let G := Ω ≃ₐ[K] Ω
    let V := Fin (d + 2) → PadicInt p
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    let T := fun (m : ℕ) (q : G →* Multiplicative (PadicInt p) ×
        Multiplicative (ZMod (p ^ (m + 1)))) (n : ℕ) =>
      let D := Multiplicative (ZMod (p ^ (m + 1)))
      letI : TopologicalSpace D := ⊥
      Continuous q ∧ Function.Surjective q ∧ π.ker ≤ q.ker ∧
        (∃ w ∈ finiteInertia K Ω, q w ≠ 1) ∧
        (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
          (axisHom p D n).range ≤ (P.inertia G).map q) ∧
        ∃ τ : G, q τ = (1, .ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) ∧
          (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
            (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q τ ∈ (MulAction.stabilizer G P).map q) ∧
          let A := fun k => traceCokernel p p (axisSubgroup q (n + k))
            (MulAut.conj τ).toMonoidHom
          ∃ k, Finite (A k) ∧ Finite (A (k + 1)) ∧ Nat.card (A k) = Nat.card (A (k + 1))
    let W := ∃ m q n, T m q n
    let U := ∃ b : Module.Basis (Fin (d + 2)) (PadicInt p) V,
      (∀ i, ∃ v : V, b i = (Pi.single i 1 : V) + (p : PadicInt p) • v) ∧
      ∃ B m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + 1 + B,
        T m ((planeReduction p (m + 1)).comp (planeCoordinates π b)) n
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ μ : Module R X, letI := μ
        ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
        (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
          ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
        Module.Finite R X ∧ (PseudoNull R X ↔ W) ∧ (PseudoNull R X ↔ U)

end B0193.Statements

namespace B0193.Statements

def UniformLatticeGrowth : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (PadicInt p) M]
    [Module (Series p (d + 2)) M] [IsScalarTower (PadicInt p) (Series p (d + 2)) M]
    [Module.Finite (Series p (d + 2)) M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [T2Space M] [ContinuousSMul (Series p (d + 2)) M]
    (ρ : Multiplicative (Fin (d + 2) → PadicInt p) →* Module.End (PadicInt p) M),
    Continuous (fun z : (Fin (d + 2) → PadicInt p) × M => ρ (.ofAdd z.1) z.2) →
    (∀ i x, ρ (.ofAdd (Pi.single i 1)) x = (1 + MvPowerSeries.X i : Series p (d + 2)) • x) →
    ∀ S : Set (Submodule (Padic p) (Fin (d + 2) → Padic p)), S.Finite →
    (∀ V ∈ S, Module.finrank (Padic p) V ≤ 2) →
    (PseudoNull (Series p (d + 2)) M ↔
      ∃ (v : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p))
        (r : Fin d → Series p (d + 2)) (h : Series p (d + 2)),
        PlaneBasis p d M S v r h ∧
        (∀ i : Fin d, ∀ x, ρ (.ofAdd (v i.succ.succ)) x = r i • x) ∧
        (∀ x, ρ (.ofAdd (v 1)) x = h • x) ∧
        (∃ n₀, ∀ n ≥ n₀, Finite (M ⧸
          cyclotomicRelations p ρ (fun i => v i.succ.succ) (v 1) n)) ∧
        ∀ a l : ℕ, ∃ b B : ℕ, l ≤ b ∧
          ∀ (m : ℕ) (Y : Type) [AddCommGroup Y] [Module (Series p 1) Y]
            [Module.Finite (Series p 1) Y] [TopologicalSpace Y] [T2Space Y]
            [ContinuousSMul (Series p 1) Y] (f : M →+ Y), Continuous f →
            (∀ i : Fin d, ∀ x, f (ρ (.ofAdd (v i.succ.succ)) x) = f x) →
            (∀ x, f (ρ (.ofAdd ((p ^ m) • v 1)) x) = f x) →
            (∀ x, f (ρ (.ofAdd (v 0)) x) = (1 + MvPowerSeries.X 0 : Series p 1) • f x) →
            (∃ q : (Fin a → PadicInt p) →+ (Y ⧸ f.range), Function.Surjective q) →
            ∀ J : ℕ → Submodule (Series p 1) Y,
              (∀ n ≥ m + l, Finite (Y ⧸ J n)) →
              (∀ n ≥ m + l, J (n + 1) = Ideal.span {normElement p n} • J n) →
              ∀ n ≥ m + b,
                let t := quotientRank p (⊥ : Submodule (Series p 1) (J n))
                let A := fun i => Nat.card (Y ⧸ J i)
                J (n + 1) = Ideal.span {(p : Series p 1)} • J n ∧
                  t ≤ B ∧ A (n + 1) = p ^ t * A n ∧
                  A (n + 2) * A n ≤ A (n + 1) * A (n + 1) ∧
                  ∀ (k : ℕ) (g : Module.End (Series p 1) Y), 2 * B ≤ k →
                    g ^ (p ^ (k + 1)) = 1 → (∀ x ∈ J n, g x ∈ J n) →
                    (J n).map (∑ j ∈ Finset.range p, g ^ (p ^ k * j)) = J (n + 1))

end B0193.Statements

namespace B0193.Statements

def PlaneRestriction : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    ∀ (b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p)) (m : ℕ),
      let q := (planeReduction p m).comp (planeCoordinates π b)
      let X := unramifiedModule K Ω p π.ker
      let Y := unramifiedModule K Ω p q.ker
      let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
      ∃ (h : π.ker ≤ q.ker) (f : X →+ Y), Continuous f ∧ IsClosed (Set.range f) ∧
        (∀ x, f (j x) = .ofMul (QuotientGroup.mk (Subgroup.inclusion h x))) ∧
        (∀ g ∈ q.ker, ∀ x, f (j (MulAut.conjNormal g x)) = f (j x)) ∧
        ∃ a : (Fin (d + 1) → PadicInt p) →+ (Y ⧸ f.range), Function.Surjective a

end B0193.Statements

namespace B0193.Statements

def TwoNormImages : Prop :=
  ∀ (p n m : ℕ) [Fact p.Prime] (M Y : Type) [AddCommGroup M] [Module (Series p 1) M]
    [Module.Finite (Series p 1) M] [AddCommGroup Y] [Module (Series p 1) Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [ContinuousSMul (Series p 1) Y]
    (J : Submodule (Series p 1) M) (g : Module.End (Series p 1) M) (e : Y ≃+ J),
    (∀ y, g (e y).val = (e ((1 + MvPowerSeries.X 0 : Series p 1) • y)).val) →
    let S := Series p 1
    let I := Ideal.span {normElement p n}
    let P := ∑ j ∈ Finset.range p, g ^ (p ^ m * j)
    let t := quotientRank p (I • (⊤ : Submodule S J))
    Finite (M ⧸ (I • J)) → t < min ((p - 1) * p ^ n) ((p - 1) * p ^ m) →
      I • J = Ideal.span {(p : S)} • J ∧ J.map P = I • J ∧
        Nat.card (M ⧸ (I • J)) = p ^ t * Nat.card (M ⧸ J) ∧
        Finite (M ⧸ LinearMap.range P) ∧
        ∀ L : Submodule S M, L ≤ I • J → L ⊔ LinearMap.range P = LinearMap.range P

end B0193.Statements

namespace B0193.Statements

def OrdinaryClassGroup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω],
    Nonempty (((Ω ≃ₐ[K] Ω) ⧸ abelianProPKernel p (ordinaryRelations K Ω)) ≃*
      PrimaryClasses p K)

def FiniteLayerClasses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (E : IntermediateField K Ω) [FiniteDimensional K E],
    letI : NumberField E := NumberField.of_module_finite K E
    let H := E.fixingSubgroup
    let M := unramifiedModule K Ω p H
    Nonempty (M ≃+ Additive (PrimaryClasses p E)) ∧
      Nat.card M = p ^ (NumberField.classNumber E).factorization p ∧
      ∀ (r : ℕ) (α : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[K] Ω)), Finite (traceCokernel p r H α)

def LatticeInertia : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π → 0 < d → ∃ w ∈ finiteInertia K Ω, π w ≠ 1

end B0193.Statements

namespace B0193

noncomputable abbrev axisField {p : ℕ} [Fact p.Prime] {D K Ω : Type} [CommGroup D]
    [Field K] [Field Ω] [Algebra K Ω]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D) (n : ℕ) :=
  IntermediateField.fixedField (axisSubgroup q n)

noncomputable def axisClassOrder {p : ℕ} [Fact p.Prime] {D K Ω : Type} [CommGroup D]
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D)
    (h : ∀ n, FiniteDimensional K (axisField q n)) (n : ℕ) : ℕ :=
  letI := h n
  letI : NumberField (axisField q n) := NumberField.of_module_finite K _
  Nat.card (PrimaryClasses p (axisField q n))

def axisRamification {p : ℕ} [Fact p.Prime] {D K Ω : Type} [CommGroup D]
    [Field K] [Field Ω] [Algebra K Ω]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D) (n : ℕ) : Prop :=
  ∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
    (P.inertia (Ω ≃ₐ[K] Ω)).map q ≠ ⊥ →
      (axisHom p D n).range ≤ (P.inertia (Ω ≃ₐ[K] Ω)).map q

noncomputable def lineCoordinate {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (π : G →* Multiplicative (Fin 1 → PadicInt p)) :
    G →* Multiplicative (PadicInt p) × Multiplicative (ZMod 1) where
  toFun g := (.ofAdd ((π g).toAdd 0), 1)
  map_one' := by simp
  map_mul' x y := by simp

namespace Statements

def AxisClassNumbers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    ∃ h : ∀ n, FiniteDimensional K (axisField q n),
      let A := axisClassOrder q h
      let Y := unramifiedModule K Ω p q.ker
      ∀ b, axisRamification q b →
        (Finite Y ↔ ∃ n ≥ b, A n = A (n + 1)) ∧
        (∀ n ≥ b, A n = A (n + 1) → ∀ j ≥ n, A j = Nat.card Y) ∧
        (Infinite Y → ∀ n ≥ b, p * A n ≤ A (n + 1))

def LineRamification : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin 1 → PadicInt p)),
    Continuous π → Function.Surjective π →
    let q := lineCoordinate π
    (∃ w ∈ finiteInertia K Ω, q w ≠ 1) ∧ ∃ b, ∀ n ≥ b, axisRamification q n

def LineClassCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin 1 → PadicInt p)),
    Continuous π → Function.Surjective π →
    let q := lineCoordinate π
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p 1
    ∃ (h : ∀ n, FiniteDimensional K (axisField q n))
      (ν : Module (PadicInt p) X) (μ : Module R X), letI := ν; letI := μ
      let A := axisClassOrder q h
      ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
      (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
      (∀ (i : Fin 1) (g : Ω ≃ₐ[K] Ω), π g = .ofAdd (Pi.single i 1) → ∀ x : π.ker,
        ((1 : R) + (MvPowerSeries.X i : R)) • j x = j (MulAut.conjNormal g x)) ∧
      Module.Finite R X ∧ (PseudoNull R X ↔ Finite X) ∧
      (∃ b, ∀ n ≥ b, axisRamification q n) ∧
      ∀ b, axisRamification q b →
        (PseudoNull R X ↔ ∃ n ≥ b, A n = A (n + 1)) ∧
        (∀ n ≥ b, A n = A (n + 1) → ∀ k ≥ n, A k = Nat.card X) ∧
        (¬ PseudoNull R X → ∀ n ≥ b, p * A n ≤ A (n + 1))

end Statements

end B0193

namespace B0193.Statements

open NumberField

def UniquePrimeClasses : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω],
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 → ¬ p ∣ classNumber K →
    ∀ (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
    Continuous π → Function.Surjective π →
    (∀ J : Subgroup (Ω ≃ₐ[K] Ω), π.ker ≤ J → Subsingleton (unramifiedModule K Ω p J)) ∧
    ∀ (E : IntermediateField K Ω) [FiniteDimensional K E], π.ker ≤ E.fixingSubgroup →
      letI : NumberField E := NumberField.of_module_finite K E
      Subsingleton (PrimaryClasses p E)

open scoped Pointwise

def CyclicClassGrowth : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ μ : Module R X, letI := μ
        ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
        (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
          ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
        Module.Finite R X ∧
        (¬ PseudoNull R X → ∀ m : ℕ, let D := Multiplicative (ZMod (p ^ (m + 1)))
          ∀ [TopologicalSpace D] [DiscreteTopology D]
            (q : G →* Multiplicative (PadicInt p) × D), Continuous q →
          Function.Surjective q → π.ker ≤ q.ker →
          ∃ h : ∀ k, FiniteDimensional K (axisField q k),
            let A := axisClassOrder q h
            ∀ n : ℕ, (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
              (P.inertia G).map π ≠ ⊥ → (axisHom p D n).range ≤ (P.inertia G).map q) →
            (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
              (P.inertia G ⊓ q.ker).map π = ⊥ ∨
                (1, Multiplicative.ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) ∈
                  (MulAction.stabilizer G P).map q) →
            ∀ k ≥ n, p * A k ≤ A (k + 1))

end B0193.Statements

namespace B0193.Statements

def OneVariable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin 1 → PadicInt p)),
    Continuous π → Function.Surjective π →
    let q := lineCoordinate π
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p 1
    ∃ (h : ∀ n, FiniteDimensional K (axisField q n))
      (ν : Module (PadicInt p) X) (μ : Module R X), letI := ν; letI := μ
      let A := axisClassOrder q h
      ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
      (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
      (∀ (i : Fin 1) (g : Ω ≃ₐ[K] Ω), π g = .ofAdd (Pi.single i 1) → ∀ x : π.ker,
        ((1 : R) + (MvPowerSeries.X i : R)) • j x = j (MulAut.conjNormal g x)) ∧
      Module.Finite R X ∧ (PseudoNull R X ↔ Finite X) ∧
      (PseudoNull R X ↔ ∃ B, ∀ n, A n ≤ B) ∧ (∃ b, ∀ n ≥ b, axisRamification q n) ∧
      (PseudoNull R X ↔ ∃ n, axisRamification q n ∧ A (n + 1) = A n) ∧
      (∀ n, axisRamification q n → A (n + 1) = A n → ∀ k ≥ n, A k = Nat.card X) ∧
      (¬ PseudoNull R X → ∀ n, axisRamification q n → p * A n ≤ A (n + 1))

def CyclotomicLayerClasses : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime],
    let T := fun (K : Type) [Field K] [NumberField K] =>
      ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
        (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)),
      Continuous π → Function.Surjective π →
      ∀ (E : IntermediateField K Ω) [FiniteDimensional K E], π.ker ≤ E.fixingSubgroup →
        letI : NumberField E := NumberField.of_module_finite K E
        Subsingleton (PrimaryClasses p E)
    T ℚ ∧
    (∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K],
      p = 2 ∨ p % 4 = 3 → T K) ∧
    (∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K],
      p = 3 ∨ p % 3 = 2 → T K)

end B0193.Statements

namespace B0193

open NumberField
open scoped Pointwise

def IsAbsoluteFrobenius {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (P : Ideal (integralClosure ℤ Ω)) (g : Ω ≃ₐ[K] Ω) : Prop :=
  ∀ x : integralClosure ℤ Ω, g • x - x ^ Nat.card (𝓞 K ⧸ P.comap (integerEmbedding K Ω)) ∈ P

namespace Statements

def AbsoluteFrobenius : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal],
    let G := Ω ≃ₐ[K] Ω
    (∃ g : G, IsAbsoluteFrobenius P g) ∧
    ∀ g : G, IsAbsoluteFrobenius P g →
      g ∈ MulAction.stabilizer G P ∧
      ∀ h : G, IsAbsoluteFrobenius P h ↔ g⁻¹ * h ∈ P.inertia G

def FrobeniusPowers : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal] (g : Ω ≃ₐ[K] Ω),
    IsAbsoluteFrobenius P g →
    (∀ (r : ℕ) (x : integralClosure ℤ Ω),
      (g ^ r) • x - x ^ (Nat.card (𝓞 K ⧸ P.comap (integerEmbedding K Ω)) ^ r) ∈ P) ∧
    ∀ σ : Ω ≃ₐ[K] Ω, IsAbsoluteFrobenius (σ • P) (σ * g * σ⁻¹)

end Statements

end B0193

namespace B0193.Statements

open NumberField
open scoped Pointwise nonZeroDivisors

def FrobeniusRestriction : Prop :=
  ∀ (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
    [Algebra L Ω] [IsScalarTower K L Ω] [NumberField K] [NumberField L]
    [IsAlgClosure K Ω] (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal]
    (g : Ω ≃ₐ[K] Ω) (h : Ω ≃ₐ[L] Ω),
    IsAbsoluteFrobenius P g → IsAbsoluteFrobenius P h →
    let w := P.comap (integerEmbedding L Ω)
    h.restrictScalars K * (g ^ w.inertiaDeg (𝓞 K))⁻¹ ∈ P.inertia (Ω ≃ₐ[K] Ω)

def FrobeniusConjugation : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal] (σ : Ω ≃ₐ[K] Ω)
    (g : Ω ≃ₐ[E] Ω), IsAbsoluteFrobenius P g →
    letI : NumberField E := NumberField.of_module_finite K E
    let v := P.comap (integerEmbedding E Ω)
    let w := (σ • P).comap (integerEmbedding E Ω)
    let a := E.fixingSubgroupEquiv
    w = σ.restrictNormal E • v ∧ w.absNorm = v.absNorm ∧
      IsAbsoluteFrobenius (σ • P) (a (MulAut.conjNormal σ (a.symm g)))

def PrimaryFrobenius : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω],
    ∃ e : ((Ω ≃ₐ[K] Ω) ⧸ abelianProPKernel p (ordinaryRelations K Ω)) ≃* PrimaryClasses p K,
      ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal] (g : Ω ≃ₐ[K] Ω),
        IsAbsoluteFrobenius P g → ∀ v : (Ideal (𝓞 K))⁰, v.val = P.comap (integerEmbedding K Ω) →
        ∀ c : ℕ, ClassGroup.mk0 v ^ c ∈ PrimaryClasses p K →
          (e (QuotientGroup.mk (g ^ c))).val = ClassGroup.mk0 v ^ c

end B0193.Statements

namespace B0193

open NumberField
open scoped nonZeroDivisors Pointwise

abbrev OrdinaryQuotient (p : ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] :=
  (Ω ≃ₐ[K] Ω) ⧸ abelianProPKernel p (ordinaryRelations K Ω)

def IsPrimaryArtinInverse {p : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] (e : OrdinaryQuotient p K Ω ≃* PrimaryClasses p K) : Prop :=
  ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal] (g : Ω ≃ₐ[K] Ω),
    IsAbsoluteFrobenius P g → ∀ v : (Ideal (𝓞 K))⁰, v.val = P.comap (integerEmbedding K Ω) →
    ∀ c : ℕ, ClassGroup.mk0 v ^ c ∈ PrimaryClasses p K →
      (e (QuotientGroup.mk (g ^ c))).val = ClassGroup.mk0 v ^ c

namespace Statements

def PrimaryPrimeClasses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]
    (S : Submonoid (ClassGroup (𝓞 K))),
    (∀ v : (Ideal (𝓞 K))⁰, v.val.IsMaximal → ∀ c : ℕ,
      ClassGroup.mk0 v ^ c ∈ PrimaryClasses p K → ClassGroup.mk0 v ^ c ∈ S) →
    ∀ x : PrimaryClasses p K, x.val ∈ S

def UniquePrimaryArtin : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω],
    ∃! e : OrdinaryQuotient p K Ω ≃* PrimaryClasses p K, IsPrimaryArtinInverse e

def ArtinNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K L Ω : Type) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [NumberField K] [NumberField L] [IsAlgClosure K Ω]
    (e : OrdinaryQuotient p K Ω ≃* PrimaryClasses p K)
    (u : OrdinaryQuotient p L Ω ≃* PrimaryClasses p L),
    IsPrimaryArtinInverse e → IsPrimaryArtinInverse u →
    ∀ N : ClassGroup (𝓞 L) →* ClassGroup (𝓞 K), IsClassNorm (𝓞 K) (𝓞 L) N →
    ∀ g : Ω ≃ₐ[L] Ω, N (u (QuotientGroup.mk g)).val =
      (e (QuotientGroup.mk (g.restrictScalars K))).val

def ArtinConjugation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E],
    letI : NumberField E := NumberField.of_module_finite K E
    ∀ e : OrdinaryQuotient p E Ω ≃* PrimaryClasses p E, IsPrimaryArtinInverse e →
    ∀ (σ : Ω ≃ₐ[K] Ω) (g : Ω ≃ₐ[E] Ω),
      let a := E.fixingSubgroupEquiv
      let t := MulSemiringAction.toRingEquiv (E ≃ₐ[K] E) (𝓞 E) (σ.restrictNormal E)
      ClassGroup.mulEquiv t (e (QuotientGroup.mk g)).val =
        (e (QuotientGroup.mk (a (MulAut.conjNormal σ (a.symm g))))).val

end Statements

end B0193

namespace B0193

open NumberField
open scoped Pointwise

noncomputable def classAction {K L : Type} [Field K] [Field L] [Algebra K L]
    [NumberField L] (p : ℕ) (σ : L ≃ₐ[K] L) : AddMonoid.End (Additive (PrimaryClasses p L)) :=
  let t := MulSemiringAction.toRingEquiv (L ≃ₐ[K] L) (𝓞 L) σ
  let f := (ClassGroup.mulEquiv t).toMonoidHom.comp (PrimaryClasses p L).subtype
  (f.codRestrict (PrimaryClasses p L) (by
    intro x
    obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent.mp x.property
    apply CommGroup.mem_primaryComponent.mpr
    exact ⟨n, by rw [← map_pow, show x ^ p ^ n = 1 from Subtype.ext hn, map_one]⟩)).toAdditive

noncomputable def classTrace {K L : Type} [Field K] [Field L] [Algebra K L]
    [NumberField L] (p r : ℕ) (σ : L ≃ₐ[K] L) : AddMonoid.End (Additive (PrimaryClasses p L)) :=
  ∑ i ∈ Finset.range r, classAction p σ ^ i

abbrev classTraceCokernel {K L : Type} [Field K] [Field L] [Algebra K L]
    [NumberField L] (p r : ℕ) (σ : L ≃ₐ[K] L) :=
  Additive (PrimaryClasses p L) ⧸ (classTrace p r σ).range

abbrev axisClassCokernel {p : ℕ} [Fact p.Prime] {D K Ω : Type} [CommGroup D]
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D)
    (h : ∀ i, FiniteDimensional K (axisField q i) ∧ IsGalois K (axisField q i))
    (τ : Ω ≃ₐ[K] Ω) (r i : ℕ) :=
  letI := (h i).1
  letI := (h i).2
  letI : NumberField (axisField q i) := NumberField.of_module_finite K _
  classTraceCokernel p r (τ.restrictNormal (axisField q i))

namespace Statements

def ClassTraceComparison : Prop :=
  ∀ (p r : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E] (σ : Ω ≃ₐ[K] Ω),
    letI : NumberField E := NumberField.of_module_finite K E
    Nonempty (traceCokernel p r E.fixingSubgroup (MulAut.conj σ).toMonoidHom ≃+
      classTraceCokernel p r (σ.restrictNormal E))

def IntegralCriterion : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let V := Fin (d + 2) → PadicInt p
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    let T := fun (m : ℕ) (q : G →* Multiplicative (PadicInt p) ×
        Multiplicative (ZMod (p ^ (m + 1)))) (n : ℕ) =>
      let D := Multiplicative (ZMod (p ^ (m + 1)))
      letI : TopologicalSpace D := ⊥
      Continuous q ∧ Function.Surjective q ∧ π.ker ≤ q.ker ∧
        (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
          (axisHom p D n).range ≤ (P.inertia G).map q) ∧
        ∃ τ : G, q τ = (1, .ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) ∧
          (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
            (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q τ ∈ (MulAction.stabilizer G P).map q) ∧
          ∃ h : ∀ i, FiniteDimensional K (axisField q i) ∧ IsGalois K (axisField q i),
            let B := axisClassCokernel q h τ p
            ∃ k, Nat.card (B (n + k)) = Nat.card (B (n + k + 1))
    let W := ∃ m q n, T m q n
    let U := ∃ b : Module.Basis (Fin (d + 2)) (PadicInt p) V,
      (∀ i, ∃ v : V, b i = (Pi.single i 1 : V) + (p : PadicInt p) • v) ∧
      ∃ B m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + 1 + B,
        T m ((planeReduction p (m + 1)).comp (planeCoordinates π b)) n
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ μ : Module R X, letI := μ
        ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
        (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
          ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
        Module.Finite R X ∧ (PseudoNull R X ↔ W) ∧ (PseudoNull R X ↔ U)

def ClassTraceOrders : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    ∀ n, axisRamification q n → ∀ (τ : Ω ≃ₐ[K] Ω) (r : ℕ),
    ∃ h : ∀ i, FiniteDimensional K (axisField q i) ∧ IsGalois K (axisField q i),
      let Y := traceCokernel p r q.ker (MulAut.conj τ).toMonoidHom
      let B := axisClassCokernel q h τ r
      (Finite Y ↔ ∃ k ≥ n, Nat.card (B k) = Nat.card (B (k + 1))) ∧
      (∀ k ≥ n, Nat.card (B k) = Nat.card (B (k + 1)) →
        ∀ j ≥ k, Nat.card (B j) = Nat.card Y) ∧
      (Infinite Y → ∀ k ≥ n, p * Nat.card (B k) ≤ Nat.card (B (k + 1)))

end Statements

end B0193

namespace B0193.Statements

open scoped Pointwise

def IntegralGrowth : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ μ : Module R X, letI := μ
        ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
        (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
          ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
        Module.Finite R X ∧
        (¬ PseudoNull R X → ∀ m : ℕ, let D := Multiplicative (ZMod (p ^ (m + 1)))
          ∀ [TopologicalSpace D] [DiscreteTopology D]
            (q : G →* Multiplicative (PadicInt p) × D), Continuous q →
          Function.Surjective q → π.ker ≤ q.ker →
          ∀ n : ℕ, (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
            (P.inertia G).map π ≠ ⊥ → (axisHom p D n).range ≤ (P.inertia G).map q) →
          ∀ τ : G, q τ = (1, .ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) →
          (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (p : integralClosure ℤ Ω) ∈ P →
            (P.inertia G ⊓ q.ker).map π = ⊥ ∨ q τ ∈ (MulAction.stabilizer G P).map q) →
          Infinite (traceCokernel p p q.ker (MulAut.conj τ).toMonoidHom) ∧
          ∃ h : ∀ i, FiniteDimensional K (axisField q i) ∧ IsGalois K (axisField q i),
            let B := axisClassCokernel q h τ p
            ∀ k ≥ n, p * Nat.card (B k) ≤ Nat.card (B (k + 1)))

end B0193.Statements

namespace B0193

open NumberField
open scoped nonZeroDivisors

def IsPrimaryNorm {p : ℕ} {K L : Type} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (f : PrimaryClasses p L →* PrimaryClasses p K) : Prop :=
  ∀ I : (Ideal (𝓞 L))⁰, ∀ J : (Ideal (𝓞 K))⁰,
    Ideal.relNorm (𝓞 K) I.val = J.val →
    ∀ x : PrimaryClasses p L, x.val = ClassGroup.mk0 I → (f x).val = ClassGroup.mk0 J

def PrimaryNormGrowth (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] : Prop :=
  ∃! f : PrimaryClasses p L →* PrimaryClasses p K,
    let a := (classNumber L).factorization p
    let b := (classNumber K).factorization p
    let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
    IsPrimaryNorm f ∧ Function.Surjective f ∧
      b + t ≤ a ∧ (b + t = a ↔ ∀ x : f.ker, x ^ p = 1)

namespace Statements

def ArtinNormSurjectivity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K L Ω : Type) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [NumberField K] [NumberField L] [IsAlgClosure K Ω],
    let P := ∀ g : Ω ≃ₐ[K] Ω, ∃ h : Ω ≃ₐ[L] Ω,
      g * (h.restrictScalars K)⁻¹ ∈ abelianProPKernel p (ordinaryRelations K Ω)
    (∃! f : PrimaryClasses p L →* PrimaryClasses p K, IsPrimaryNorm f) ∧
      (∀ f : PrimaryClasses p L →* PrimaryClasses p K, IsPrimaryNorm f →
        (Function.Surjective f ↔ P)) ∧ (PrimaryNormGrowth p K L ↔ P)

def AxisNormGrowth : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    ∀ n : ℕ, (∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
      (axisHom p D n).range ≤ (P.inertia (Ω ≃ₐ[K] Ω)).map q) →
    ∀ j ≥ n, let E := axisField q n
    let L := axisField q j
    ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
      letI : NumberField E := NumberField.of_module_finite K E
      letI : NumberField L := NumberField.of_module_finite K L
      letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      PrimaryNormGrowth p E L

end Statements

end B0193

namespace B0193

noncomputable def layerKernel {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (p : ℕ) (H L : Subgroup (Ω ≃ₐ[K] Ω)) : AddSubgroup (unramifiedModule K Ω p H) :=
  ((((unramifiedKernel K Ω p L).map L.subtype).comap H.subtype).map
    (QuotientGroup.mk' (unramifiedKernel K Ω p H))).toAddSubgroup

namespace Statements

def PrimaryNormKernel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (E L : IntermediateField K Ω)
    [FiniteDimensional K E] [FiniteDimensional K L] (h : E ≤ L)
    (H : Subgroup (Ω ≃ₐ[K] Ω)), ∀ u : H ≤ L.fixingSubgroup,
    (∀ z : L.fixingSubgroup, ∃ x : H, ∃ t : L.fixingSubgroup,
      t.val ∈ ordinaryRelations K Ω ∧ z = Subgroup.inclusion u x * t) →
    letI : NumberField E := NumberField.of_module_finite K E
    letI : NumberField L := NumberField.of_module_finite K L
    letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let J := layerKernel p H E.fixingSubgroup
    let V := layerKernel p H L.fixingSubgroup
    V ≤ J ∧ ∃! f : PrimaryClasses p L →* PrimaryClasses p E,
      IsPrimaryNorm f ∧ Nonempty ((J ⧸ V.comap J.subtype) ≃+ Additive f.ker)

def AxisNormKernel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    ∀ n : ℕ, (∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
      (axisHom p D n).range ≤ (P.inertia (Ω ≃ₐ[K] Ω)).map q) →
    ∀ j ≥ n, let E := axisField q n
    let L := axisField q j
    let J := layerKernel p q.ker (axisSubgroup q n)
    let V := layerKernel p q.ker (axisSubgroup q j)
    V ≤ J ∧ ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
      letI : NumberField E := NumberField.of_module_finite K E
      letI : NumberField L := NumberField.of_module_finite K L
      letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ∃! f : PrimaryClasses p L →* PrimaryClasses p E,
        IsPrimaryNorm f ∧ Nonempty ((J ⧸ V.comap J.subtype) ≃+ Additive f.ker)

end Statements

end B0193

namespace B0193.Statements

def AxisNormRecurrence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    ∀ n : ℕ, axisRamification q n → ∀ g, q g = (.ofAdd 1, 1) →
    let Y := unramifiedModule K Ω p q.ker
    let j := fun x : q.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
    let J := fun i => layerKernel p q.ker (axisSubgroup q i)
    ∀ (k : ℕ) (y : Y), y ∈ J (n + k) ↔ ∃ x : q.ker, j x ∈ J n ∧
      ∑ i ∈ Finset.range (p ^ k), j (MulAut.conjNormal (g ^ (p ^ n * i)) x) = y

end B0193.Statements

namespace B0193.Statements

open scoped MvPowerSeries.WithPiTopology

def AxisModule : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q →
    let Y := unramifiedModule K Ω p q.ker
    let j := fun x : q.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
    ∃ μ : Module (Series p 1) Y, letI := μ
      ContinuousSMul (Series p 1) Y ∧ Module.Finite (Series p 1) Y ∧
        ∀ g, q g = (.ofAdd 1, 1) → ∀ x : q.ker,
          ((1 : Series p 1) + MvPowerSeries.X 0) • j x = j (MulAut.conjNormal g x)

def AxisSubmodules : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    let Y := unramifiedModule K Ω p q.ker
    let j := fun x : q.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
    ∃ μ : Module (Series p 1) Y, letI := μ
      ContinuousSMul (Series p 1) Y ∧ Module.Finite (Series p 1) Y ∧
      (∀ g, q g = (.ofAdd 1, 1) → ∀ x : q.ker,
        ((1 : Series p 1) + MvPowerSeries.X 0) • j x = j (MulAut.conjNormal g x)) ∧
      ∃ (h : ∀ i, FiniteDimensional K (axisField q i)) (J : ℕ → Submodule (Series p 1) Y),
        ∀ n, (J n).toAddSubgroup = layerKernel p q.ker (axisSubgroup q n) ∧
          Finite (Y ⧸ J n) ∧ (axisRamification q n →
            J (n + 1) = Ideal.span {normElement p n} • J n ∧
            Nat.card (Y ⧸ J n) = axisClassOrder q h n)

def SmallAxisNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    ∀ n : ℕ, axisRamification q n →
    let E := axisField q n
    let L := axisField q (n + 1)
    let J := layerKernel p q.ker (axisSubgroup q n)
    let V := layerKernel p q.ker (axisSubgroup q (n + 1))
    ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
      letI : NumberField E := NumberField.of_module_finite K E
      letI : NumberField L := NumberField.of_module_finite K L
      letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ∃! f : PrimaryClasses p L →* PrimaryClasses p E,
        let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
        IsPrimaryNorm f ∧ Function.Surjective f ∧ (t < (p - 1) * p ^ n →
          (∀ y, y ∈ V ↔ ∃ x ∈ J, p • x = y) ∧
          (NumberField.classNumber E).factorization p + t =
            (NumberField.classNumber L).factorization p ∧
          (∀ x : f.ker, x ^ p = 1) ∧ Nonempty ((J ⧸ multiples p ℤ J) ≃+ Additive f.ker))

end B0193.Statements

namespace B0193

open scoped MvPowerSeries.WithPiTopology Pointwise

def ElementaryAxisNorm {K Ω D : Type} [Field K] [Field Ω] [Algebra K Ω] [NumberField K]
    {p : ℕ} [Fact p.Prime] [CommGroup D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D) (n B : ℕ) : Prop :=
  let E := axisField q n
  let L := axisField q (n + 1)
  ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
    letI : NumberField E := NumberField.of_module_finite K E
    letI : NumberField L := NumberField.of_module_finite K L
    letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ∃! f : PrimaryClasses p L →* PrimaryClasses p E,
      let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
      IsPrimaryNorm f ∧ Function.Surjective f ∧ (∀ x : f.ker, x ^ p = 1) ∧ t ≤ B ∧
        (NumberField.classNumber E).factorization p + t =
          (NumberField.classNumber L).factorization p

namespace Statements

def PlaneDecompositionIndex : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    ∀ b : Module.Basis (Fin (d + 2)) (PadicInt p) (Fin (d + 2) → PadicInt p),
    ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal] (m n : ℕ),
      let G := Ω ≃ₐ[K] Ω
      let I := P.inertia G
      let D := Multiplicative (ZMod (p ^ (m + 1)))
      let q := planeCoordinates π b
      let f := (planeReduction p (m + 1)).comp q
      let H := MulAction.stabilizer G P
      2 ≤ Module.finrank (PadicInt p) (latticeImage π I) →
      (axisHom p D n).range ≤ I.map f →
      (I ⊓ f.ker).map π = ⊥ ∨ (1, .ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) ∈ I.map f →
      0 < (H.map q).index ∧ ∀ k, (H.map ((planeReduction p k).comp q)).index ∣ (H.map q).index

def ElementaryNormGrowth : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    ∀ n : ℕ, (∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
      (axisHom p D n).range ≤ (P.inertia (Ω ≃ₐ[K] Ω)).map q) →
    ∀ (h : ∀ i, FiniteDimensional K (axisField q i)) (B : ℕ),
    (∀ y, y ∈ layerKernel p q.ker (axisSubgroup q (n + 1)) ↔
      ∃ x ∈ layerKernel p q.ker (axisSubgroup q n), p • x = y) →
    axisClassOrder q h (n + 1) ≤ p ^ B * axisClassOrder q h n →
    ElementaryAxisNorm q n B

def UniformClassGrowth : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let V := Fin (d + 2) → PadicInt p
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ μ : Module R X, letI := μ
        ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
        (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
          ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
        Module.Finite R X ∧ (PseudoNull R X →
          ∃ (v : Module.Basis (Fin (d + 2)) (PadicInt p) V) (b B : ℕ),
            (∀ i, ∃ z : Fin (d + 2) → PadicInt p,
              v i = (Pi.single i (1 : PadicInt p) : Fin (d + 2) → PadicInt p) +
                (p : PadicInt p) • z) ∧
            ∀ m : ℕ,
              let D := Multiplicative (ZMod (p ^ m))
              let Q := planeCoordinates π v
              let q := (planeReduction p m).comp Q
              (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
                2 ≤ Module.finrank (PadicInt p) (latticeImage π (P.inertia G)) →
                let H := MulAction.stabilizer G P
                0 < (H.map Q).index ∧ (H.map q).index ∣ (H.map Q).index) ∧
              ∃ h : ∀ i, FiniteDimensional K (axisField q i),
                let A := axisClassOrder q h
                ∀ n ≥ m + b,
                  (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal →
                    (P.inertia G).map π ≠ ⊥ → (axisHom p D n).range ≤ (P.inertia G).map q) ∧
                  ElementaryAxisNorm q n B ∧ A (n + 2) * A n ≤ A (n + 1) * A (n + 1))

end Statements

end B0193

namespace B0193.Statements

open scoped MvPowerSeries.WithPiTopology Pointwise

def AxisRankBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    ∀ n : ℕ, axisRamification q n →
    let Y := unramifiedModule K Ω p q.ker
    let E := axisField q n
    let L := axisField q (n + 1)
    ∀ [Module (PadicInt p) Y] [ContinuousSMul (PadicInt p) Y],
    ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
      letI : NumberField E := NumberField.of_module_finite K E
      letI : NumberField L := NumberField.of_module_finite K L
      letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ∃! f : PrimaryClasses p L →* PrimaryClasses p E,
        let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
        IsPrimaryNorm f ∧ (t < (p - 1) * p ^ n →
          Module.Finite (PadicInt p) Y ∧ Module.finrank (PadicInt p) Y ≤ t)

def OrdinaryCoinvariantRank : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ cν : ContinuousSMul (PadicInt p) X, letI := cν
        ∃ μ : Module R X, letI := μ
          ContinuousSMul R X ∧
          (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
          (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
            ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
          Module.Finite R X ∧ (¬ PseudoNull R X →
            ∀ m : ℕ, let D := Multiplicative (ZMod (p ^ (m + 1)))
            ∀ [TopologicalSpace D] [DiscreteTopology D]
              (q : G →* Multiplicative (PadicInt p) × D), Continuous q →
            Function.Surjective q → π.ker ≤ q.ker →
            let M := X ⧸ unramifiedDifferences p π q.ker
            Module.Finite (PadicInt p) M →
              p ^ (m + 1) ≤ Module.finrank (PadicInt p) M ∧
              ∀ P ∈ Module.support R X, P.asIdeal.height ≤ 1 → (p : R) ∉ P.asIdeal)

def LowerClassGrowth : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ μ : Module R X, letI := μ
        ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
        (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
          ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
        Module.Finite R X ∧ (¬ PseudoNull R X →
          ∀ m : ℕ, let D := Multiplicative (ZMod (p ^ (m + 1)))
          ∀ [TopologicalSpace D] [DiscreteTopology D]
            (q : G →* Multiplicative (PadicInt p) × D), Continuous q →
          Function.Surjective q → π.ker ≤ q.ker → ∀ n : ℕ,
          (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
            (axisHom p D n).range ≤ (P.inertia G).map q) →
          ∀ (ι : Type) [Fintype ι] (P : ι → Ideal (integralClosure ℤ Ω)),
          (∀ i, (P i).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ P i ∧
            ((P i).inertia G).map π ≠ ⊥) →
          (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (p : integralClosure ℤ Ω) ∈ Q →
            (Q.inertia G).map π ≠ ⊥ → ∃ i, ∃ g : G, Q = g • P i) →
          let E := axisField q n
          let L := axisField q (n + 1)
          let w := ∑ i, ((MulAction.stabilizer G (P i)).map q).index *
            (Module.finrank (PadicInt p) (latticeImage π ((P i).inertia G)) - 1)
          ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
            letI : NumberField E := NumberField.of_module_finite K E
            letI : NumberField L := NumberField.of_module_finite K L
            letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
            ∃! f : PrimaryClasses p L →* PrimaryClasses p E,
              let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
              IsPrimaryNorm f ∧ Function.Surjective f ∧
              (NumberField.classNumber E).factorization p + t ≤
                (NumberField.classNumber L).factorization p ∧
              ((p - 1) * p ^ n ≤ t ∨
                ((∀ Q ∈ Module.support R X, Q.asIdeal.height ≤ 1 → (p : R) ∉ Q.asIdeal) ∧
                p ^ (m + 1) + (d + 1) ≤ t + (d + 1).choose 2 + w)))

end B0193.Statements

namespace B0193

open scoped MvPowerSeries.WithPiTopology Pointwise

def HasGrowthGap {p d : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p))
    (useRank : Bool) : Prop :=
  let G := Ω ≃ₐ[K] Ω
  ∃ (m n : ℕ) (q : G →* Multiplicative (PadicInt p) × Multiplicative (ZMod (p ^ (m + 1)))),
    let D := Multiplicative (ZMod (p ^ (m + 1)))
    letI : TopologicalSpace D := ⊥
    Continuous q ∧ Function.Surjective q ∧ π.ker ≤ q.ker ∧
    (∀ P : Ideal (integralClosure ℤ Ω), P.IsMaximal → (P.inertia G).map π ≠ ⊥ →
      (axisHom p D n).range ≤ (P.inertia G).map q) ∧
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Ideal (integralClosure ℤ Ω)),
      (∀ i, (P i).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ P i ∧
        ((P i).inertia G).map π ≠ ⊥) ∧
      (∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal → (p : integralClosure ℤ Ω) ∈ Q →
        (Q.inertia G).map π ≠ ⊥ → ∃ i, ∃ g : G, Q = g • P i) ∧
      let E := axisField q n
      let L := axisField q (n + 1)
      let w := ∑ i, ((MulAction.stabilizer G (P i)).map q).index *
        (Module.finrank (PadicInt p) (latticeImage π ((P i).inertia G)) - 1)
      ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
        letI : NumberField E := NumberField.of_module_finite K E
        letI : NumberField L := NumberField.of_module_finite K L
        letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
        ∃ f : PrimaryClasses p L →* PrimaryClasses p E, IsPrimaryNorm f ∧
          let r := if useRank then quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
            else (NumberField.classNumber L).factorization p -
              (NumberField.classNumber E).factorization p
          r < (p - 1) * p ^ n ∧ r + (d + 1).choose 2 + w < p ^ (m + 1) + (d + 1)

namespace Statements

def NumericalCriterion : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p)),
    Continuous π → Function.Surjective π →
    let G := Ω ≃ₐ[K] Ω
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let R := Series p (d + 2)
    ∃ ν : Module (PadicInt p) X, letI := ν
      ∃ μ : Module R X, letI := μ
        ContinuousSMul (PadicInt p) X ∧ ContinuousSMul R X ∧
        (∀ a : PadicInt p, ∀ x : X, (MvPowerSeries.C a : R) • x = a • x) ∧
        (∀ (i : Fin (d + 2)) (g : G), π g = .ofAdd (Pi.single i 1) →
          ∀ x : π.ker, ((1 : R) + MvPowerSeries.X i) • j x = j (MulAut.conjNormal g x)) ∧
        Module.Finite R X ∧ ∀ useRank : Bool, PseudoNull R X ↔ HasGrowthGap π useRank

end Statements

end B0193

namespace B0193.Statements

open scoped MvPowerSeries.WithPiTopology

/-- R0522 Integral criterion for pseudo-nullity: let K be a number field and p a prime. In a
  ℤₚ × D-extension of K with D finite abelian write Aᵢ for the ordinary p-class group of the field
  fixed by Cᵢ = pⁱℤₚ × 1. Suppose some finite prime ramifies and Cₙ lies in the inertia group of
  each ramified finite prime, n ≥ 0. For σ ∈ ℤₚ × D and r ≥ 0 set T = ∑_{0≤j<r} σʲ, Bᵢ = Aᵢ/TAᵢ and
  Z = Y/TY for the ordinary unramified Iwasawa module Y. Z is finite iff |Bᵢ| = |Bᵢ₊₁| for some
  i ≥ n, each such equality gives |Bⱼ| = |Z| for all j ≥ i, and if Z is infinite then |Bᵢ₊₁| ≥ p|Bᵢ|
  for all i ≥ n. For a Galois extension of K with group Γ identified with ℤₚᵈ, d ≥ 1, the ordinary
  unramified Iwasawa module X is finitely generated over ℤₚ[[Γ]]. For d = 1 some layer has all
  ramified primes totally ramified above it, and pseudo-nullity of X, finiteness of X, boundedness
  of |Aᵢ| and |Aᵢ| = |Aᵢ₊₁| at one such layer i are equivalent. Such an equality gives |Aⱼ| = |X|
  for all j ≥ i, and unless X is pseudo-null |Aᵢ₊₁| ≥ p|Aᵢ| at every such layer i. For d ≥ 2 take
  q : Γ ↠ ℤₚ × ⟨h⟩ with |h| = pᵐ, m ≥ 1, and n ≥ 0 with q(Iᵥ) ⊇ Cₙ for each v ramified in the
  original extension and h^(p^(m−1)) ∈ q(Dᵥ) whenever Iᵥ meets ker q nontrivially. In the quotient
  tower put Bᵢ = Aᵢ/Φ_{pᵐ}(h)Aᵢ. X is pseudo-null iff some such q,m,n give |Bᵢ| = |Bᵢ₊₁| for some
  i ≥ n, equivalently iff for some basis congruent to the standard basis modulo p and some b ≥ 0 the
  first two coordinates with the second reduced modulo pᵐ pass this test for all sufficiently large
  m and all n ≥ m+b. Otherwise for every such q,m,n, Y/Φ_{pᵐ}(h)Y is infinite and |Bᵢ₊₁| ≥ p|Bᵢ| for
  all i ≥ n. -/
def IntegralClassCriterion : Prop :=
  IntegralCriterion ∧ IntegralGrowth ∧ ClassTraceOrders ∧ OneVariable

/-- R0523 Numerical criteria for pseudo-nullity: for a Galois extension of a number field K with
  group Γ identified with ℤₚᵈ, p prime and d ≥ 2, the ordinary unramified Iwasawa module X is
  finitely generated over ℤₚ[[Γ]]. Take q : Γ ↠ ℤₚ × ℤ/pᵐℤ, m ≥ 1, and n ≥ 0 with
  q(Iᵥ) ⊇ Cₙ = pⁿℤₚ × 0 for each v ramified in the original extension. Between the fields fixed by
  Cₙ and Cₙ₊₁ let g be the increase in the p-valuation of the class number and t the p-rank of the
  kernel of the ordinary p-class norm. Put a = d−1 and R = pᵐ+a−binom(a,2)−∑ᵥ
  [im q : q(Dᵥ)](rank Iᵥ−1) over a list of all ramified primes, repetitions allowed. X is
  pseudo-null iff some such choice gives g < min((p−1)pⁿ,R), equivalently iff some such choice gives
  t below this bound. Otherwise every such norm is onto and g ≥ t ≥ min((p−1)pⁿ,R), with t ≥ (p−1)pⁿ
  if a prime of height ≤ 1 in Supp X contains p. For pseudo-null X there are a basis congruent to
  the standard basis modulo p and b,B ≥ 0 such that for every m ≥ 0, writing Q for the first two
  coordinates and q for Q with its second coordinate reduced modulo pᵐ, [im Q : Q(Dᵥ)] is finite and
  divisible by [im q : q(Dᵥ)] whenever rank Iᵥ ≥ 2. For all n ≥ m+b the inertia condition holds, the
  norm is onto with kernel killed by p and g = t ≤ B nonincreasing in n. -/
def ClassNumberCriterion : Prop :=
  NumericalCriterion ∧ LowerClassGrowth ∧ UniformClassGrowth

/-- R0524 Small norm kernels and class number growth: for a prime p and a ℤₚ × D-extension of a
  number field with D finite abelian put Cᵢ = pⁱℤₚ × 1. Suppose some finite prime ramifies and Cₙ
  lies in the inertia group of every ramified finite prime, n ≥ 0. Write Y for the ordinary
  unramified Iwasawa module, Jᵢ for the kernel of restriction from Y to the ordinary unramified
  abelian pro-p quotient at the field fixed by Cᵢ and Aᵢ for its ordinary p-class group. The norm
  Aₙ₊₁ → Aₙ is onto, and its kernel has p-rank t < (p−1)pⁿ iff the p-valuation of the class number
  increases by less than (p−1)pⁿ. In this case the kernel is isomorphic to Jₙ/pJₙ, Y is finitely
  generated over ℤₚ of rank ≤ t and for every i ≥ n, Jᵢ₊₁ = pJᵢ, the adjacent norm is onto with
  kernel killed by p and the increase in the p-valuation of the class number equals its kernel
  p-rank and is nonincreasing. -/
def SmallNormKernels : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [NumberField K] [IsAlgClosure K Ω] (D : Type) [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D), Continuous q →
    Function.Surjective q → (∃ w ∈ finiteInertia K Ω, q w ≠ 1) →
    ∀ n : ℕ, axisRamification q n →
    let Y := unramifiedModule K Ω p q.ker
    let E := axisField q n
    let L := axisField q (n + 1)
    let J := fun i => layerKernel p q.ker (axisSubgroup q i)
    ∃ (h : E ≤ L) (_ : FiniteDimensional K E) (_ : FiniteDimensional K L),
      letI : NumberField E := NumberField.of_module_finite K E
      letI : NumberField L := NumberField.of_module_finite K L
      letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ∃! f : PrimaryClasses p L →* PrimaryClasses p E,
        let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
        IsPrimaryNorm f ∧ Function.Surjective f ∧ (t < (p - 1) * p ^ n ↔
          (NumberField.classNumber L).factorization p -
            (NumberField.classNumber E).factorization p < (p - 1) * p ^ n) ∧
        (t < (p - 1) * p ^ n →
          Nonempty ((J n ⧸ multiples p ℤ (J n)) ≃+ Additive f.ker) ∧
          (NumberField.classNumber E).factorization p + t =
            (NumberField.classNumber L).factorization p ∧
          (∀ [Module (PadicInt p) Y] [ContinuousSMul (PadicInt p) Y],
            Module.Finite (PadicInt p) Y ∧ Module.finrank (PadicInt p) Y ≤ t) ∧
          ∃ dim : ∀ i, FiniteDimensional K (axisField q i),
            let A := axisClassOrder q dim
            ∀ i ≥ n, (∀ y, y ∈ J (i + 1) ↔ ∃ x ∈ J i, p • x = y) ∧
              ElementaryAxisNorm q i t ∧ A (i + 2) * A i ≤ A (i + 1) * A (i + 1))

end B0193.Statements
