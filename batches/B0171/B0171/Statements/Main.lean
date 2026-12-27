module

public import B0096.Statements.Main
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Module.Projective
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace B0171

open B0096

open Filter TensorProduct

section Groups

variable (G : Type) [Group G]

def IsTorsionFree : Prop :=
  ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1

def LocallyIndicable : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ → ∃ α : H →* Multiplicative ℤ, Function.Surjective α

end Groups

section GroupAlgebra

variable (F : Type) [DivisionRing F] {G : Type} [Group G]

def supportedIn (N : Subgroup G) : Set (MonoidAlgebra F G) :=
  {x | (x.coeff.support : Set G) ⊆ N}

variable (G) in
noncomputable def groupAugmentation : MonoidAlgebra F G →+* F :=
  MonoidAlgebra.liftNCRingHom (RingHom.id F) 1 (fun _ _ => Commute.one_right _)

noncomputable def subgroupInclusion (H : Subgroup G) : MonoidAlgebra F H →+* MonoidAlgebra F G :=
  MonoidAlgebra.mapDomainRingHom F H.subtype

variable {F}

def divisionClosure {D : Type} [DivisionRing D] (ι : MonoidAlgebra F G →+* D) (N : Subgroup G) :
    Subfield D :=
  Subfield.closure (ι '' supportedIn F N)

structure IsHughesFree {D : Type} [DivisionRing D] (ι : MonoidAlgebra F G →+* D) : Prop where
  injective : Function.Injective ι
  epic : Subfield.closure (Set.range ι) = ⊤
  independent : ∀ H N : Subgroup G, H.FG → H ≠ ⊥ → N ≤ H →
    (∃ α : H →* Multiplicative ℤ, Function.Surjective α ∧ α.ker = N.subgroupOf H) →
    ∀ (n : ℕ) (h : Fin n → G), (∀ i, h i ∈ H) → (∀ i j, (h i)⁻¹ * h j ∈ N → i = j) →
    ∀ c : Fin n → D, (∀ i, c i ∈ divisionClosure ι N) →
      ∑ i, c i * ι (MonoidAlgebra.of F G (h i)) = 0 → ∀ i, c i = 0

end GroupAlgebra

section Resolutions

def TrivialModule (F _G : Type) : Type := F

instance (F G : Type) [DivisionRing F] : AddCommGroup (TrivialModule F G) :=
  inferInstanceAs (AddCommGroup F)

noncomputable instance (F G : Type) [DivisionRing F] [Group G] :
    Module (MonoidAlgebra F G) (TrivialModule F G) :=
  Module.compHom F (groupAugmentation F G)

structure TrivialModuleResolution (F G : Type) [DivisionRing F] [Group G] where
  P : ℕ → Type
  [addCommGroup : ∀ i, AddCommGroup (P i)]
  [module : ∀ i, Module (MonoidAlgebra F G) (P i)]
  projective : ∀ i, Module.Projective (MonoidAlgebra F G) (P i)
  d : ∀ i, P (i + 1) →ₗ[MonoidAlgebra F G] P i
  ε : P 0 →ₗ[MonoidAlgebra F G] TrivialModule F G
  surjective_ε : Function.Surjective ε
  range_d_zero : LinearMap.range (d 0) = LinearMap.ker ε
  range_d_succ : ∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)

attribute [instance] TrivialModuleResolution.addCommGroup TrivialModuleResolution.module

section Balanced

variable {S R K : Type} [Ring S] [Ring R] [DivisionRing K] (ψ : S →+* R) (φ : S →+* K)
  (M : Type) [AddCommGroup M] [Module R M]

def balancingRelations : Submodule K (K ⊗[ℤ] M) :=
  Submodule.span K {x | ∃ (k : K) (s : S) (m : M), x = (k * φ s) ⊗ₜ m - k ⊗ₜ (ψ s • m)}

variable {M} {N : Type} [AddCommGroup N] [Module R N]

def tensorMap (f : M →ₗ[R] N) : K ⊗[ℤ] M →ₗ[K] K ⊗[ℤ] N :=
  TensorProduct.AlgebraTensorModule.lTensor K K f.toAddMonoidHom.toIntLinearMap

end Balanced

namespace TrivialModuleResolution

variable {F G : Type} [DivisionRing F] [Group G] (R : TrivialModuleResolution F G)
  {S K : Type} [Ring S] [DivisionRing K] (ψ : S →+* MonoidAlgebra F G) (φ : S →+* K)

noncomputable def betti : ℕ → ℕ
  | 0 => Module.finrank K (K ⊗[ℤ] R.P 0 ⧸
      (LinearMap.range (tensorMap (R.d 0)) ⊔ balancingRelations ψ φ (R.P 0)))
  | m + 1 =>
    Module.finrank K (LinearMap.ker ((balancingRelations ψ φ (R.P m)).mkQ ∘ₗ tensorMap (R.d m)) ⧸
      (LinearMap.range (tensorMap (R.d (m + 1))) ⊔ balancingRelations ψ φ (R.P (m + 1))).comap
        (LinearMap.ker ((balancingRelations ψ φ (R.P m)).mkQ ∘ₗ tensorMap (R.d m))).subtype)

end TrivialModuleResolution

end Resolutions

def HughesFreeApproximation (F G : Type) [DivisionRing F] [Group G] (n : ℕ) : Prop :=
  IsTorsionFree G → LocallyIndicable G → Group.ResiduallyFinite G →
    ∀ (D : Type) [DivisionRing D] (ι : MonoidAlgebra F G →+* D), IsHughesFree ι →
    ∀ R : TrivialModuleResolution F G, (∀ i ≤ n + 1, Module.Finite (MonoidAlgebra F G) (R.P i)) →
    ∀ c : ℕ → Subgroup G, IsResidualChain c → ∀ m ≤ n,
      limsup (fun j => (R.betti (subgroupInclusion F (c j)) (groupAugmentation F (c j)) m : ℝ) /
        (c j).index) atTop = R.betti (RingHom.id _) ι m

namespace Statements

/-- R0431 Compact special groups can violate the approximation conjecture cited under R0224: for
  every prime p there is a connected compact nonpositively curved A-special 5-dimensional cube
  complex with fundamental group G such that for every integer n ≥ 3, G is torsion-free, locally
  indicable and residually finite and there are a Hughes-free embedding of F_p[G] into a division
  ring D, a projective resolution witnessing that G is of type FP_{n+1}(F_p), a descending chain
  (G_j) of finite-index normal subgroups of G with trivial intersection and m ∈ {0, …, n} such that
  limsup_j (dim_{F_p} H_m(G_j; F_p)/[G : G_j]) ≠ dim_D H_m(G; D) -/
def HughesFreeApproximationFails : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧ X.IsCompact ∧
    X.IsConnected ∧ X.HasDimension 5 ∧ ∃ (G : Type) (_ : Group G),
      Nonempty (G ≃* X.FundamentalGroup v) ∧ ∀ n, 3 ≤ n → ¬ HughesFreeApproximation (ZMod p) G n

end Statements

end B0171
