module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Algebra

open Finset

abbrev SpaceP (p : ℕ) [Fact p.Prime] (n : ℕ) := Fin n → ℚ_[p]

def unitBall (p : ℕ) [Fact p.Prime] (n : ℕ) : AddSubgroup (SpaceP p n) :=
  AddSubgroup.pi Set.univ fun _ => (PadicInt.subring p).toAddSubgroup

def IsZStableLattice {p : ℕ} [Fact p.Prime] {n : ℕ} (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) : Prop :=
  (∃ e : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n,
    T = (unitBall p n).map e.toLinearMap.toAddMonoidHom) ∧ ∀ x ∈ T, Z x ∈ T

def lamInv {p : ℕ} [Fact p.Prime] {n : ℕ} (Z : Module.End ℚ_[p] (SpaceP p n)) :
    Module.End ℚ_[p] (SpaceP p n) :=
  Ring.inverse (Z - 1)

def lamPowSet {p : ℕ} [Fact p.Prime] {n : ℕ} (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (k : ℕ) : AddSubgroup (SpaceP p n) :=
  T.map ((Z - 1) ^ k).toAddMonoidHom

def lamPow {p : ℕ} [Fact p.Prime] {n : ℕ} (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (k : ℕ) : AddSubgroup T :=
  (lamPowSet Z T k).addSubgroupOf T

abbrev ResidueSpace {p : ℕ} [Fact p.Prime] {n : ℕ} (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) : Type :=
  T ⧸ lamPow Z T 1

def toResidue {p : ℕ} [Fact p.Prime] {n : ℕ} (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (x : SpaceP p n) : ResidueSpace Z T := by
  classical
  exact if h : x ∈ T then QuotientAddGroup.mk ⟨x, h⟩ else 0

def residueOp {p : ℕ} [Fact p.Prime] {n : ℕ} (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (A : Module.End ℚ_[p] (SpaceP p n)) :
    ResidueSpace Z T → ResidueSpace Z T :=
  fun v => toResidue Z T (A (Quotient.out v : T))

abbrev QpModZp (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup

def levelPairing {p : ℕ} [Fact p.Prime] {n : ℕ} (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (j : ℕ) (x y : SpaceP p n) : QpModZp p :=
  QuotientAddGroup.mk (β ((lamInv Z ^ j) x) y)

def residuePairing {p : ℕ} [Fact p.Prime] {n : ℕ} (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (T : AddSubgroup (SpaceP p n))
    (x y : ResidueSpace Z T) : QpModZp p :=
  levelPairing β Z 1 (Quotient.out x : T) (Quotient.out y : T)

abbrev Cube (S : Type) := S → Bool

def cornerSet {S : Type} [Fintype S] (ε : Cube S) : Finset S :=
  univ.filter fun s => ε s = true

def mobius {S M : Type} [Fintype S] [DecidableEq S] [AddCommGroup M] (X : Cube S → M)
    (J : Finset S) : M :=
  ∑ ε ∈ univ.filter (fun ε : Cube S => cornerSet ε ⊆ J),
    ((-1 : ℤ) ^ (J.card - (cornerSet ε).card)) • X ε

def top {S M : Type} [Fintype S] [DecidableEq S] [AddCommGroup M] (X : Cube S → M) : M :=
  mobius X univ

def NormalisedB {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (Z : Module.End ℚ_[p] (SpaceP p n)) (T : AddSubgroup (SpaceP p n))
    (X : Cube S → SpaceP p n) : Prop :=
  ∀ J : Finset S, mobius X J ∈ lamPowSet Z T J.card

def HighB {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type}
    (Z : Module.End ℚ_[p] (SpaceP p n)) (T : AddSubgroup (SpaceP p n)) (m : ℕ)
    (X : Cube S → SpaceP p n) : Prop :=
  ∀ ε, X ε ∈ lamPowSet Z T (m - 1)

def residueB {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (Z : Module.End ℚ_[p] (SpaceP p n)) (T : AddSubgroup (SpaceP p n))
    (X : Cube S → SpaceP p n) : Finset S → ResidueSpace Z T :=
  fun J => toResidue Z T ((lamInv Z ^ J.card) (mobius X J))

def highPart {S M : Type} [Zero M] (d : ℕ) (F : Finset S → M) : Finset S → M := by
  classical
  exact fun J => if d ≤ J.card then F J else 0

def sqPair {S M A : Type} [Fintype S] [DecidableEq S] [AddCommGroup A] (b : M → M → A)
    (X Y : Finset S → M) : A :=
  ∑ J : Finset S, ((-1 : ℤ) ^ (univ \ J).card) • b (X J) (Y (univ \ J))

def betaS {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)) (Z : Module.End ℚ_[p] (SpaceP p n))
    (T : AddSubgroup (SpaceP p n)) (F G : Finset S → ResidueSpace Z T) : QpModZp p :=
  sqPair (residuePairing β Z T) F G

def topPairing {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)) (Z : Module.End ℚ_[p] (SpaceP p n))
    (m : ℕ) (X Y : Cube S → SpaceP p n) : QpModZp p :=
  ∑ ε : Cube S, ((-1 : ℤ) ^ (Fintype.card S - (cornerSet ε).card)) •
    levelPairing β Z (m + 1) (X ε) (Y ε)

def cubeOperator {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type} [Fintype S]
    (Z : Module.End ℚ_[p] (SpaceP p n)) (A : Module.End ℚ_[p] (SpaceP p n))
    (w : S → Polynomial ℤ) (ε : Cube S) : Module.End ℚ_[p] (SpaceP p n) :=
  A * Polynomial.aeval Z (∏ s ∈ cornerSet ε, (1 + (Polynomial.X - 1) * w s))

abbrev SquareZero (t : ℕ) (M : Type) : Type := Finset (Fin t) → M

def sqMul {S R : Type} [DecidableEq S] [CommRing R] (f g : Finset S → R) : Finset S → R :=
  fun T => ∑ J ∈ T.powerset, f J * g (T \ J)

def sqSmul {S R M : Type} [DecidableEq S] [CommRing R] [AddCommGroup M] [Module R M]
    (f : Finset S → R) (X : Finset S → M) : Finset S → M :=
  fun T => ∑ J ∈ T.powerset, f J • X (T \ J)

def sqBar {S M : Type} [AddCommGroup M] (X : Finset S → M) : Finset S → M :=
  fun T => ((-1 : ℤ) ^ T.card) • X T

def sqTop {S M : Type} [Fintype S] (X : Finset S → M) : M := X univ

def sqAct {S R M : Type} [DecidableEq S] [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : M → M) (η : S → R) (X : Finset S → M) : Finset S → M :=
  fun T => ∑ J ∈ T.powerset, (∏ i ∈ J, η i) • ρ (X (T \ J))

def sqActLinear {S R M : Type} [DecidableEq S] [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : M →ₗ[R] M) (η : S → R) : (Finset S → M) →ₗ[R] (Finset S → M) where
  toFun := sqAct ρ η
  map_add' X Y := by
    funext T
    simp only [sqAct, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r X := by
    funext T
    simp only [sqAct, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

def betaR {S R M : Type} [Fintype S] [DecidableEq S] [CommRing R] [AddCommGroup M]
    [Module R M] (b : M →ₗ[R] M →ₗ[R] R) (X Y : Finset S → M) : R :=
  sqPair (fun x y => b x y) X Y

def restrictedPair {S R M : Type} [DecidableEq S] [CommRing R] [AddCommGroup M] [Module R M]
    (b : M →ₗ[R] M →ₗ[R] R) (P : Finset S) :
    (Finset S → M) →ₗ[R] (Finset S → M) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun X Y => ∑ J ∈ P.powerset, (-1 : R) ^ (P \ J).card * b (X J) (Y (P \ J)))
    (fun X X' Y => by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r X Y => by
      simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun X Y Y' => by
      simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib])
    (fun r X Y => by
      simp only [Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

def faceComponent {S M : Type} [DecidableEq S] (X : Finset S → M) (K : Finset S) :
    Finset S → M :=
  fun J => X (J ∪ K)

def xiAction {R M : Type} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
    (β : M →ₗ[R] M →ₗ[R] R) (ρ : M →ₗ[R] M) (κ : R) (f : M) (X : R × M × R) : R × M × R :=
  (κ * X.1 - β f (ρ X.2.1) - ⅟2 * X.2.2 * β f f, ρ X.2.1 + X.2.2 • f, X.2.2)

def xiForm {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (β : M →ₗ[R] M →ₗ[R] R) (X Y : R × M × R) : R :=
  X.1 * Y.2.2 + Y.1 * X.2.2 + β X.2.1 Y.2.1

structure CochainDatum (R M : Type) where
  f : M
  Y : M
  Z : M
  α : R
  u : R
  v : R

def merge {R M : Type} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
    (β : M →ₗ[R] M →ₗ[R] R) (d₀ d₁ : CochainDatum R M) : CochainDatum R M where
  f := d₀.f + d₁.f
  Y := d₀.Y + d₁.Y + d₀.u • d₁.f
  Z := d₀.Z + d₁.Z + d₀.v • d₁.f
  α := d₀.α + d₁.α - β d₀.f (d₁.Y - d₁.u • d₁.f) + ⅟2 * d₁.u * β d₀.f d₀.f
  u := d₀.u + d₁.u
  v := d₀.v + d₁.v

def H₀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (β : M →ₗ[R] M →ₗ[R] R) (d₀ d₁ : CochainDatum R M) : R :=
  -β d₀.Z d₁.Y - 2 * d₀.α * d₁.v - β d₀.Y d₀.f * d₁.v - β d₀.Y d₁.f * (d₀.v + d₁.v)
    + β d₁.Y d₀.f * (d₀.v + d₁.v) - β d₀.Z d₁.f * d₀.u + β d₀.f d₀.f * d₀.u * d₁.v
    + β d₀.f d₁.f * d₀.u * (d₀.v + d₁.v)

def localTerm {G R V S : Type} [Mul G] [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype S] [DecidableEq S] (b : V →ₗ[R] V →ₗ[R] R) (A B : S) (c₁ : R)
    (C : G → Finset S → V) (yl zl : G → V) (η : G → S → R) (α : G → R) (g h : G) : R :=
  let P := univ \ {A, B}
  let β := restrictedPair b P
  let ηP : S → R := fun s => if s ∈ P then η g s else 0
  let J : Finset S → V := Pi.single (univ \ {B}) (C g (univ \ {B}) - yl g) +
    Pi.single (univ \ {A}) (C g (univ \ {A}) - zl g)
  let d₀ : CochainDatum R (Finset S → V) :=
    ⟨C g, faceComponent (C g) {A}, faceComponent (C g) {B}, α g, η g A, η g B⟩
  let d₁ : CochainDatum R (Finset S → V) :=
    ⟨sqAct id ηP (C h), sqAct id ηP (faceComponent (C h) {A}),
      sqAct id ηP (faceComponent (C h) {B}), α h, η h A, η h B⟩
  c₁ * sqPair (fun x y => b x y) J (sqAct id (η g) (C h)) -
    c₁ * (H₀ β d₀ d₁ + β (faceComponent (C g) {A, B}) (sqAct id ηP (C h)))

def IsCocycleFor {G M : Type} [Mul G] [Add M] (act : G → M → M) (z : G → M) : Prop :=
  ∀ g h, z (g * h) = z g + act g (z h)

def IsLevelTwoCocycle {G R M : Type} [Mul G] [CommRing R] [AddCommGroup M] [Module R M]
    (ρ ρ₁ : G → M →ₗ[R] M) (χ : G → R) (v y : G → M) : Prop :=
  ∀ g h, v (g * h) = v g + ρ g (v h) ∧
    y (g * h) = y g + ρ g (y h) + ρ₁ g (v h) + χ g • ρ g (v h)

def affineAction {G R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : G → M →ₗ[R] M) (v : G → M) (g : G) (x : M × R) : M × R :=
  (ρ g x.1 - x.2 • v g, x.2)

def HasTameCoordinatesP (p : ℕ) {G : Type} [Group G] [TopologicalSpace G] (φ τ : G) : Prop :=
  DenseRange (fun ab : ℕ × ℕ => τ ^ ab.1 * φ ^ ab.2) ∧
  ∀ U : Subgroup G, IsOpen (U : Set G) →
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ τ ^ m ∈ U ∧ φ ^ k ∈ U ∧
      ∃ i j : G → ℕ, IsLocallyConstant i ∧ IsLocallyConstant j ∧
        ∀ a b : ℕ, i (τ ^ a * φ ^ b) = a % (p * m) ∧ j (τ ^ a * φ ^ b) = b % (p * k)

def matchingForm {k I Γ M D : Type} [Field k] [Group Γ] [AddCommGroup M] [Module k M]
    (m : I → M) (ρ : Γ → M → M) (κ : Γ → k) (γ : I → k) (φ : I → D → M →ₗ[k] k)
    (a : I → D) (i j : I) (g : Γ) : k :=
  γ i * φ j (a j) (ρ g (m i)) + γ j * κ g * φ i (a i) (ρ g⁻¹ (m j))

def orbitSpan {k I Γ M : Type} [Field k] [AddCommGroup M] [Module k M] (m : I → M)
    (ρ : Γ → M → M) (S : Finset I) : Submodule k M :=
  Submodule.span k {v | ∃ i ∈ S, ∃ g, ρ g (m i) = v}

def upperBoundR (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in Filter.atTop, f X ≤ c + ε

def eventCount {Ω : ℝ → Type} [∀ X, Fintype (Ω X)] (P : ∀ X, Ω X → Prop) (X : ℝ) : ℝ := by
  classical
  exact ((univ.filter (P X)).card : ℝ)

def indicatorR (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

end B0199.Moment.Algebra
