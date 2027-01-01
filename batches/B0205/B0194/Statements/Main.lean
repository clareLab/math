module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u v

abbrev Mat (R : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) R

section Blocks

variable {R : Type*} [Zero R]

def directSum {m n s t : ℕ} (A : Mat R m n) (B : Mat R s t) : Mat R (m + s) (n + t) :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

def upperTriangular {m n s t : ℕ} (A : Mat R m n) (C : Mat R m t) (B : Mat R s t) :
    Mat R (m + s) (n + t) :=
  (Matrix.fromBlocks A C 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

end Blocks

structure SylvesterRank (R : Type u) [Ring R] where
  rank : ∀ {m n : ℕ}, Mat R m n → ℝ
  rank_nonneg : ∀ {m n : ℕ} (A : Mat R m n), 0 ≤ rank A
  rank_zero : ∀ m n : ℕ, rank (0 : Mat R m n) = 0
  rank_one : rank (1 : Mat R 1 1) = 1
  rank_mul_le_left : ∀ {l m n : ℕ} (A : Mat R l m) (B : Mat R m n), rank (A * B) ≤ rank A
  rank_mul_le_right : ∀ {l m n : ℕ} (A : Mat R l m) (B : Mat R m n), rank (A * B) ≤ rank B
  rank_directSum : ∀ {m n s t : ℕ} (A : Mat R m n) (B : Mat R s t),
    rank (directSum A B) = rank A + rank B
  le_rank_upperTriangular : ∀ {m n s t : ℕ} (A : Mat R m n) (C : Mat R m t) (B : Mat R s t),
    rank A + rank B ≤ rank (upperTriangular A C B)

def IsMaximalRank {R : Type u} [Ring R] (f : (m n : ℕ) → Mat R m n → ℝ) : Prop :=
  ∀ s : SylvesterRank R, (∀ (m n : ℕ) (A : Mat R m n), f m n A ≤ s.rank A) →
    ∀ (m n : ℕ) (A : Mat R m n), s.rank A = f m n A

abbrev L2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

section VonNeumannRank

variable {G : Type*} [Group G] {ι κ : Type*}

def convolve [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) (x : κ × G → ℂ) : ι × G → ℂ :=
  fun p => ∑ j, (A p.1 j).coeff.sum fun h c => c * x (j, h⁻¹ * p.2)

theorem convolve_add [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) (x y : κ × G → ℂ) :
    convolve A (x + y) = convolve A x + convolve A y := by
  funext p
  simp only [convolve, Pi.add_apply, mul_add, Finsupp.sum_add, Finset.sum_add_distrib]

theorem convolve_smul [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) (c : ℂ)
    (x : κ × G → ℂ) : convolve A (c • x) = c • convolve A x := by
  funext p
  simp only [convolve, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finsupp.mul_sum,
    mul_left_comm]

theorem convolve_zero [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    convolve A 0 = 0 := by
  funext p
  simp [convolve]

def opRange [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) : Submodule ℂ (L2 (ι × G)) where
  carrier := {v | ∃ x : L2 (κ × G), ⇑v = convolve A ⇑x}
  add_mem' := by
    rintro v w ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [lp.coeFn_add, lp.coeFn_add, hx, hy, convolve_add]⟩
  zero_mem' := ⟨0, by rw [lp.coeFn_zero, lp.coeFn_zero, convolve_zero]⟩
  smul_mem' := by
    rintro c v ⟨x, hx⟩
    exact ⟨c • x, by rw [lp.coeFn_smul, lp.coeFn_smul, hx, convolve_smul]⟩

open scoped Classical in
noncomputable def vnRank [Fintype ι] [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) : ℝ :=
  ∑ i : ι, ‖(opRange A).topologicalClosure.starProjection (lp.single 2 (i, (1 : G)) 1)‖ ^ 2

omit [Group G] in
theorem memℓp_component (i : ι) (v : L2 (ι × G)) :
    Memℓp (fun y : G => (v : ι × G → ℂ) (i, y)) 2 := by
  have h := lp.memℓp v
  rw [memℓp_gen_iff (by norm_num)] at h ⊢
  have hi : Function.Injective fun y : G => (i, y) := fun a b hab => (Prod.ext_iff.1 hab).2
  exact h.comp_injective hi

def component (i : ι) (v : L2 (ι × G)) : L2 G :=
  ⟨fun y => (v : ι × G → ℂ) (i, y), memℓp_component i v⟩

variable (G) in
def conjInvariant : Submodule ℂ (L2 G) where
  carrier := {v | ∀ g y : G, (v : G → ℂ) (g * y * g⁻¹) = (v : G → ℂ) y}
  add_mem' := by
    intro v w hv hw g y
    simp only [lp.coeFn_add, Pi.add_apply, hv g y, hw g y]
  zero_mem' := by
    intro g y
    simp only [lp.coeFn_zero, Pi.zero_apply]
  smul_mem' := by
    intro c v hv g y
    simp only [lp.coeFn_smul, Pi.smul_apply, hv g y]

noncomputable def centerTrace (x : L2 G) : L2 G :=
  (conjInvariant G).topologicalClosure.starProjection x

open scoped Classical in
noncomputable def vectorOf (p : MonoidAlgebra ℂ G) : L2 G :=
  p.coeff.sum fun g c => c • lp.single 2 g (1 : ℂ)

end VonNeumannRank

def toComplex (k : Subfield ℂ) {G : Type*} [Group G] (x : MonoidAlgebra k G) :
    MonoidAlgebra ℂ G :=
  MonoidAlgebra.map k.subtype.toAddMonoidHom x

noncomputable def tau (k : Subfield ℂ) {G : Type*} [Group G] {m n : ℕ}
    (A : Mat (MonoidAlgebra k G) m n) : ℝ :=
  vnRank (A.map (toComplex k))

noncomputable def rankGroup (k : Subfield ℂ) (G : Type*) [Group G] : AddSubgroup ℝ :=
  AddSubgroup.closure {x | ∃ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), tau k A = x}

def IntegralRanks (G : Type*) [Group G] : Prop :=
  ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), ∃ z : ℤ, vnRank A = z

def IsTorsionFree (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g → g = 1

def IsLcmFiniteSubgroupOrders (G : Type*) [Group G] (d : ℕ) : Prop :=
  0 < d ∧ (∀ H : Subgroup G, Finite H → Nat.card H ∣ d) ∧
    ∀ e : ℕ, (∀ H : Subgroup G, Finite H → Nat.card H ∣ e) → d ∣ e

open scoped Classical in
def CenterValuedAtiyah (k : Subfield ℂ) (G : Type*) [Group G] : Prop :=
  ∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n),
    (m : ℂ) • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) -
      ∑ i : Fin m, centerTrace (component i
        ((opRange (A.map (toComplex k))).topologicalClosure.starProjection
          (lp.single 2 (i, (1 : G)) 1))) ∈
      AddSubgroup.closure {v | ∃ (F : Subgroup G) (p : MonoidAlgebra k G), Finite F ∧
        (∀ g ∈ p.coeff.support, g ∈ F) ∧ p * p = p ∧
        (∀ g : G, ((p.coeff g⁻¹ : k) : ℂ) = star ((p.coeff g : k) : ℂ)) ∧
        v = centerTrace (vectorOf (toComplex k p))}

def IsConjugationStable (k : Subfield ℂ) : Prop :=
  ∀ x ∈ k, star x ∈ k

def LocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊥ → H.FG → ∃ f : H →* Multiplicative ℤ, Function.Surjective f

def VirtuallyLocallyIndicable (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ LocallyIndicable H

open scoped Classical in
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∀ (S : Finset G) (η : ℝ), 0 < η → ∃ P : Finset G, P.Nonempty ∧
    ∀ s ∈ S, ((symmDiff (P.image (s * ·)) P).card : ℝ) ≤ η * P.card

open scoped Classical in
def IsCoamenable {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ (S : Finset G) (η : ℝ), 0 < η → ∃ P : Finset (G ⧸ H), P.Nonempty ∧
    ∀ s ∈ S, ((symmDiff (P.image (s • ·)) P).card : ℝ) ≤ η * P.card

def IsSeparableSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  H = ⨅ (K : Subgroup G) (_ : H ≤ K ∧ K.FiniteIndex), K

structure TreeAction (G : Type u) [Group G] where
  V : Type u
  graph : SimpleGraph V
  isTree : graph.IsTree
  [act : MulAction G V]
  adj_smul : ∀ (g : G) {x y : V}, graph.Adj x y → graph.Adj (g • x) (g • y)
  not_inversion : ∀ (g : G) {x y : V}, graph.Adj x y → g • x = y → g • y ≠ x

attribute [instance] TreeAction.act

namespace TreeAction

variable {G : Type u} [Group G] (T : TreeAction G)

def stab (x : T.V) : Subgroup G :=
  MulAction.stabilizer G x

def Edge : Type u :=
  {p : T.V × T.V // T.graph.Adj p.1 p.2}

def edgeStab (e : T.Edge) : Subgroup G :=
  T.stab e.1.1 ⊓ T.stab e.1.2

end TreeAction

abbrev GroupClass := ∀ (G : Type u) [Group G], Prop

def IsoClosed (P : GroupClass.{u}) : Prop :=
  ∀ (G H : Type u) [Group G] [Group H], G ≃* H → P G → P H

def SubgroupClosed (P : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] (H : Subgroup G), P G → P H

def UnionClosed (P : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] (S : Set (Subgroup G)), DirectedOn (· ≤ ·) S →
    (∀ g : G, ∃ H ∈ S, g ∈ H) → (∀ H ∈ S, P H) → P G

def TreeClosed (P : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G), (∀ x : T.V, P (T.stab x)) → P G

def ExtensionClosed (Q P : GroupClass.{u}) : Prop :=
  ∀ (G : Type u) [Group G] (K : Subgroup G) [K.Normal], P K → Q (G ⧸ K) → P G

def ClassT (G : Type u) [Group G] : Prop :=
  ∀ P : GroupClass.{u}, IsoClosed P → (∀ (H : Type u) [Group H], Finite H → P H) →
    UnionClosed P → TreeClosed P → P G

def ClassL (G : Type u) [Group G] : Prop :=
  ∀ P : GroupClass.{u}, IsoClosed P →
    (∀ (H : Type u) [Group H], VirtuallyLocallyIndicable H → P H) →
    SubgroupClosed P → UnionClosed P → TreeClosed P → P G

def ClassLPlus (G : Type u) [Group G] : Prop :=
  ∀ P : GroupClass.{u}, IsoClosed P →
    (∀ (H : Type u) [Group H], VirtuallyLocallyIndicable H → P H) →
    SubgroupClosed P → UnionClosed P → TreeClosed P →
    ExtensionClosed (fun H _ => IsAmenable H) P → P G

def ClassC (G : Type u) [Group G] : Prop :=
  ∀ P : GroupClass.{u}, IsoClosed P →
    (∀ (H : Type u) [Group H], IsTorsionFree H → VirtuallyLocallyIndicable H →
      IntegralRanks H → P H) →
    SubgroupClosed P → UnionClosed P → TreeClosed P →
    ExtensionClosed (fun H _ => LocallyIndicable H) P → P G

def ClassQ (G : Type u) [Group G] : Prop :=
  ∀ P : GroupClass.{u}, IsoClosed P → (∀ (H : Type u) [Group H], Subsingleton H → P H) →
    SubgroupClosed P → UnionClosed P → TreeClosed P →
    ExtensionClosed (fun H _ => LocallyIndicable H) P → P G

def ClassB (G : Type u) [Group G] : Prop :=
  ∀ P : GroupClass.{u}, IsoClosed P → (∀ (H : Type u) [Group H], Subsingleton H → P H) →
    SubgroupClosed P → UnionClosed P → TreeClosed P →
    ExtensionClosed (fun H _ => IsAmenable H) P → P G

def tauFun (k : Subfield ℂ) (G : Type*) [Group G] :
    (m n : ℕ) → Mat (MonoidAlgebra k G) m n → ℝ :=
  fun _ _ A => tau k A

def RelativelyMaximal (k : Subfield ℂ) (G : Type*) [Group G] (K : Subgroup G) : Prop :=
  ∀ s : SylvesterRank (MonoidAlgebra k G),
    (∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), tau k A ≤ s.rank A) →
    (∀ (m n : ℕ) (A : Mat (MonoidAlgebra k K) m n),
      s.rank (A.map (MonoidAlgebra.mapDomain ((↑) : K → G))) =
        tau k (A.map (MonoidAlgebra.mapDomain ((↑) : K → G)))) →
    ∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), s.rank A = tau k A

def MarkedApproximation {r : ℕ} {G : Type*} [Group G] (q : FreeGroup (Fin r) →* G) : Prop :=
  ∀ (N : ℕ → Subgroup (FreeGroup (Fin r))) [∀ j, (N j).Normal],
    (∀ w : FreeGroup (Fin r), ∀ᶠ j in atTop, (w ∈ N j ↔ q w = 1)) →
    ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ (FreeGroup (Fin r))) m n),
      Tendsto (fun j => vnRank (A.map (MonoidAlgebra.mapDomain (QuotientGroup.mk' (N j)))))
        atTop (𝓝 (vnRank (A.map (MonoidAlgebra.mapDomain q))))

section Twisting

variable {G : Type*} [Group G] {d : ℕ}

def twist (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) {m n : ℕ}
    (A : Mat (MonoidAlgebra ℂ G) m n) :
    Matrix (Fin m × Fin d) (Fin n × Fin d) (MonoidAlgebra ℂ G) :=
  fun p q => (A p.1 q.1).coeff.sum fun g c => MonoidAlgebra.single g (c * (π g).val p.2 q.2)

def Twists (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) : Prop :=
  ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), vnRank (twist π A) = d * vnRank A

def BettiTwists (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) : Prop :=
  ∀ (a b c : ℕ) (X : Mat (MonoidAlgebra ℂ G) a b) (Y : Mat (MonoidAlgebra ℂ G) b c),
    X * Y = 0 →
      (b * d : ℝ) - vnRank (twist π X) - vnRank (twist π Y) = d * (b - vnRank X - vnRank Y)

def IsUnitarizableOn (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) (H : Subgroup G) : Prop :=
  ∃ B : Matrix.GeneralLinearGroup (Fin d) ℂ, ∀ h ∈ H,
    B.val * (π h).val * B⁻¹.val ∈ Matrix.unitaryGroup (Fin d) ℂ

end Twisting

section Compression

variable {G : Type*} [Group G] (H : Subgroup G)

open scoped Classical in
def cosetProducts (S : Finset G) (P : Finset (G ⧸ H)) : Finset (G ⧸ H) :=
  (S ×ˢ P).image fun q => q.1 • q.2

open scoped Classical in
def cosetBoundary (S : Finset G) (P : Finset (G ⧸ H)) : Finset (G ⧸ H) :=
  (cosetProducts H S P).filter fun x => ¬ ∀ s ∈ S, s⁻¹ • x ∈ P

variable {H}

theorem section_mem (c : G ⧸ H → G) (hc : ∀ x, ((c x : G) : G ⧸ H) = x) {s : G}
    {x y : G ⧸ H} (h : s • x = y) : (c y)⁻¹ * s * c x ∈ H := by
  have h1 : ((c y : G) : G ⧸ H) = ((s * c x : G) : G ⧸ H) :=
    calc ((c y : G) : G ⧸ H) = y := hc y
      _ = s • x := h.symm
      _ = s • ((c x : G) : G ⧸ H) := by rw [hc x]
      _ = ((s * c x : G) : G ⧸ H) := rfl
  rw [mul_assoc]
  exact QuotientGroup.eq.mp h1

open scoped Classical in
noncomputable def compress (c : G ⧸ H → G) (hc : ∀ x, ((c x : G) : G ⧸ H) = x) {m n : ℕ}
    (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G) (P : Finset (G ⧸ H)) :
    Matrix (cosetProducts H S P × Fin m) (P × Fin n) (MonoidAlgebra ℂ H) :=
  fun y x => (A y.2 x.2).coeff.sum fun s a =>
    if h : s • (x.1 : G ⧸ H) = y.1 then
      MonoidAlgebra.single ⟨(c y.1)⁻¹ * s * c x.1, section_mem c hc h⟩ a
    else 0

end Compression

def higmanRelators : Set (FreeGroup (Fin 4)) :=
  {r | ∃ i : Fin 4, r = (FreeGroup.of i)⁻¹ * FreeGroup.of (i + 1) * FreeGroup.of i *
    ((FreeGroup.of (i + 1))⁻¹) ^ 2}

abbrev HigmanGroup : Type := PresentedGroup higmanRelators

abbrev ProjectiveGeneralLinearGroupTwo (k : Type u) [Field k] : Type u :=
  Matrix.GeneralLinearGroup (Fin 2) k ⧸ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) k)

section HughesFree

def rowRank {D : Type u} [DivisionRing D] {ι κ : Type*} (M : Matrix ι κ D) : ℕ :=
  Module.finrank D (Submodule.span D (Set.range M))

noncomputable def regularRank {E : Type u} [DivisionRing E] {Q : Type v} [Group Q] [Fintype Q]
    {m n : ℕ} (A : Mat (MonoidAlgebra E Q) m n) : ℝ :=
  (rowRank (fun (p : Fin m × Q) (q : Fin n × Q) => (A p.1 q.1).coeff (p.2 * q.2⁻¹)) : ℝ) /
    Fintype.card Q

def IsHughesFree (E G D : Type*) [DivisionRing E] [Group G] [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D) : Prop :=
  Function.Injective φ ∧ Subfield.closure (Set.range φ) = ⊤ ∧
    ∀ H : Subgroup G, H.FG → ∀ χ : H →* Multiplicative ℤ, Function.Surjective χ →
      ∀ t : H, χ t = Multiplicative.ofAdd 1 → ∀ (s : Finset ℤ) (c : ℤ → D),
        (∀ z ∈ s, c z ∈ Subfield.closure
          (φ '' {x | ∀ g ∈ x.coeff.support, ∃ h : H, χ h = 1 ∧ (h : G) = g})) →
        ∑ z ∈ s, c z * φ (MonoidAlgebra.single ((t : G) ^ z) 1) = 0 → ∀ z ∈ s, c z = 0

def UniqueHughesFree (E G : Type u) [DivisionRing E] [Group G] : Prop :=
  (∃ (D : Type u) (_ : DivisionRing D) (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ) ∧
    ∀ (D₁ D₂ : Type u) [DivisionRing D₁] [DivisionRing D₂] (φ₁ : MonoidAlgebra E G →+* D₁)
      (φ₂ : MonoidAlgebra E G →+* D₂), IsHughesFree E G D₁ φ₁ → IsHughesFree E G D₂ φ₂ →
        ∃! f : D₁ ≃+* D₂, f.toRingHom.comp φ₁ = φ₂

structure FiniteQuotientFamily (G : Type u) [Group G] (I : Type u) where
  Q : I → Type u
  [group : ∀ i, Group (Q i)]
  [fintype : ∀ i, Fintype (Q i)]
  π : ∀ i, G →* Q i

attribute [instance] FiniteQuotientFamily.group FiniteQuotientFamily.fintype

def FiniteQuotientFamily.Growing {G I : Type u} [Group G] (P : FiniteQuotientFamily G I)
    (l : Filter I) : Prop :=
  ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
    Tendsto (fun i => Nat.card (Group.Abelianization (H.map (P.π i)))) l atTop

end HughesFree

section MatrixModels

variable {k : Type*} [Field k] {G : Type u} [Group G]

def augmentation (x : MonoidAlgebra k G) : k :=
  x.coeff.sum fun _ c => c

def augRank {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) : ℕ :=
  (A.map augmentation).rank

def modelMatrix {N : ℕ} (σ : G → Matrix (Fin N) (Fin N) k) {m n : ℕ}
    (A : Mat (MonoidAlgebra k G) m n) : Matrix (Fin m × Fin N) (Fin n × Fin N) k :=
  fun p q => (A p.1 q.1).coeff.sum fun g c => c * σ g p.2 q.2

def twistedModel {D : Type*} [DivisionRing D] (φ : MonoidAlgebra k G →+* D) {N : ℕ}
    (σ : G → Matrix (Fin N) (Fin N) k) {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    Matrix (Fin m × Fin N) (Fin n × Fin N) D :=
  fun p q => (A p.1 q.1).coeff.sum fun g c => φ (MonoidAlgebra.single g (c * σ g p.2 q.2))

def IsMatrixModel {I : Type*} (ω : Ultrafilter I) (n : I → ℕ)
    (σ : ∀ i, G → Matrix (Fin (n i)) (Fin (n i)) k) : Prop :=
  (∀ i, 0 < n i) ∧ (∀ i, σ i 1 = 1) ∧
    ∀ g h : G, Tendsto (fun i => ((σ i (g * h) - σ i g * σ i h).rank : ℝ) / n i) ω (𝓝 0)

variable (k G) in
def DominatesModelLimits (f : (m n : ℕ) → Mat (MonoidAlgebra k G) m n → ℝ) : Prop :=
  ∀ (I : Type u) (ω : Ultrafilter I) (n : I → ℕ) (σ : ∀ i, G → Matrix (Fin (n i)) (Fin (n i)) k),
    IsMatrixModel ω n σ → ∀ (m n' : ℕ) (A : Mat (MonoidAlgebra k G) m n') (L : ℝ),
      Tendsto (fun i => ((modelMatrix (σ i) A).rank : ℝ) / n i) ω (𝓝 L) → L ≤ f m n' A

end MatrixModels

def hammingDistance {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) / n

def IsSofic (Q : Type*) [Group Q] : Prop :=
  ∀ (S : Finset Q) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (σ : Q → Equiv.Perm (Fin n)), 0 < n ∧
    (∀ g ∈ S, ∀ h ∈ S, hammingDistance (σ (g * h)) (σ g * σ h) ≤ ε) ∧
    ∀ g ∈ S, g ≠ 1 → 1 - ε ≤ hammingDistance (σ g) 1

def HasUnitaryRankApproximations (Q : Type*) [Group Q] : Prop :=
  ∀ (S : Finset Q) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (σ : Q → Matrix (Fin n) (Fin n) ℂ), 0 < n ∧
    σ 1 = 1 ∧ (∀ g, σ g ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
    (∀ g ∈ S, ∀ h ∈ S, ((σ (g * h) - σ g * σ h).rank : ℝ) ≤ ε * n) ∧
    ∀ g ∈ S, g ≠ 1 → ‖(σ g).trace‖ ≤ ε * n

namespace TreeAction

variable {G : Type*} [Group G] {ρ κ ε : Type*} (T : TreeAction G)

def incident (row : ρ → T.V) (loc : κ → T.V) (edge : ε → T.V × T.V)
    (p : ρ × G) (q : (κ ⊕ ε) × G) : Prop :=
  Sum.elim (fun j => q.2⁻¹ • loc j = p.2⁻¹ • row p.1)
    (fun j => q.2⁻¹ • (edge j).1 = p.2⁻¹ • row p.1 ∨
      q.2⁻¹ • (edge j).2 = p.2⁻¹ • row p.1) q.1

def IsIncidenceOperator (row : ρ → T.V) (loc : κ → T.V) (edge : ε → T.V × T.V)
    (M : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G)) : Prop :=
  (∀ j, T.graph.Adj (edge j).1 (edge j).2) ∧
  (∀ (h : G) (x y : L2 ((κ ⊕ ε) × G)),
    (∀ p, (y : (κ ⊕ ε) × G → ℂ) p = (x : (κ ⊕ ε) × G → ℂ) (p.1, p.2 * h)) →
    ∀ p, (M y : ρ × G → ℂ) p = (M x : ρ × G → ℂ) (p.1, p.2 * h)) ∧
  ∀ p (x : L2 ((κ ⊕ ε) × G)), (∀ q, T.incident row loc edge p q → (x : _ → ℂ) q = 0) →
    (M x : ρ × G → ℂ) p = 0

def IsInvariantSpace (D : Submodule ℂ (L2 (κ × G))) : Prop :=
  IsClosed (D : Set (L2 (κ × G))) ∧
  ∀ (h : G) x, x ∈ D → ∀ y : L2 (κ × G),
    (∀ p, (y : κ × G → ℂ) p = (x : κ × G → ℂ) (p.1, p.2 * h)) → y ∈ D

def IsAdmissiblePair (row : ρ → T.V) (edge : ε → T.V × T.V)
    (M : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G))
    (D : Submodule ℂ (L2 ((κ ⊕ ε) × G))) (Y : Submodule ℂ (L2 (ρ × G))) : Prop :=
  IsInvariantSpace D ∧ IsInvariantSpace Y ∧
  (∀ x : L2 ((κ ⊕ ε) × G), (∀ j g, (x : _ → ℂ) (Sum.inr j, g) = 0) → x ∈ D) ∧
  (∀ f : Sym2 T.V, ∀ x ∈ D, ∀ y : L2 ((κ ⊕ ε) × G),
    ⇑y = {p : (κ ⊕ ε) × G | Sum.elim (fun _ => False)
      (fun j => s(p.2⁻¹ • (edge j).1, p.2⁻¹ • (edge j).2) = f) p.1}.indicator x → y ∈ D) ∧
  (∀ w : T.V, ∀ x ∈ Y, ∀ y : L2 (ρ × G),
    ⇑y = {p : ρ × G | p.2⁻¹ • row p.1 = w}.indicator x → y ∈ Y) ∧
  ∀ x ∈ D, M x ∈ Y

open scoped Classical in
def traceDimension [Fintype κ] (D : Submodule ℂ (L2 (κ × G))) : ℝ :=
  ∑ i, ‖D.topologicalClosure.starProjection (lp.single 2 (i, (1 : G)) 1)‖ ^ 2

end TreeAction

end B0194

namespace B0194

universe u v w

def IsProjectedSolution {G : Type*} {ι : Type v} [Group G] [Fintype ι]
    (X : Submodule ℂ (L2 (ι × G))) : Prop :=
  ∃ (ρ κ : Type v) (_ : Fintype ρ) (_ : Fintype κ)
    (A : Matrix ρ ι (MonoidAlgebra ℂ G)) (B : Matrix ρ κ (MonoidAlgebra ℂ G)),
    (X : Set (L2 (ι × G))) =
      closure {x : L2 (ι × G) | ∃ y : L2 (κ × G), convolve A ⇑x = convolve B ⇑y}

def MapsByConvolution {G ι κ : Type*} [Group G] [Fintype ι]
    (M : Matrix κ ι (MonoidAlgebra ℂ G)) (X : Submodule ℂ (L2 (ι × G)))
    (Y : Submodule ℂ (L2 (κ × G))) : Prop :=
  ∀ x ∈ X, ∀ y : L2 (κ × G), ⇑y = convolve M ⇑x → y ∈ Y

end B0194

namespace B0194

universe u

open scoped Classical in
noncomputable def centerValuedRank {G : Type*} [Group G] {m n : ℕ}
    (A : Mat (MonoidAlgebra ℂ G) m n) : L2 G :=
  ∑ i : Fin m, centerTrace (component i
    ((opRange A).topologicalClosure.starProjection (lp.single 2 (i, (1 : G)) 1)))

end B0194

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u v w z

variable {G : Type u} [Group G] {E : Type v} [DivisionRing E] {H : Subgroup G}
  {m n : ℕ}

def subgroupSum (T : Finset H) (A : H → Mat E m n) : Mat (MonoidAlgebra E G) m n :=
  fun i j => ∑ g ∈ T, single g.val (A g i j)

def cyclicExpansion {C : Type w} [Group C] (χ : H →* Multiplicative ℤ)
    (b : Multiplicative ℤ →* C) (T : Finset H) (A : H → Mat E m n) {l s : ℕ}
    (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C) : Mat (MonoidAlgebra E G) l s :=
  fun i j => ∑ g ∈ T, if b (χ g) * (f j).2 = (e i).2 then
    single g.val (A g (e i).1 (f j).1) else 0

def CyclicInvariant (r : SylvesterRank (MonoidAlgebra E G)) (χ : H →* Multiplicative ℤ) :
    Prop :=
  ∀ (C : Type) [Group C] [Fintype C] (b : Multiplicative ℤ →* C)
    (T : Finset H) (m n : ℕ) (A : H → Mat E m n) (l s : ℕ)
    (e : Fin l ≃ Fin m × C) (f : Fin s ≃ Fin n × C),
    r.rank (cyclicExpansion χ b T A e f) = Fintype.card C * r.rank (subgroupSum T A)

end B0194

namespace B0194

universe u v w

def divisionClosure {R : Type u} [Ring R] (T : Subring R) : Subring R :=
  sInf {S : Subring R | T ≤ S ∧ ∀ x y : R, x ∈ S → x * y = 1 → y * x = 1 → y ∈ S}

end B0194

namespace B0194

open MonoidAlgebra

universe u v w

inductive LaurentEvaluation {G : Type u} {E : Type v} {U : Type w}
    [Group G] [DivisionRing E] [Ring U] (φ : MonoidAlgebra E G →+* U)
    {H : Subgroup G} (χ : H →* Multiplicative ℤ) : U → (ℤ → U) → Prop
  | monomial (g : H) (a : E) :
      LaurentEvaluation φ χ (φ (single g.val a))
        (fun i => if i = (χ g).toAdd then φ (single g.val a) else 0)
  | add {x y : U} {X Y : ℤ → U} :
      LaurentEvaluation φ χ x X → LaurentEvaluation φ χ y Y →
      LaurentEvaluation φ χ (x + y) (X + Y)
  | mul {x y : U} {X Y : ℤ → U} (a b : ℕ) :
      LaurentEvaluation φ χ x X → LaurentEvaluation φ χ y Y →
      (∀ i : ℤ, i < -(a : ℤ) → X i = 0) → (∀ i : ℤ, i < -(b : ℤ) → Y i = 0) →
      LaurentEvaluation φ χ (x * y)
        (fun d => ∑ k ∈ Finset.Icc (-(b : ℤ)) (d + a), X (d - k) * Y k)
  | inv {x y : U} {X Y : ℤ → U} (a b : ℕ) :
      LaurentEvaluation φ χ x X → x * y = 1 → y * x = 1 →
      (∀ i : ℤ, i < -(a : ℤ) → X i = 0) → (∀ i : ℤ, i < -(b : ℤ) → Y i = 0) →
      (∀ d : ℤ, (∑ k ∈ Finset.Icc (-(b : ℤ)) (d + a), X (d - k) * Y k) =
        if d = 0 then 1 else 0) → LaurentEvaluation φ χ y Y

end B0194

namespace B0194

universe u

inductive HasCoamenableSeries : ∀ {G : Type u} [Group G], Subgroup G → Prop where
  | finite {G : Type u} [Group G] (H : Subgroup G) [Finite H] : HasCoamenableSeries H
  | top {G : Type u} [Group G] : HasCoamenableSeries (⊤ : Subgroup G)
  | step {G : Type u} [Group G] (H L : Subgroup G) (h : H ≤ L)
      (hl : L.FiniteIndex ∨ (L.Normal ∧ IsCoamenable L))
      (hs : HasCoamenableSeries (H.subgroupOf L)) : HasCoamenableSeries H

end B0194

namespace B0194

universe u v w z

def IsMatrixLocalization {R : Type u} {D : Type v} {L : Type w}
    [Ring R] [Ring D] [Ring L] (φ : R →+* D) (i : R →+* L) : Prop :=
  (∀ n (A : Mat R n n), IsUnit (A.map φ) → IsUnit (A.map i)) ∧
  ∀ (T : Type z) [Ring T] (f : R →+* T),
    (∀ n (A : Mat R n n), IsUnit (A.map φ) → IsUnit (A.map f)) →
    ∃! g : L →+* T, g.comp i = f

def DivisionRankFactorization {D L : Type*} [DivisionRing D] [Ring L] (f : L →+* D) : Prop :=
  (∀ p : SylvesterRank L, ∀ m n (A : Mat L m n), p.rank A = rowRank (A.map f)) ∧
    ∀ x : L, f x = 0 ↔ ∀ p : SylvesterRank L, p.rank (Matrix.of fun (_ _ : Fin 1) => x) = 0

end B0194

namespace B0194

universe u

def IsInducedSpace {H G ι : Type u} [Group H] [Group G] (i : H →* G)
    (X : Submodule ℂ (L2 (ι × H))) (Y : Submodule ℂ (L2 (ι × G))) : Prop :=
  ∀ y, y ∈ Y ↔ ∀ g : G, ∀ x : L2 (ι × H),
    (∀ a h, (x : ι × H → ℂ) (a, h) = (y : ι × G → ℂ) (a, i h * g)) → x ∈ X

end B0194

namespace B0194

open Filter Topology MonoidAlgebra

universe u v w z

def ConvergesInRank {F : Type v} {G : Type u} [Group F] [Group G] {I : Type w}
    {Q : I → Type z} [∀ i, Group (Q i)] (q : F →* G) (p : ∀ i, F →* Q i) (l : Filter I) : Prop :=
  ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
    Tendsto (fun i => vnRank (A.map (mapDomain (p i)))) l (𝓝 (vnRank (A.map (mapDomain q))))

end B0194

namespace B0194

universe u

inductive HasFreeSeries : ∀ {H G : Type u} [Group H] [Group G], (H →* G) → Prop where
  | id (H : Type u) [Group H] : HasFreeSeries (MonoidHom.id H)
  | step {H G : Type u} [Group H] [Group G] {α : Type u} (q : G →* FreeGroup α)
      (i : H →* q.ker) (hi : HasFreeSeries i) : HasFreeSeries (q.ker.subtype.comp i)

end B0194

namespace B0194

universe u

structure TriangularSystem (R : Type u) [Ring R] where
  E : Type
  V : Type
  I : Type
  [edges : Fintype E]
  [vertices : Fintype V]
  source : I → E
  target : I → V
  S : E → Type u
  T : V → Type u
  [ringS : ∀ e, Ring (S e)]
  [ringT : ∀ v, Ring (T v)]
  edgeRank : ∀ e, SylvesterRank (S e)
  vertexRank : ∀ v, SylvesterRank (T v)
  inclusion : ∀ i, S (source i) →+* T (target i)
  edge : ∀ e, R →+* S e
  vertex : ∀ v, R →+* T v
  arrow : ∀ i, R →+ T (target i)
  leibniz : ∀ i x y, arrow i (x * y) =
    vertex (target i) x * arrow i y + arrow i x * inclusion i (edge (source i) y)

attribute [instance] TriangularSystem.edges TriangularSystem.vertices
  TriangularSystem.ringS TriangularSystem.ringT

namespace TriangularSystem

variable {R : Type u} [Ring R] (D : TriangularSystem R) (i : D.I)

def normalization : ℝ := Fintype.card D.E + (Fintype.card D.V : ℝ)

def Compatible : Prop :=
  ∀ m n (X : Mat (D.S (D.source i)) m n),
    (D.vertexRank (D.target i)).rank (X.map (D.inclusion i)) =
      (D.edgeRank (D.source i)).rank X

end TriangularSystem

end B0194

namespace B0194

open Matrix

universe u v

def systemDimension {R : Type*} [Ring R] (p : SylvesterRank R) {ι κ μ : Type}
    [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix ι κ R) (B : Matrix ι μ R) : ℝ :=
  Fintype.card κ - p.rank ((Matrix.of fun i => Sum.elim (A i) (B i)).submatrix
    (Fintype.equivFin ι).symm
    (Fintype.equivFin (κ ⊕ μ)).symm) +
    p.rank (B.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin μ).symm)

def intersectionDimension {R : Type*} [Ring R] (p : SylvesterRank R) {ι κ μ α β : Type}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]
    (A : Matrix ι κ R) (B : Matrix ι μ R) (C : Matrix α κ R) (D : Matrix α β R) : ℝ :=
  systemDimension p (Matrix.of (Sum.elim A C)) (fromBlocks B 0 0 D)

end B0194

namespace B0194

open Filter Topology MonoidAlgebra

universe u v w z

structure CommutingActions (F : Type v) [Group F] where
  H : Type u
  W : Type u
  [group : Group H]
  [left : MulAction H W]
  n : ℕ
  [positive : NeZero n]
  s : Fin n → W
  e : Fin n × H ≃ W
  coordinates : ∀ i h, e (i, h) = h⁻¹ • s i
  p : F →* Equiv.Perm W
  commute : ∀ (g : F) (h : H) (x : W), p g (h • x) = h • p g x

attribute [instance] CommutingActions.group CommutingActions.left CommutingActions.positive

namespace CommutingActions

variable {F : Type v} [Group F] {G : Type w} [Group G] {I : Type z}

def restrict (X : CommutingActions.{u} F) {L : Type*} [Group L] (i : L →* F) :
    CommutingActions.{u} L where
  H := X.H
  W := X.W
  n := X.n
  s := X.s
  e := X.e
  coordinates := X.coordinates
  p := X.p.comp i
  commute g := X.commute (i g)

def Approximates (q : F →* G) (X : I → CommutingActions.{u} F) (l : Filter I) : Prop :=
  ∀ (S : Finset F) (ε : ℝ), 0 < ε → ∀ᶠ i in l,
    ∃ P : Finset (Fin (X i).n), (∀ j ∈ P, ∀ g ∈ S, (X i).p g ((X i).s j) = (X i).s j ↔
      q g = 1) ∧ (1 - ε) * (X i).n ≤ (P.card : ℝ)

def matrix (X : CommutingActions.{u} F) {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    Matrix (Fin m × Fin X.n) (Fin n × Fin X.n) (MonoidAlgebra ℂ X.H) :=
  fun i j => (A i.1 j.1).coeff.sum fun g c =>
    let t := X.e.symm (X.p g (X.e (j.2, 1)))
    if t.1 = i.2 then single t.2 c else 0

def Converges (q : F →* G) (X : I → CommutingActions.{u} F) (l : Filter I) : Prop :=
  ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
    Tendsto (fun i => vnRank ((X i).matrix A) / (X i).n) l
      (𝓝 (vnRank (A.map (mapDomain q))))

def HasApproximation (G : Type w) [Group G] : Prop :=
  ∀ (r : ℕ) (q : FreeGroup (Fin r) →* G) (X : ℕ → CommutingActions.{u} (FreeGroup (Fin r))),
    Approximates q X atTop → Converges q X atTop

end CommutingActions

end B0194

namespace B0194

open Filter Topology MonoidAlgebra ContinuousLinearMap
open scoped InnerProductSpace InnerProduct Classical

universe u v w z

structure TracialRepresentation (F : Type v) [Group F] where
  E : Type u
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  ξ : E
  unit : ‖ξ‖ = 1
  S : Set (E →L[ℂ] E)
  adjoint_mem : ∀ a ∈ S, a† ∈ S
  tracial : ∀ a b : E →L[ℂ] E, (∀ t ∈ S, ∀ x, a (t x) = t (a x)) →
    (∀ t ∈ S, ∀ x, b (t x) = t (b x)) → ⟪ξ, a (b ξ)⟫_ℂ = ⟪ξ, b (a ξ)⟫_ℂ
  π : F →* (E →L[ℂ] E)
  unitary : ∀ g, (π g)† = π g⁻¹
  commute : ∀ g, ∀ t ∈ S, ∀ x, π g (t x) = t (π g x)

attribute [instance] TracialRepresentation.normed TracialRepresentation.inner
  TracialRepresentation.complete

namespace TracialRepresentation

variable {F : Type v} [Group F] (X : TracialRepresentation.{u} F)

abbrev Space (n : ℕ) := PiLp 2 (fun _ : Fin n => X.E)

def operator {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) : X.Space n →L[ℂ] X.Space m where
  toFun x := WithLp.toLp 2 fun i => ∑ j, lift ℂ _ F X.π (A i j) (x j)
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp [Finset.smul_sum]
  cont := by
    refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
    exact continuous_finsetSum _ fun j _ =>
      (lift ℂ _ F X.π (A i j)).continuous.comp (PiLp.continuous_apply _ _ _)

def rank {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) : ℝ :=
  ∑ i, ‖(X.operator A).range.topologicalClosure.starProjection (PiLp.single 2 i X.ξ)‖ ^ 2

def character (g : F) : ℂ := ⟪X.ξ, X.π g X.ξ⟫_ℂ

def restrict {L : Type*} [Group L] (i : L →* F) : TracialRepresentation.{u} L where
  E := X.E
  ξ := X.ξ
  unit := X.unit
  S := X.S
  adjoint_mem := X.adjoint_mem
  tracial := X.tracial
  π := X.π.comp i
  unitary g := by simp only [MonoidHom.comp_apply, X.unitary, map_inv]
  commute g := X.commute (i g)

variable {G : Type w} [Group G] {I : Type z}

def Approximates (q : F →* G) (Y : I → TracialRepresentation.{u} F) (l : Filter I) : Prop :=
  (∀ g, Tendsto (fun i => (Y i).character g) l (𝓝 (if q g = 1 then 1 else 0))) ∧
  ∀ g, q g = 1 → Tendsto (fun i => (Y i).rank
    (Matrix.of fun (_ _ : Fin 1) => single g 1 - 1)) l (𝓝 0)

def Converges (q : F →* G) (Y : I → TracialRepresentation.{u} F) (l : Filter I) : Prop :=
  ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
    Tendsto (fun i => (Y i).rank A) l (𝓝 (vnRank (A.map (mapDomain q))))

end TracialRepresentation

end B0194

namespace B0194

open Filter Topology

universe u

variable {G I : Type u} [Group G]

def FiniteQuotientFamily.completion (P : FiniteQuotientFamily G I) (H : Subgroup G) :
    Subgroup (∀ i, P.Q i) :=
  letI : ∀ i, TopologicalSpace (P.Q i) := fun _ => ⊥
  letI : ∀ i, DiscreteTopology (P.Q i) := fun _ => ⟨rfl⟩
  (H.map (MonoidHom.pi P.π)).topologicalClosure

def FiniteQuotientFamily.completionAbelianization
    (P : FiniteQuotientFamily G I) (H : Subgroup G) : Type u :=
  letI : ∀ i, TopologicalSpace (P.Q i) := fun _ => ⊥
  letI : ∀ i, DiscreteTopology (P.Q i) := fun _ => ⟨rfl⟩
  P.completion H ⧸ (commutator (P.completion H)).topologicalClosure

end B0194

namespace B0194

open Filter Topology

universe u v

def IsFreeProP (p : ℕ) (F : Type u) [Group F] [TopologicalSpace F] : Prop :=
  (∀ x : F, x ≠ 1 → ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (q : F →* Q),
    (∃ n : ℕ, Nat.card Q = p ^ n) ∧ IsOpen (q.ker : Set F) ∧ q x ≠ 1) ∧
  ∃ (X : Type u) (b : X → F), Tendsto b cofinite (𝓝 1) ∧
    ∀ (Q : Type u) [Group Q] [Finite Q], (∃ n : ℕ, Nat.card Q = p ^ n) →
      ∀ a : X → Q, (∀ᶠ i in cofinite, a i = 1) →
        ∃! q : F →* Q, IsOpen (q.ker : Set F) ∧ ∀ i, q (b i) = a i

end B0194

namespace B0194

universe u v w

def HasMatrixFraction {R L : Type*} [Ring R] [Ring L] (i : R →+* L)
    {α β : Type} (M : Matrix α β L) : Prop :=
  ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ)
    (B : Matrix α γ R) (U : Matrix γ γ R) (C : Matrix γ β R) (V : Matrix γ γ L),
    U.map i * V = 1 ∧ V * U.map i = 1 ∧ M = B.map i * V * C.map i

end B0194

namespace B0194

universe u v w

def IsMoorePenroseInverse {R : Type*} [Ring R] [StarRing R] {m n : ℕ}
    (A : Mat R m n) (B : Mat R n m) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧ (A * B).conjTranspose = A * B ∧
    (B * A).conjTranspose = B * A

def IsAffiliatedRing (G : Type u) [Group G] {U : Type v} [Ring U] [StarRing U]
    (φ : MonoidAlgebra ℂ G →+* U) : Prop :=
  ∃ (N : Subring (L2 (Fin 1 × G) →L[ℂ] L2 (Fin 1 × G))) (i : N →+* U)
    (j : MonoidAlgebra ℂ G →+* N),
    (∀ T, T ∈ N ↔ ∀ (g : G) (x y : L2 (Fin 1 × G)),
      (∀ a h, (y : Fin 1 × G → ℂ) (a, h) = (x : Fin 1 × G → ℂ) (a, h * g)) →
        ∀ a h, (T y : Fin 1 × G → ℂ) (a, h) = (T x : Fin 1 × G → ℂ) (a, h * g)) ∧
    Function.Injective i ∧
    (∀ A : N, ∃ B : N, B.val = ContinuousLinearMap.adjoint A.val ∧ i B = star (i A)) ∧
    (∀ A : N, IsUnit (i A) ↔ Function.Injective A.val) ∧
    (∀ x : U, ∃ S A : N, Function.Injective S.val ∧ i S * x = i A) ∧
    (∀ a x, ((j a).val x : Fin 1 × G → ℂ) = convolve (Matrix.of fun _ _ => a) x) ∧
    i.comp j = φ

def starRegularClosure {R : Type*} [Ring R] [StarRing R] (T : Subring R) : Subring R :=
  sInf {S : Subring R | T ≤ S ∧ (∀ x ∈ S, star x ∈ S) ∧
    ∀ x ∈ S, ∃ y ∈ S, x * y * x = x}

end B0194

namespace B0194.Statements

open Filter Topology

universe u v w z

/-- R0525 Strong and center-valued Atiyah conjectures for the class T: let T be the least
  isomorphism-closed class of groups containing the finite groups and closed under directed unions
  of subgroups and under groups acting without inversions on a tree with all vertex stabilisers in
  T, and let G ∈ T have finite least common multiple d of the orders of its finite subgroups. For
  every subfield k of ℂ the von Neumann ranks of the matrices over k[G] lie in (1/d)ℤ and generate
  it, and the center-valued Atiyah conjecture holds for k[G], with the center-valued traces of
  projections in k[F] for finite F ≤ G as generators, if k is stable under complex conjugation,
  every nonidentity conjugacy class of G is infinite or every finite subgroup of G has exponent
  dividing 2. The ring of operators affiliated with the group von Neumann algebra of G carries a
  Sylvester matrix rank agreeing with the von Neumann rank on matrices over ℂ[G] such that for every
  subfield k of ℂ stable under complex conjugation the star-regular closure of k[G] in it is
  semisimple and all its matrices have rank in (1/d)ℤ. For every homomorphism p : H → Q with Q ∈ T
  and every positive integer e, the von Neumann ranks of the matrices over ℂ[H] lie in (1/e)ℤ if and
  only if those over ℂ[p⁻¹(F)] do for every finite subgroup F of Q, and, if Q is torsion-free, if
  and only if those over ℂ[ker p] do -/
def ClassTAtiyah : Prop :=
  (∀ (G : Type u) [Group G], ClassT G → ∀ d : ℕ, IsLcmFiniteSubgroupOrders G d →
    (∀ k : Subfield ℂ,
      (∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), ∃ z : ℤ, (d : ℝ) * tau k A = z) ∧
      rankGroup k G = AddSubgroup.zmultiples (1 / (d : ℝ)) ∧
      (IsConjugationStable k ∨
          (∀ g : G, g ≠ 1 → (Set.range fun h : G => h * g * h⁻¹).Infinite) ∨
          (∀ H : Subgroup G, Finite H → ∀ g : H, g⁻¹ = g) →
        CenterValuedAtiyah k G)) ∧
    ∃ (U : Type u) (_ : Ring U) (_ : StarRing U)
      (φ : MonoidAlgebra ℂ G →+* U) (ρ : SylvesterRank U),
      IsAffiliatedRing G φ ∧ Function.Injective φ ∧
      (∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), ρ.rank (A.map φ) = vnRank A) ∧
      ∀ k : Subfield ℂ, IsConjugationStable k →
        let S := starRegularClosure (φ.comp (MonoidAlgebra.mapRingHom G k.subtype)).range
        (∀ I : Submodule S S, ∃ J : Submodule S S, IsCompl I J) ∧
        ∀ m n (A : Mat U m n), (∀ i j, A i j ∈ S) → ∃ z : ℤ, (d : ℝ) * ρ.rank A = z) ∧
  ∀ (H Q : Type u) [Group H] [Group Q], ClassT Q → ∀ (p : H →* Q) (e : ℕ), 0 < e →
    ((∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ H) m n), ∃ z : ℤ, (e : ℝ) * vnRank A = z) ↔
      ∀ F : Subgroup Q, Finite F → ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ (F.comap p)) m n),
        ∃ z : ℤ, (e : ℝ) * vnRank A = z) ∧
    (IsTorsionFree Q →
      ((∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ H) m n), ∃ z : ℤ, (e : ℝ) * vnRank A = z) ↔
        ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ p.ker) m n), ∃ z : ℤ, (e : ℝ) * vnRank A = z))

/-- R0526 Strong Atiyah conjecture for trees of locally indicable groups and locally indicable
  extensions: every group G with integral von Neumann ranks over ℂ[G] is torsion-free and, for every
  subfield k of ℂ, satisfies the center-valued Atiyah conjecture for k[G] with the generators
  specified in R0525. Every group acting without inversions on a tree with locally indicable vertex
  stabilisers has integral von Neumann ranks over ℂ. Every group G in the least isomorphism-closed
  class C containing the torsion-free virtually locally indicable groups with integral von Neumann
  ranks over ℂ and closed under subgroups, directed unions, groups acting without inversions on a
  tree with vertex stabilisers in C and extensions of a normal subgroup in C by a locally indicable
  quotient has integral von Neumann ranks over ℂ[G], its von Neumann rank on ℂ[G] is maximal among
  Sylvester matrix ranks, and for every representation π : G → GL_d(ℂ) replacing each g by g ⊗ π(g)
  multiplies von Neumann ranks and L²-Betti numbers of finite free ℂ[G]-complexes by d. Let Q be the
  class defined in the same way from the trivial groups. For every normal subgroup K of a group G
  with integral von Neumann ranks over ℂ[K] and G/K ∈ Q, G has integral von Neumann ranks over ℂ[G],
  and for every subfield k of ℂ every Sylvester matrix rank on k[G] dominating the von Neumann rank
  and agreeing with it on k[K] equals it. The class Q is closed under extensions. It contains every
  group acting without inversions on finitely many trees with locally indicable stabilisers of
  vertex tuples. It also contains every torsion-free subgroup of a finite product of groups GL₂(k)
  and PGL₂(k) over fields k of positive characteristic. Higman's four-generator group lies in the
  class T of R0525 and has integral von Neumann ranks over ℂ -/
def IndicableExtensionsAtiyah : Prop :=
  (∀ (G : Type u) [Group G], IntegralRanks G →
    IsTorsionFree G ∧ ∀ k : Subfield ℂ, CenterValuedAtiyah k G) ∧
  (∀ (G : Type u) [Group G] (T : TreeAction G), (∀ x : T.V, LocallyIndicable (T.stab x)) →
    IntegralRanks G) ∧
  (∀ (G : Type u) [Group G], ClassC G → IntegralRanks G ∧
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ G) m n) => vnRank A) ∧
    ∀ (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ), Twists π ∧ BettiTwists π) ∧
  (∀ (G : Type u) [Group G] (K : Subgroup G) [K.Normal], IntegralRanks K → ClassQ (G ⧸ K) →
    IntegralRanks G ∧ ∀ k : Subfield ℂ, RelativelyMaximal k G K) ∧
  (∀ (G : Type u) [Group G] (K : Subgroup G) [K.Normal], ClassQ K → ClassQ (G ⧸ K) →
    ClassQ G) ∧
  (∀ (G : Type u) [Group G] (n : ℕ) (T : Fin n → TreeAction G),
    (∀ x : (i : Fin n) → (T i).V, LocallyIndicable ↥(⨅ i, (T i).stab (x i))) → ClassQ G) ∧
  (∀ (n n' : ℕ) (k : Fin n → Type u) (k' : Fin n' → Type u) [∀ i, Field (k i)]
    [∀ j, Field (k' j)], (∀ i, ringChar (k i) ≠ 0) → (∀ j, ringChar (k' j) ≠ 0) →
    ∀ H : Subgroup (((i : Fin n) → Matrix.GeneralLinearGroup (Fin 2) (k i)) ×
      ((j : Fin n') → ProjectiveGeneralLinearGroupTwo (k' j))),
      IsTorsionFree H → ClassQ H) ∧
  (ClassT HigmanGroup ∧ IntegralRanks HigmanGroup)

/-- R0527 Lück approximation and maximality on the graph closure of virtually locally indicable
  groups: let L⁺ be the least isomorphism-closed class of groups containing the virtually locally
  indicable groups and closed under subgroups, directed unions, groups acting without inversions on
  a tree with vertex stabilisers in L⁺ and extensions of a normal subgroup in L⁺ by an amenable
  quotient, and let B be the class defined in the same way from the trivial groups. For G ∈ L⁺ and
  every subfield k of ℂ the von Neumann rank on k[G] is maximal among Sylvester matrix ranks on
  k[G]. Let f : H → G be a homomorphism with G ∈ L⁺ and locally indicable kernel; then the von
  Neumann rank on ℂ[H] is maximal among Sylvester matrix ranks, for every representation π : H →
  GL_d(ℂ) replacing each g by g ⊗ π(g) multiplies von Neumann ranks and L²-Betti numbers of finite
  free ℂ[H]-complexes by d, and for all homomorphisms q : F → H and pᵢ : F → Qᵢ such that along a
  filter, for each x ∈ F, eventually (pᵢ(x) = 1 ↔ q(x) = 1), the von Neumann ranks of the images of
  every matrix over ℂ[F] under pᵢ converge to its von Neumann rank under q. Now let F and G be
  arbitrary groups and q : F → G a homomorphism, and take along a filter either actions of F on sets
  Wᵢ commuting with free actions of groups Hᵢ with nᵢ orbits, 0 < nᵢ < ∞, such that for every finite
  S ⊆ F the proportion of orbit representatives whose stabiliser meets S in S ∩ ker q tends to one,
  with the von Neumann ranks over ℂ[Hᵢ] of the matrices of the actions on ℂ[Wᵢ]ⁿ of an m × n matrix
  A over ℂ[F], divided by nᵢ, or unitary representations πᵢ of F on Hilbert spaces with unit vectors
  ξᵢ, commuting with sets Sᵢ of operators closed under adjoints such that the vector state of ξᵢ is
  a trace on the commutant of Sᵢ, such that ⟨ξᵢ, πᵢ(g)ξᵢ⟩ tends to 1 for g ∈ ker q and to 0
  otherwise and the ranks of πᵢ(g) − 1 in these states tend to 0 for g ∈ ker q, with the ranks of
  πᵢ(A) in these states. In both cases these ranks converge to the von Neumann rank of q(A) for
  every matrix A over ℂ[F] if G ∈ L⁺, and for every homomorphism f : G → H with H ∈ B this
  convergence for all A holds if and only if it holds after restriction to the preimage of ker f in
  F -/
def GraphClosureApproximation : Prop :=
  (∀ (G : Type u) [Group G], ClassLPlus G → ∀ k : Subfield ℂ, IsMaximalRank (tauFun k G)) ∧
  (∀ (G H : Type u) [Group G] [Group H], ClassLPlus G → ∀ f : H →* G,
    LocallyIndicable f.ker →
    IsMaximalRank (fun m n (A : Mat (MonoidAlgebra ℂ H) m n) => vnRank A) ∧
    (∀ d : ℕ, ∀ π : H →* Matrix.GeneralLinearGroup (Fin d) ℂ, Twists π ∧ BettiTwists π) ∧
    ∀ (F : Type v) [Group F] (I : Type w) (Q : I → Type z) [∀ i, Group (Q i)]
      (q : F →* H) (p : ∀ i, F →* Q i) (l : Filter I),
      (∀ x, ∀ᶠ i in l, p i x = 1 ↔ q x = 1) → ConvergesInRank q p l) ∧
  (∀ (G : Type w) [Group G] (F : Type v) [Group F] (I : Type z)
    (q : F →* G) (X : I → CommutingActions.{u} F) (l : Filter I),
      CommutingActions.Approximates q X l →
      (ClassLPlus G → CommutingActions.Converges q X l) ∧
      ∀ (H : Type w) [Group H], ClassB H → ∀ f : G →* H,
        (CommutingActions.Converges q X l ↔
          CommutingActions.Converges (q.comp (f.ker.comap q).subtype)
            (fun j => (X j).restrict (f.ker.comap q).subtype) l)) ∧
  ∀ (G : Type w) [Group G] (F : Type v) [Group F] (I : Type z)
    (q : F →* G) (Y : I → TracialRepresentation.{u} F) (l : Filter I),
      TracialRepresentation.Approximates q Y l →
      (ClassLPlus G → TracialRepresentation.Converges q Y l) ∧
      ∀ (H : Type w) [Group H], ClassB H → ∀ f : G →* H,
        (TracialRepresentation.Converges q Y l ↔
          TracialRepresentation.Converges (q.comp (f.ker.comap q).subtype)
            (fun j => (Y j).restrict (f.ker.comap q).subtype) l)

/-- R0528 Twisting von Neumann ranks by finite-dimensional representations: for a group G and a
  representation π : G → GL_d(ℂ), replacing each g ∈ G by g ⊗ π(g) multiplies both the von Neumann
  ranks of matrices over ℂ[G] and the L²-Betti numbers of finite free ℂ[G]-complexes by d in each of
  the following cases: G acts without inversions on a tree and the restriction of π to every vertex
  stabiliser is conjugate to a unitary representation; G has a co-amenable subgroup H such that the
  restriction of π to H is conjugate to a unitary representation or multiplies von Neumann ranks
  over ℂ[H] by d; G has a normal subgroup K such that the restriction of π to K multiplies von
  Neumann ranks over ℂ[K] by d and either G/K lies in the class B of R0527 or both K has integral
  von Neumann ranks over ℂ[K] and G/K lies in the class Q of R0526; π(G) is amenable or lies in B; G
  lies in the class L⁺ of R0527 -/
def RepresentationTwisting : Prop :=
  ∀ (G : Type u) [Group G] (d : ℕ) (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ),
    ((∃ T : TreeAction G, ∀ x : T.V, IsUnitarizableOn π (T.stab x)) ∨
      (∃ H : Subgroup G, IsCoamenable H ∧ (IsUnitarizableOn π H ∨ Twists (π.comp H.subtype))) ∨
      (∃ (K : Subgroup G) (_ : K.Normal), Twists (π.comp K.subtype) ∧
        (ClassB (G ⧸ K) ∨ (IntegralRanks K ∧ ClassQ (G ⧸ K)))) ∨
      IsAmenable π.range ∨ ClassB π.range ∨ ClassLPlus G) →
    Twists π ∧ BettiTwists π

/-- R0529 Lück approximation for finite images with growing abelianizations: let πᵢ : G → Qᵢ be
  homomorphisms to finite groups along a proper filter such that |(πᵢ(H))^ab| → ∞ for every
  nontrivial finitely generated subgroup H of G. Then G is locally indicable, for every division
  ring E the group ring E[G] has a Hughes-free division ring, unique up to unique isomorphism over
  E[G], and for every Hughes-free division ring D of E[G] and every m × n matrix A over E[G] the
  ranks over E of the induced right E-linear maps E[Qᵢ]ⁿ → E[Qᵢ]ᵐ, divided by |Qᵢ|, converge to
  rk_D(A) -/
def AbelianImages : Prop :=
  ∀ (G E I : Type u) [Group G] [DivisionRing E] (l : Filter I) [l.NeBot]
    (P : FiniteQuotientFamily G I), P.Growing l →
    LocallyIndicable G ∧ UniqueHughesFree E G ∧
    ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
      ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
        Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l
          (𝓝 (rowRank (A.map φ) : ℝ))

/-- R0530 Augmentation rank domination and finite matrix models: let k be a field and G a group. For
  maps σᵢ : G → M_{nᵢ}(k), nᵢ > 0, with σᵢ(1) = 1 and rk(σᵢ(gh) − σᵢ(g)σᵢ(h))/nᵢ → 0 along an
  ultrafilter for all g and h, there is a Sylvester matrix rank r on k[G] such that the ranks over k
  of Σ_g A_g ⊗ σᵢ(g) divided by nᵢ converge along it to r(A) for every matrix A over k[G]. If G is
  locally indicable and D is a Hughes-free division ring of k[G], then for such σᵢ the ranks over D
  of Σ_g A_g ⊗ σᵢ(g)g divided by nᵢ converge along the ultrafilter to rk_D(A) for every matrix A
  over k[G], and rk_D dominates the augmentation rank on k[G] if and only if it dominates every such
  r. Let G be a group and k a subfield of ℂ such that the von Neumann rank on k[G] dominates the
  augmentation rank. Then G is locally indicable, the von Neumann rank on ℂ[G] dominates the
  augmentation rank, the von Neumann rank on k[G] dominates every such r over k, and on k[G] it
  dominates the von Neumann rank of G/N for every normal subgroup N with G/N sofic or admitting, for
  every finite S ⊆ G/N and every ε > 0, a map u : G/N → U(n) for some n ≥ 1 with u(1) = I, rk(u(gh)
  − u(g)u(h)) ≤ εn for g,h ∈ S and |tr u(g)| ≤ εn for g ∈ S ∖ {1} -/
def AugmentationDomination : Prop :=
  (∀ (k G I : Type u) [Field k] [Group G] (ω : Ultrafilter I) (n : I → ℕ)
    (σ : ∀ i, G → Matrix (Fin (n i)) (Fin (n i)) k), IsMatrixModel ω n σ →
    ∃ r : SylvesterRank (MonoidAlgebra k G), ∀ (m n' : ℕ) (A : Mat (MonoidAlgebra k G) m n'),
      Tendsto (fun i => ((modelMatrix (σ i) A).rank : ℝ) / n i) ω (𝓝 (r.rank A))) ∧
  (∀ (k G D : Type u) [Field k] [Group G] [DivisionRing D] (φ : MonoidAlgebra k G →+* D),
    LocallyIndicable G → IsHughesFree k G D φ →
    (∀ (I : Type u) (ω : Ultrafilter I) (n : I → ℕ)
      (σ : ∀ i, G → Matrix (Fin (n i)) (Fin (n i)) k), IsMatrixModel ω n σ →
      ∀ (m n' : ℕ) (A : Mat (MonoidAlgebra k G) m n'),
        Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / n i) ω
          (𝓝 (rowRank (A.map φ) : ℝ))) ∧
    ((∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ rowRank (A.map φ)) ↔
      DominatesModelLimits k G fun _ _ A => (rowRank (A.map φ) : ℝ))) ∧
  ∀ (G : Type u) [Group G] (k : Subfield ℂ),
    (∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A) →
    LocallyIndicable G ∧
    (∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), (augRank A : ℝ) ≤ vnRank A) ∧
    DominatesModelLimits k G (tauFun k G) ∧
    ∀ (N : Subgroup G) [N.Normal], (IsSofic (G ⧸ N) ∨ HasUnitaryRankApproximations (G ⧸ N)) →
      ∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n),
        tau k (A.map (MonoidAlgebra.mapDomain (QuotientGroup.mk' N))) ≤ tau k A

end B0194.Statements
