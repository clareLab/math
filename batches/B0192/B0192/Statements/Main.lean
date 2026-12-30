module

public import B0096.Statements.Main
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.RingQuot
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Covering.Basic

@[expose] public section

namespace B0192

universe u

def IsLocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊥ → H.FG → ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ

def IsLocallyCyclic (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → IsCyclic H

def IsTorsionFreeGroup (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g → g = 1

structure CrossedProduct (K G : Type u) [DivisionRing K] [Group G] where
  R : Type u
  [ring : Ring R]
  coeff : K →+* R
  unit : G → Rˣ
  bijective : Function.Bijective fun f : G →₀ K => f.sum fun g a => coeff a * (unit g : R)
  conj : ∀ (g : G) (a : K), ∃ b : K, (unit g : R) * coeff a = coeff b * unit g
  mul : ∀ g h : G, ∃ c : K, (unit g : R) * unit h = coeff c * unit (g * h)

attribute [instance] CrossedProduct.ring

structure DivRep (R : Type u) [Ring R] where
  D : Type u
  [divisionRing : DivisionRing D]
  map : R →+* D

attribute [instance] DivRep.divisionRing

namespace DivRep

variable {R S : Type u} [Ring R] [Ring S]

def comp (i : DivRep S) (f : R →+* S) : DivRep R := ⟨i.D, i.map.comp f⟩

def IsEpic (i : DivRep R) : Prop := Subfield.closure (Set.range i.map) = ⊤

end DivRep

noncomputable def rightRank {D : Type*} [DivisionRing D] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) D) : ℕ :=
  Module.finrank Dᵐᵒᵖ (Submodule.span Dᵐᵒᵖ (Set.range fun j i => A i j))

def DivRep.IsUniversal {R : Type u} [Ring R] (i : DivRep R) : Prop :=
  Function.Injective i.map ∧ i.IsEpic ∧
    ∀ (j : DivRep R) (m n : ℕ) (A : Matrix (Fin m) (Fin n) R),
      rightRank (A.map j.map) ≤ rightRank (A.map i.map)

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G]

def sub (X : CrossedProduct K G) (L : Subgroup G) : Subring X.R :=
  Subring.closure (Set.range X.coeff ∪ (fun g => (X.unit g : X.R)) '' (L : Set G))

def subUnit (X : CrossedProduct K G) (L : Subgroup G) (g : L) : X.sub L :=
  ⟨X.unit g, Subring.subset_closure (Or.inr ⟨g, g.2, rfl⟩)⟩

def coefficientField (X : CrossedProduct K G) {L : Subgroup G} (i : DivRep (X.sub L))
    (M : Subgroup G) : Subfield i.D :=
  Subfield.closure (i.map '' {x : X.sub L | (x : X.R) ∈ X.sub M})

def IsHughesFree (X : CrossedProduct K G) (L : Subgroup G) (i : DivRep (X.sub L)) : Prop :=
  IsLocallyIndicable L ∧ Function.Injective i.map ∧ i.IsEpic ∧
    ∀ (H : Subgroup G) (hH : H ≤ L), H ≠ ⊥ → H.FG → ∀ χ : H →* Multiplicative ℤ,
      Function.Surjective χ → ∀ t : H, χ t = Multiplicative.ofAdd 1 →
        LinearIndependent (X.coefficientField i (χ.ker.map H.subtype))
          fun j : ℤ => i.map (X.subUnit L ⟨t, hH t.2⟩) ^ j

def HasHughesFree (X : CrossedProduct K G) (L : Subgroup G) : Prop :=
  ∃ i : DivRep (X.sub L), X.IsHughesFree L i

def IsLinnell (X : CrossedProduct K G) (L : Subgroup G) (i : DivRep (X.sub L)) : Prop :=
  Function.Injective i.map ∧ i.IsEpic ∧
    ∀ (M : Subgroup G), M ≤ L → ∀ (n : ℕ) (g : Fin n → L),
      (∀ a b, (g a : G) * (g b : G)⁻¹ ∈ M → a = b) →
        LinearIndependent (X.coefficientField i M) fun j => i.map (X.subUnit L (g j))

def HasUniqueLinnell (X : CrossedProduct K G) : Prop :=
  ∃ i : DivRep (X.sub ⊤), X.IsLinnell ⊤ i ∧ ∀ j : DivRep (X.sub ⊤), X.IsLinnell ⊤ j →
    ∃! e : i.D ≃+* j.D, ∀ s, e (i.map s) = j.map s

end CrossedProduct

def IsHughesFreeEmbeddable (G : Type u) [Group G] : Prop :=
  IsLocallyIndicable G ∧
    ∀ (K : Type u) [DivisionRing K] (X : CrossedProduct K G), X.HasHughesFree ⊤

def IsHereditarilyHughesFreeEmbeddable (G : Type u) [Group G] : Prop :=
  ∀ L : Subgroup G, IsHughesFreeEmbeddable L

def IsLewin (G : Type u) [Group G] : Prop :=
  IsLocallyIndicable G ∧ ∀ (K : Type u) [DivisionRing K] (X : CrossedProduct K G),
    ∃ i : DivRep (X.sub ⊤), X.IsHughesFree ⊤ i ∧ i.IsUniversal

structure TreeAction (G : Type u) [Group G] where
  V : Type u
  graph : SimpleGraph V
  isTree : graph.IsTree
  [action : MulAction G V]
  map_adj : ∀ (g : G) {v w : V}, graph.Adj v w → graph.Adj (g • v) (g • w)
  no_inversion : ∀ (g : G) {v w : V}, graph.Adj v w → g • v = w → g • w ≠ v

attribute [instance] TreeAction.action

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G]

abbrev TreeGenerator (X : CrossedProduct K G) (T : TreeAction G)
    (i : ∀ v : T.V, DivRep (X.sub (MulAction.stabilizer G v))) : Type u :=
  X.R ⊕ Σ v : T.V, (i v).D

inductive TreeRel (X : CrossedProduct K G) (T : TreeAction G)
    (i : ∀ v : T.V, DivRep (X.sub (MulAction.stabilizer G v))) :
    FreeAlgebra ℤ (X.TreeGenerator T i) → FreeAlgebra ℤ (X.TreeGenerator T i) → Prop
  | zero : TreeRel X T i (FreeAlgebra.ι ℤ (.inl 0)) 0
  | one : TreeRel X T i (FreeAlgebra.ι ℤ (.inl 1)) 1
  | add (a b : X.R) : TreeRel X T i (FreeAlgebra.ι ℤ (.inl (a + b)))
      (FreeAlgebra.ι ℤ (.inl a) + FreeAlgebra.ι ℤ (.inl b))
  | mul (a b : X.R) : TreeRel X T i (FreeAlgebra.ι ℤ (.inl (a * b)))
      (FreeAlgebra.ι ℤ (.inl a) * FreeAlgebra.ι ℤ (.inl b))
  | vertexZero (v : T.V) : TreeRel X T i (FreeAlgebra.ι ℤ (.inr ⟨v, 0⟩)) 0
  | vertexOne (v : T.V) : TreeRel X T i (FreeAlgebra.ι ℤ (.inr ⟨v, 1⟩)) 1
  | vertexAdd (v : T.V) (a b : (i v).D) : TreeRel X T i (FreeAlgebra.ι ℤ (.inr ⟨v, a + b⟩))
      (FreeAlgebra.ι ℤ (.inr ⟨v, a⟩) + FreeAlgebra.ι ℤ (.inr ⟨v, b⟩))
  | vertexMul (v : T.V) (a b : (i v).D) : TreeRel X T i (FreeAlgebra.ι ℤ (.inr ⟨v, a * b⟩))
      (FreeAlgebra.ι ℤ (.inr ⟨v, a⟩) * FreeAlgebra.ι ℤ (.inr ⟨v, b⟩))
  | restrict (v : T.V) (s : X.sub (MulAction.stabilizer G v)) :
      TreeRel X T i (FreeAlgebra.ι ℤ (.inr ⟨v, (i v).map s⟩)) (FreeAlgebra.ι ℤ (.inl s))
  | conj (g : G) (v : T.V) (φ : (i v).D ≃+* (i (g • v)).D)
      (hφ : ∀ (s : X.sub (MulAction.stabilizer G v)) (s' : X.sub (MulAction.stabilizer G (g • v))),
        (s' : X.R) = X.unit g * s * (X.unit g)⁻¹ → φ ((i v).map s) = (i (g • v)).map s')
      (d : (i v).D) :
      TreeRel X T i (FreeAlgebra.ι ℤ (.inl (X.unit g)) * FreeAlgebra.ι ℤ (.inr ⟨v, d⟩) *
          FreeAlgebra.ι ℤ (.inl ((X.unit g)⁻¹ : X.Rˣ))) (FreeAlgebra.ι ℤ (.inr ⟨g • v, φ d⟩))

def treeRing (X : CrossedProduct K G) (T : TreeAction G)
    (i : ∀ v : T.V, DivRep (X.sub (MulAction.stabilizer G v))) : Type u :=
  RingQuot (X.TreeRel T i)

instance (X : CrossedProduct K G) (T : TreeAction G)
    (i : ∀ v : T.V, DivRep (X.sub (MulAction.stabilizer G v))) : Ring (X.treeRing T i) :=
  inferInstanceAs (Ring (RingQuot (X.TreeRel T i)))

def treeRingOf (X : CrossedProduct K G) (T : TreeAction G)
    (i : ∀ v : T.V, DivRep (X.sub (MulAction.stabilizer G v))) : X.R →+* X.treeRing T i where
  toFun a := RingQuot.mkRingHom (X.TreeRel T i) (FreeAlgebra.ι ℤ (.inl a))
  map_zero' := (RingQuot.mkRingHom_rel TreeRel.zero).trans (map_zero _)
  map_one' := (RingQuot.mkRingHom_rel TreeRel.one).trans (map_one _)
  map_add' a b := (RingQuot.mkRingHom_rel (TreeRel.add a b)).trans (map_add _ _ _)
  map_mul' a b := (RingQuot.mkRingHom_rel (TreeRel.mul a b)).trans (map_mul _ _ _)

def treeRep (X : CrossedProduct K G) (T : TreeAction G)
    (i : ∀ v : T.V, DivRep (X.sub (MulAction.stabilizer G v)))
    (U : DivRep (X.treeRing T i)) : DivRep (X.sub ⊤) :=
  U.comp ((X.treeRingOf T i).comp (X.sub ⊤).subtype)

end CrossedProduct

def IsLeftCoherent (R : Type*) [Ring R] : Prop :=
  ∀ I : Ideal R, I.FG → Module.FinitePresentation R I

def IsCoherent (R : Type*) [Ring R] : Prop :=
  IsLeftCoherent R ∧ IsLeftCoherent Rᵐᵒᵖ

noncomputable def innerRank {R ι κ : Type*} [Ring R] (A : Matrix ι κ R) : ℕ :=
  sInf {r | ∃ (P : Matrix ι (Fin r) R) (Q : Matrix (Fin r) κ R), A = P * Q}

def IsSylvesterDomain (R : Type*) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ (m n p : ℕ) (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R),
    A * B = 0 → innerRank A + innerRank B ≤ n

noncomputable def blockRank {D : Type*} [DivisionRing D] {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) (Matrix (Fin d) (Fin d) D)) : ℕ :=
  Module.finrank Dᵐᵒᵖ (Submodule.span Dᵐᵒᵖ
    (Set.range fun j : Fin n × Fin d => fun i : Fin m × Fin d => A i.1 j.1 i.2 j.2))

inductive EdgePath {V E : Type u} (s t : E → V) : V → V → Type u
  | nil (x : V) : EdgePath s t x x
  | edge (e : E) : EdgePath s t (s e) (t e)
  | reverse {x y : V} : EdgePath s t x y → EdgePath s t y x
  | append {x y z : V} : EdgePath s t x y → EdgePath s t y z → EdgePath s t x z

namespace EdgePath

variable {V E : Type u} {s t : E → V}

def word {x y : V} : EdgePath s t x y → FreeGroup E
  | .nil _ => 1
  | .edge e => FreeGroup.of e
  | .reverse a => a.word⁻¹
  | .append a b => a.word * b.word

def edges {x y : V} : EdgePath s t x y → Set E
  | .nil _ => ∅
  | .edge e => {e}
  | .reverse a => a.edges
  | .append a b => a.edges ∪ b.edges

end EdgePath

structure PolygonalComplex where
  V : Type u
  E : Type u
  D : Type u
  source : E → V
  target : E → V
  start : D → V
  boundary : ∀ d, EdgePath source target (start d) (start d)

namespace PolygonalComplex

variable (X : PolygonalComplex.{u})

abbrev Path := EdgePath X.source X.target

def relations (S : Set X.D) : Subgroup (FreeGroup X.E) :=
  Subgroup.normalClosure ((fun d => (X.boundary d).word) '' S)

instance (S : Set X.D) : (X.relations S).Normal := by
  unfold relations
  infer_instance

abbrev Presentation (S : Set X.D) := FreeGroup X.E ⧸ X.relations S

def projection (S : Set X.D) := QuotientGroup.mk' (X.relations S)

def loops (S : Set X.D) (x : X.V) : Subgroup (X.Presentation S) where
  carrier := {g | ∃ p : X.Path x x, X.projection S p.word = g}
  one_mem' := ⟨.nil x, map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p.append q, map_mul _ _ _⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p.reverse, map_inv _ _⟩

abbrev FundamentalGroup (x : X.V) := ↥(X.loops Set.univ x)

def IsReducible : Prop :=
  ∀ S : Set X.D, S.Nonempty → ∃ d ∈ S, ∃ e ∈ (X.boundary d).edges,
    (∀ a ∈ S \ {d}, e ∉ (X.boundary a).edges) ∧
    ∀ (y : X.V) (p : X.Path (X.start d) y) (q : X.Path y y), e ∉ q.edges →
      X.projection (S \ {d}) (X.boundary d).word ≠
        X.projection (S \ {d}) (p.word * q.word * p.word⁻¹)

def HasNoProperPowers : Prop :=
  ∀ (d : X.D) (p : X.Path (X.start d) (X.start d)) (n : ℕ), 2 ≤ n →
    X.projection {d}ᶜ (X.boundary d).word ≠ X.projection {d}ᶜ p.word ^ n

end PolygonalComplex

noncomputable def freeScalarExtension {R S I J : Type u} [Ring R] [Ring S] (φ : R →+* S)
    (g : (I →₀ R) →ₗ[R] (J →₀ R)) : (I →₀ S) →ₗ[S] (J →₀ S) :=
  Finsupp.linearCombination S fun i => (g (Finsupp.single i 1)).mapRange φ (map_zero φ)

def HasRightFlatDimensionLEOne {R D : Type u} [Ring R] [DivisionRing D] (φ : R →+* D) : Prop :=
  ∀ (I J L : Type u) (g : (I →₀ R) →ₗ[R] (J →₀ R)) (f : (J →₀ R) →ₗ[R] (L →₀ R)),
    g.range = f.ker → (freeScalarExtension φ g).ker =
      Submodule.span D ((fun x : I →₀ R => x.mapRange φ (map_zero φ)) '' (g.ker : Set _))

open CrossedProduct MulAction

/-- R0515 Hughes-free division rings of graphs of groups with arbitrary edge groups: let a locally
  indicable group G act on a tree without inversions and let K ∗ G be a crossed product of a
  division ring K with G whose restrictions to the vertex stabilisers have Hughes-free division
  rings. For any choice of these division rings D_v, their coproduct with K ∗ G, amalgamated over
  the vertex crossed products and subject to u D_v u⁻¹ = D_{gv} for every homogeneous unit u of
  degree g, has a universal division ring of fractions, and every such division ring is a
  Hughes-free division ring of K ∗ G. Hence a group acting on a tree without inversions with
  Hughes-free embeddable vertex stabilisers is Hughes-free embeddable if and only if it is locally
  indicable, and a locally indicable group acting on a tree without inversions whose vertex
  stabilisers have only Hughes-free embeddable subgroups has only Hughes-free embeddable subgroups
  -/
def TreeCombination : Prop :=
  (∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
    IsLocallyIndicable G → (∀ v, X.IsHughesFree _ (i v)) →
      (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal → X.IsHughesFree ⊤ (X.treeRep T i U)) ∧
  (∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v : T.V, IsHughesFreeEmbeddable (stabilizer G v)) →
      (IsHughesFreeEmbeddable G ↔ IsLocallyIndicable G)) ∧
  ∀ (G : Type u) [Group G] (T : TreeAction G), IsLocallyIndicable G →
    (∀ v : T.V, IsHereditarilyHughesFreeEmbeddable (stabilizer G v)) →
      IsHereditarilyHughesFreeEmbeddable G

/-- R0516 Local indicability and Lewin groups for graphs of groups with locally cyclic edge groups:
  let G act on a tree without inversions with locally cyclic edge stabilisers. If all vertex
  stabilisers are locally indicable, so is G. If all vertex stabilisers are Lewin groups for
  arbitrary crossed products with division rings, so is G -/
def LocallyCyclicEdgeCombination : Prop :=
  ∀ (G : Type u) [Group G] (T : TreeAction G),
    (∀ v w : T.V, T.graph.Adj v w → IsLocallyCyclic ↥(stabilizer G v ⊓ stabilizer G w)) →
      ((∀ v : T.V, IsLocallyIndicable (stabilizer G v)) → IsLocallyIndicable G) ∧
      ((∀ v : T.V, IsLewin (stabilizer G v)) → IsLewin G)

/-- R0517 Hughes-free division rings of one-relator products: let A and B be groups, w ∈ A ∗ B
  neither conjugate into a factor nor a proper power and G = (A ∗ B)/⟨⟨w⟩⟩. If A and B are locally
  indicable, then for every subgroup L of G every crossed product of L with a division ring whose
  restrictions to the intersections of L with conjugates of the factor images have Hughes-free
  division rings has a Hughes-free division ring. If A and B are Hughes-free embeddable, so is G. If
  all subgroups of A and B are Hughes-free embeddable, then for every integer n ≥ 1 a subgroup of (A
  ∗ B)/⟨⟨wⁿ⟩⟩ has only Hughes-free embeddable subgroups if and only if it is torsion-free -/
def OneRelatorProducts : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
    (∀ a : A, ¬ IsConj w (Monoid.Coprod.inl a)) →
    (∀ b : B, ¬ IsConj w (Monoid.Coprod.inr b)) →
    (∀ (z : Monoid.Coprod A B) (n : ℕ), 2 ≤ n → w ≠ z ^ n) →
    (IsLocallyIndicable A → IsLocallyIndicable B →
      let N := Subgroup.normalClosure {w}
      let q := QuotientGroup.mk' N
      ∀ (L : Subgroup (Monoid.Coprod A B ⧸ N)) (K : Type u) [DivisionRing K]
        (X : CrossedProduct K L),
        (∀ g, X.HasHughesFree (((MulAut.conj g).toMonoidHom.comp
          (q.comp (Monoid.Coprod.inl : A →* Monoid.Coprod A B))).range.comap L.subtype)) →
        (∀ g, X.HasHughesFree (((MulAut.conj g).toMonoidHom.comp
          (q.comp (Monoid.Coprod.inr : B →* Monoid.Coprod A B))).range.comap L.subtype)) →
        X.HasHughesFree ⊤) ∧
    (IsHughesFreeEmbeddable A → IsHughesFreeEmbeddable B →
      IsHughesFreeEmbeddable (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w})) ∧
    (IsHereditarilyHughesFreeEmbeddable A → IsHereditarilyHughesFreeEmbeddable B →
      ∀ n : ℕ, 0 < n → ∀ H : Subgroup (Monoid.Coprod A B ⧸ Subgroup.normalClosure {w ^ n}),
        IsHereditarilyHughesFreeEmbeddable H ↔ IsTorsionFreeGroup H)

/-- R0518 Hughes-free division rings and coherence over every field for groups of reducible
  two-complexes: for a polygonal two-complex without proper powers whose subcomplexes containing the
  1-skeleton and finitely many disks are reducible, every subgroup of its fundamental group at every
  vertex is Hughes-free embeddable. For a reducible polygonal two-complex without proper powers with
  finitely many disks, every subgroup H of its fundamental group at a vertex and every field k, the
  group algebra k[H] is left and right coherent and has a Linnell division ring, and every Linnell
  division ring of k[H] has right flat dimension at most one. For fundamental groups A and B of two
  such complexes, w ∈ A ∗ B neither conjugate into a factor nor a proper power and an integer n ≥ 1
  such that w has order n in some finite quotient of (A ∗ B)/⟨⟨wⁿ⟩⟩, the group algebra over every
  field of every subgroup of (A ∗ B)/⟨⟨wⁿ⟩⟩ is left and right coherent -/
def ReducibleComplexes : Prop :=
  (∀ X : PolygonalComplex.{u}, X.HasNoProperPowers →
    (∀ S : Set X.D, S.Finite → S.Nonempty → ∃ d ∈ S, ∃ e ∈ (X.boundary d).edges,
      (∀ a ∈ S \ {d}, e ∉ (X.boundary a).edges) ∧
      ∀ (y : X.V) (p : X.Path (X.start d) y) (q : X.Path y y), e ∉ q.edges →
        X.projection (S \ {d}) (X.boundary d).word ≠
          X.projection (S \ {d}) (p.word * q.word * p.word⁻¹)) →
    ∀ x : X.V, IsHereditarilyHughesFreeEmbeddable (X.FundamentalGroup x)) ∧
  (∀ (X : PolygonalComplex.{u}) [Finite X.D], X.IsReducible → X.HasNoProperPowers →
    ∀ (x : X.V) (H : Subgroup (X.FundamentalGroup x)) (k : Type u) [Field k],
      IsCoherent (MonoidAlgebra k H) ∧
      (∃ (D : Type u) (_ : DivisionRing D) (φ : MonoidAlgebra k H →+* D),
        Function.Injective φ ∧ Subfield.closure (Set.range φ) = ⊤ ∧
        ∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
          (∀ i j, g i * (g j)⁻¹ ∈ L → i = j) →
          LinearIndependent
            (Subfield.closure (Set.range fun t : L × k => φ (MonoidAlgebra.single t.1.val t.2)))
            (fun i => φ (MonoidAlgebra.single (g i) 1))) ∧
      ∀ (D : Type u) [DivisionRing D] (φ : MonoidAlgebra k H →+* D),
        Function.Injective φ → Subfield.closure (Set.range φ) = ⊤ →
        (∀ (L : Subgroup H) (n : ℕ) (g : Fin n → H),
          (∀ i j, g i * (g j)⁻¹ ∈ L → i = j) →
          LinearIndependent
            (Subfield.closure (Set.range fun t : L × k => φ (MonoidAlgebra.single t.1.val t.2)))
            (fun i => φ (MonoidAlgebra.single (g i) 1))) →
        HasRightFlatDimensionLEOne φ) ∧
  ∀ (X Y : PolygonalComplex.{u}) [Finite X.D] [Finite Y.D], X.IsReducible →
    X.HasNoProperPowers → Y.IsReducible → Y.HasNoProperPowers → ∀ (x : X.V) (y : Y.V),
    let A := X.FundamentalGroup x
    let B := Y.FundamentalGroup y
    ∀ w : Monoid.Coprod A B, (∀ a : A, ¬ IsConj w (Monoid.Coprod.inl a)) →
    (∀ b : B, ¬ IsConj w (Monoid.Coprod.inr b)) →
    (∀ z : Monoid.Coprod A B, ∀ n : ℕ, 2 ≤ n → w ≠ z ^ n) →
    ∀ n : ℕ, 0 < n →
    let G := Monoid.Coprod A B ⧸ Subgroup.normalClosure {w ^ n}
    (∃ (F : Type) (_ : Group F) (_ : Finite F) (q : G →* F),
      Function.Surjective q ∧ orderOf (q (QuotientGroup.mk w)) = n) →
    ∀ (H : Subgroup G) (k : Type u) [Field k], IsCoherent (MonoidAlgebra k H)

/-- R0519 Hughes-free division rings of torsion-free one-relator groups and coherence of one-relator
  group algebras over every field: every subgroup of a torsion-free one-relator group on any
  generating set is Hughes-free embeddable, and for every one-relator group G, every subgroup H of G
  and every field k the group algebra k[H] is left and right coherent -/
def OneRelatorGroups : Prop :=
  ∀ (ι : Type u) (r : FreeGroup ι),
    (IsTorsionFreeGroup (FreeGroup ι ⧸ Subgroup.normalClosure {r}) →
      IsHereditarilyHughesFreeEmbeddable (FreeGroup ι ⧸ Subgroup.normalClosure {r})) ∧
    ∀ (H : Subgroup (FreeGroup ι ⧸ Subgroup.normalClosure {r})) (k : Type u) [Field k],
      IsCoherent (MonoidAlgebra k H)

/-- R0520 Linnell division rings in all characteristics for groups acting on trees: let G act on a
  tree without inversions and suppose every finitely generated subgroup of G has a locally indicable
  subgroup of finite index. Let K ∗ G be a crossed product of a division ring K with G, with
  distinguished units u_g. Allow torsion in the Linnell condition. Then K ∗ G has a Linnell division
  ring, unique up to unique isomorphism over K ∗ G, if and only if its restriction K ∗ G_v to each
  vertex stabiliser G_v has a Linnell division ring. For any choice of these rings D_v, the
  coproduct R of K ∗ G and the D_v amalgamated over the K ∗ G_v, with u_g D_v u_g⁻¹ = D_{gv}, is a
  Sylvester domain with a universal division ring of fractions. Every such division ring D is
  Linnell over K ∗ G. For every m × n matrix A over R, rank_D A equals its inner rank and rank_B
  ρ(A) ≤ d rank_D A for every division ring B, d ∈ ℕ and unital ring homomorphism ρ : R → M_d(B),
  viewing ρ(A) as an md × nd matrix. For every N ≤ G and finite right transversal T of N in G, the
  u_t for t ∈ T form a left basis of D over the division closure of K ∗ N -/
def LinnellTreeDescent : Prop :=
  ∀ (G K : Type u) [Group G] [DivisionRing K] (T : TreeAction G) (X : CrossedProduct K G),
    (∀ M : Subgroup G, M.FG → ∃ N : Subgroup M, N.FiniteIndex ∧ IsLocallyIndicable N) →
    (X.HasUniqueLinnell ↔
      ∀ v : T.V, ∃ j : DivRep (X.sub (stabilizer G v)), X.IsLinnell _ j) ∧
    ∀ i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)), (∀ v, X.IsLinnell _ (i v)) →
      IsSylvesterDomain (X.treeRing T i) ∧ (∃ U : DivRep (X.treeRing T i), U.IsUniversal) ∧
      ∀ U : DivRep (X.treeRing T i), U.IsUniversal →
        X.IsLinnell ⊤ (X.treeRep T i U) ∧
        (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (X.treeRing T i)),
          rightRank (A.map U.map) = innerRank A ∧
          ∀ (B : Type u) [DivisionRing B] (d : ℕ) (ρ : X.treeRing T i →+* Matrix (Fin d) (Fin d) B),
            blockRank (A.map ρ) ≤ d * rightRank (A.map U.map)) ∧
        ∀ (N : Subgroup G) (ι : Type u) [Finite ι] (s : ι → G),
          (∀ g : G, ∃ a, g * (s a)⁻¹ ∈ N) → (∀ a b, s a * (s b)⁻¹ ∈ N → a = b) →
          LinearIndependent (X.coefficientField (X.treeRep T i U) N)
            (fun a => (X.treeRep T i U).map (X.subUnit ⊤ ⟨s a, Subgroup.mem_top _⟩)) ∧
          Submodule.span (X.coefficientField (X.treeRep T i U) N)
            (Set.range fun a => (X.treeRep T i U).map (X.subUnit ⊤ ⟨s a, Subgroup.mem_top _⟩)) =
            ⊤

end B0192

namespace B0192

open Filter Topology B0096

universe u v

def HasHomologyGrowth (p : ℕ) [Fact p.Prime] {G : Type} [Group G]
    (c : ℕ → Subgroup G) (l : ℝ) (m : ℕ) : Prop :=
  IsResidualChain c ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧
    Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index) atTop (𝓝 l) ∧
    Tendsto (fun j => (groupBetti (ZMod p) (c j) 3 : ℝ) / (c j).index) atTop (𝓝 (m + l))

/-- R0521 Mod p homology growth of compact special groups with arbitrarily large gaps and limits
  accumulating at the smaller chain, with every subgroup Hughes-free embeddable, sharpening R0387
  and R0224: for every prime p and every real number b there are a connected compact nonpositively
  curved A-special cube complex X of dimension 5 with fundamental group G, all of whose subgroups
  are Hughes-free embeddable, descending chains (G_j), (G′_j) of normal subgroups of G of p-power
  index with trivial intersection and G′_j ≤ G_j, a real number λ > b and μ ∈ ℕ such that dim
  H_4(G_j; F_p)/[G : G_j] → λ, dim H_4(G′_j; F_p)/[G : G′_j] → 0, dim H_3(G_j; F_p)/[G : G_j] → μ +
  λ and dim H_3(G′_j; F_p)/[G : G′_j] → μ, and such chains (G⁽ⁱ⁾_j) for i ∈ ℕ with G′_j ≤ G⁽ⁱ⁺¹⁾_j ≤
  G⁽ⁱ⁾_j ≤ G_j and G⁽ⁱ⁾_j = G′_j for j ≤ i and real numbers t_i > 0 with t_i → 0 such that dim
  H_4(G⁽ⁱ⁾_j; F_p)/[G : G⁽ⁱ⁾_j] → t_i and dim H_3(G⁽ⁱ⁾_j; F_p)/[G : G⁽ⁱ⁾_j] → μ + t_i -/
def SpecialChainAccumulation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (b : ℝ), ∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧
    X.IsCompact ∧ X.IsConnected ∧ X.HasDimension 5 ∧ ∃ (G : Type) (_ : Group G),
      Nonempty (G ≃* X.FundamentalGroup v) ∧
      IsHereditarilyHughesFreeEmbeddable (ULift.{v} G) ∧
      ∃ (c w : ℕ → Subgroup G) (l : ℝ) (m : ℕ), b < l ∧ w ≤ c ∧
        HasHomologyGrowth p c l m ∧ HasHomologyGrowth p w 0 m ∧
        ∃ (d : ℕ → ℕ → Subgroup G) (t : ℕ → ℝ), Antitone d ∧ (∀ i j, j ≤ i → d i j = w j) ∧
          Tendsto t atTop (𝓝 0) ∧
          ∀ i, w ≤ d i ∧ d i ≤ c ∧ 0 < t i ∧ HasHomologyGrowth p (d i) (t i) m

end B0192
