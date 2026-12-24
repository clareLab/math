module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace B0096

open CategoryTheory Filter Topology

structure PrecubicalSet where
  cube : ℕ → Type
  face : ∀ {n : ℕ}, Fin (n + 1) → Bool → cube (n + 1) → cube n
  face_face : ∀ {n : ℕ} (i j : Fin (n + 1)) (a b : Bool) (x : cube (n + 2)), i ≤ j →
    face i a (face j.succ b x) = face j b (face i.castSucc a x)

namespace PrecubicalSet

variable (X : PrecubicalSet)

def edgeAt : ∀ {n : ℕ}, X.cube (n + 1) → (Fin (n + 1) → Bool) → Fin (n + 1) → X.cube 1
  | 0, x, _, _ => x
  | n + 1, x, ε, i =>
    if h : i = Fin.last (n + 1) then
      edgeAt (X.face 0 (ε 0) x) (ε ∘ Fin.succ) (i.pred (by rw [h]; exact Fin.last_pos.ne'))
    else
      edgeAt (X.face (Fin.last (n + 1)) (ε (Fin.last (n + 1))) x) (ε ∘ Fin.castSucc)
        (i.castPred h)

def germ {n : ℕ} (x : X.cube (n + 1)) (ε : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    X.cube 1 × Bool :=
  (X.edgeAt x ε i, ε i)

def germVertex (g : X.cube 1 × Bool) : X.cube 0 :=
  X.face 0 g.2 g.1

def IsNonpositivelyCurved : Prop :=
  (∀ (n : ℕ) (x : X.cube (n + 1)) (ε : Fin (n + 1) → Bool), Function.Injective (X.germ x ε)) ∧
  (∀ (n m : ℕ) (x : X.cube (n + 1)) (y : X.cube (m + 1)) (ε : Fin (n + 1) → Bool)
      (δ : Fin (m + 1) → Bool), Set.range (X.germ x ε) = Set.range (X.germ y δ) →
      (⟨n, (x, ε)⟩ : Σ k, X.cube (k + 1) × (Fin (k + 1) → Bool)) = ⟨m, (y, δ)⟩) ∧
  (∀ s : Finset (X.cube 1 × Bool), s.Nonempty →
      (∀ g ∈ s, ∀ h ∈ s, X.germVertex g = X.germVertex h) →
      (∀ g ∈ s, ∀ h ∈ s, g ≠ h →
        ∃ (x : X.cube 2) (ε : Fin 2 → Bool), Set.range (X.germ x ε) = {g, h}) →
      ∃ (n : ℕ) (x : X.cube (n + 1)) (ε : Fin (n + 1) → Bool), Set.range (X.germ x ε) = ↑s)

def IsOpposite (e f : X.cube 1) : Prop :=
  ∃ (x : X.cube 2) (i : Fin 2), X.face i false x = e ∧ X.face i true x = f

def Parallel : X.cube 1 → X.cube 1 → Prop :=
  Relation.EqvGen X.IsOpposite

def IsSpecial : Prop :=
  X.IsNonpositivelyCurved ∧
  (∀ x : X.cube 2, ¬ X.Parallel (X.face 1 false x) (X.face 0 false x)) ∧
  (∀ (e f : X.cube 1) (b : Bool), X.face 0 b e = X.face 0 b f → X.Parallel e f → e = f) ∧
  (∀ (e f : X.cube 1) (b c : Bool), X.face 0 b e = X.face 0 c f → (e, b) ≠ (f, c) →
      (∃ x : X.cube 2, X.Parallel (X.face 1 false x) e ∧ X.Parallel (X.face 0 false x) f) →
      ∃ (x : X.cube 2) (ε : Fin 2 → Bool), Set.range (X.germ x ε) = {(e, b), (f, c)})

def IsCompact : Prop :=
  (∀ n, Finite (X.cube n)) ∧ ∃ d, ∀ n, d < n → IsEmpty (X.cube n)

def HasDimension (d : ℕ) : Prop :=
  Nonempty (X.cube d) ∧ ∀ n, d < n → IsEmpty (X.cube n)

def Vertex : Type :=
  X.cube 0

instance : Quiver X.Vertex :=
  ⟨fun u v => {e : X.cube 1 // X.face 0 false e = u ∧ X.face 0 true e = v}⟩

def vertexObj (v : X.Vertex) : Quiver.FreeGroupoid X.Vertex :=
  (Quiver.FreeGroupoid.of X.Vertex).obj v

def edgeHom (e : X.cube 1) : X.vertexObj (X.face 0 false e) ⟶ X.vertexObj (X.face 0 true e) :=
  (Quiver.FreeGroupoid.of X.Vertex).map (X := X.face 0 false e) (Y := X.face 0 true e) ⟨e, rfl, rfl⟩

theorem face_face_zero (a b : Bool) (x : X.cube 2) :
    X.face 0 a (X.face 1 b x) = X.face 0 b (X.face 0 a x) :=
  X.face_face 0 0 a b x le_rfl

inductive SquareRel : HomRel (Quiver.FreeGroupoid X.Vertex)
  | square (x : X.cube 2) : SquareRel
      (X.edgeHom (X.face 1 false x) ≫
        eqToHom (congrArg X.vertexObj (X.face_face_zero true false x)) ≫
        X.edgeHom (X.face 0 true x))
      (eqToHom (congrArg X.vertexObj (X.face_face_zero false false x)) ≫
        X.edgeHom (X.face 0 false x) ≫
        eqToHom (congrArg X.vertexObj (X.face_face_zero false true x).symm) ≫
        X.edgeHom (X.face 1 true x) ≫
        eqToHom (congrArg X.vertexObj (X.face_face_zero true true x)))

def pointObj (v : X.cube 0) : CategoryTheory.Quotient X.SquareRel :=
  (CategoryTheory.Quotient.functor X.SquareRel).obj (X.vertexObj v)

def FundamentalGroup (v : X.cube 0) : Type :=
  Aut (X.pointObj v)

instance (v : X.cube 0) : Group (X.FundamentalGroup v) :=
  inferInstanceAs (Group (Aut (X.pointObj v)))

def IsConnected : Prop :=
  ∀ u v : X.cube 0, Nonempty (X.pointObj u ⟶ X.pointObj v)

end PrecubicalSet

noncomputable def groupBetti (k : Type) [Field k] {G : Type} [Group G] (H : Subgroup G)
    (q : ℕ) : ℕ :=
  Module.finrank k (groupHomology (Rep.trivial k H k) q)

def IsResidualChain {G : Type*} [Group G] (c : ℕ → Subgroup G) : Prop :=
  (∀ j, (c j).Normal) ∧ (∀ j, (c j).FiniteIndex) ∧ Antitone c ∧ ⨅ j, c j = ⊥

namespace Statements

/-- R0224 Mod p homology growth of compact special groups depends on the chain: for every prime p
  there are a connected compact nonpositively curved cube complex X of dimension 5, special in the
  sense of Haglund and Wise, with fundamental group G and descending chains (G_j), (G′_j) of normal
  subgroups of G of p-power index with trivial intersection and G′_j ≤ G_j such that lim_j dim
  H_4(G_j; F_p)/[G : G_j] > 0 = lim_j dim H_4(G′_j; F_p)/[G : G′_j] and the limits of dim
  H_3(G_j; F_p)/[G : G_j] and dim H_3(G′_j; F_p)/[G : G′_j] exist and differ -/
def ChainDependence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ (X : PrecubicalSet) (v : X.cube 0), X.IsSpecial ∧ X.IsCompact ∧
    X.IsConnected ∧ X.HasDimension 5 ∧ ∃ (G : Type) (_ : Group G),
      Nonempty (G ≃* X.FundamentalGroup v) ∧ ∃ c c' : ℕ → Subgroup G, IsResidualChain c ∧
        IsResidualChain c' ∧ (∀ j, c' j ≤ c j) ∧ (∀ j, ∃ e, (c j).index = p ^ e) ∧
        (∀ j, ∃ e, (c' j).index = p ^ e) ∧
        (∃ L : ℝ, 0 < L ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 4 : ℝ) / (c j).index) atTop (𝓝 L)) ∧
        Tendsto (fun j => (groupBetti (ZMod p) (c' j) 4 : ℝ) / (c' j).index) atTop (𝓝 0) ∧
        ∃ L L' : ℝ, L ≠ L' ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c j) 3 : ℝ) / (c j).index) atTop (𝓝 L) ∧
          Tendsto (fun j => (groupBetti (ZMod p) (c' j) 3 : ℝ) / (c' j).index) atTop (𝓝 L')

end Statements

end B0096
