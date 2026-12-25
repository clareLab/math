module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace B0113

open Finset

abbrev Word (Ω : Type) := Ω → Bool

def distOff {Ω : Type} [Fintype Ω] [DecidableEq Ω] (S : Finset Ω) (x z : Word Ω) : ℕ :=
  (univ.filter fun i => i ∉ S ∧ x i ≠ z i).card

def Robust {Ω : Type} [Fintype Ω] [DecidableEq Ω] (f : Word Ω → Bool) (h r : ℕ) : Prop :=
  ∀ S : Finset Ω, S.card ≤ h → ∀ b : Bool, ∃ z : Word Ω, ∀ x, distOff S x z ≤ r → f x = b

def DependsOn {Ω : Type} (f : Word Ω → Bool) (U : Finset Ω) : Prop :=
  ∀ x y : Word Ω, (∀ i ∈ U, x i = y i) → f x = f y

def override {Ω : Type} [DecidableEq Ω] (G : Finset Ω) (w : G → Bool) (x : Word Ω) : Word Ω :=
  fun i => if h : i ∈ G then w ⟨i, h⟩ else x i

inductive DTree (Ω : Type) where
  | leaf : Bool → DTree Ω
  | query : Ω → (Bool → DTree Ω) → DTree Ω

def DTree.eval {Ω : Type} : DTree Ω → Word Ω → Bool
  | .leaf b, _ => b
  | .query i k, x => (k (x i)).eval x

def DTree.cost {Ω : Type} : DTree Ω → Word Ω → ℕ
  | .leaf _, _ => 0
  | .query i k, x => (k (x i)).cost x + 1

def Batched {Ω : Type} [DecidableEq Ω] : ℕ → ℕ → (Word Ω → Bool) → Prop
  | 0, q, f => ∃ U : Finset Ω, U.card ≤ q ∧ DependsOn f U
  | k + 1, q, f => ∃ G : Finset Ω, G.card ≤ q ∧
      ∀ w : G → Bool, Batched k (q - G.card) (fun x => f (override G w x))

def Feasible (R h r N : ℕ) : Prop :=
  ∃ f : Word (Fin N) → Bool, Batched (R - 1) (h + 2 * r + 1) f ∧ Robust f h r

abbrev Tri (q : ℕ) := (i : Fin q) × Fin (i.val + 1)

def triangleTreeFrom (q : ℕ) : ℕ → (i : Fin q) → Fin (i.val + 1) → DTree (Tri q)
  | 0, i, j => .query ⟨i, j⟩ .leaf
  | n + 1, i, j => .query ⟨i, j⟩ fun b =>
      if h : i.val + 1 < q then
        triangleTreeFrom q n ⟨i.val + 1, h⟩ ⟨j.val + b.toNat, by
          have := j.isLt
          cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩
      else .leaf b

def triangleTree (q : ℕ) : DTree (Tri q) :=
  if h : 0 < q then triangleTreeFrom q (q - 1) ⟨0, h⟩ ⟨0, by simp⟩ else .leaf false

namespace Statements

/-- R0263 Robust functions need 2(h + r) + 1 non-adaptive queries and h + 2r + 1 adaptive queries:
  for every finite set Ω and all h, r, q ∈ ℕ, where f : {0,1}^Ω → {0,1} is (h,r)-robust when for
  every S ⊆ Ω with |S| ≤ h and every bit b some word z has f(x) = b for every word x that differs
  from z in at most r coordinates outside S, some (h,r)-robust f depends only on the coordinates in
  some U ⊆ Ω with |U| ≤ q iff 2(h + r) + 1 ≤ min(q, |Ω|), every decision tree on {0,1}^Ω that makes
  at most q queries on every word and computes an (h,r)-robust function has h + 2r + 1 ≤ q, and if
  h + 2^h(2r + 1) ≤ |Ω|, some decision tree on {0,1}^Ω that makes at most h + 2r + 1 queries on
  every word computes an (h,r)-robust function; and for every n ≥ 1, on the n(n + 1)/2 coordinates
  (i, j) with 0 ≤ j ≤ i < n, the decision tree that queries (0, 0), moves from (i, j) to (i + 1,
  j + b) after reading the bit b and outputs the bit read in row n − 1 makes exactly n queries on
  every word and computes an (n − 1, 0)-robust function -/
def RobustQueryCost : Prop :=
  (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (h r q : ℕ),
    ((∃ (U : Finset Ω) (f : Word Ω → Bool), U.card ≤ q ∧ DependsOn f U ∧ Robust f h r) ↔
      2 * (h + r) + 1 ≤ min q (Fintype.card Ω)) ∧
    (∀ t : DTree Ω, (∀ x, t.cost x ≤ q) → Robust t.eval h r → h + 2 * r + 1 ≤ q) ∧
    (h + 2 ^ h * (2 * r + 1) ≤ Fintype.card Ω →
      ∃ t : DTree Ω, (∀ x, t.cost x ≤ h + 2 * r + 1) ∧ Robust t.eval h r)) ∧
  ∀ n : ℕ, 1 ≤ n → (∀ x, (triangleTree n).cost x = n) ∧ Robust (triangleTree n).eval (n - 1) 0 ∧
    2 * Fintype.card (Tri n) = n * (n + 1)

/-- R0264 Robust functions in two batches of h + 2r + 1 queries need h + 2^h(2r + 1) coordinates:
  for every finite set Ω and all h, r ∈ ℕ, some (h,r)-robust f : {0,1}^Ω → {0,1} (as in R0263) lies
  in B_2(h + 2r + 1) iff h + 2^h(2r + 1) ≤ |Ω|, where f ∈ B_1(q) when f depends only on the
  coordinates in some set of at most q coordinates, and f ∈ B_{k+1}(q) for k ≥ 1 when some G ⊆ Ω
  with |G| ≤ q has x ↦ f(x[G←w]) in B_k(q − |G|) for every w ∈ {0,1}^G, x[G←w] being x with its
  coordinates in G replaced by w; and if h ≥ 1, then for every (h,r)-robust f, every G ⊆ Ω and all
  V_w ⊆ Ω (w ∈ {0,1}^G) such that |G| + |V_w| ≤ h + 2r + 1 and x ↦ f(x[G←w]) depends only on the
  coordinates in V_w for every w, |G| = h, |V_w| = 2r + 1 and V_w ∩ G = ∅ for every w, and
  V_w ∩ V_{w'} = ∅ for all w ≠ w' -/
def TwoBatchCoordinates : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (h r : ℕ),
    ((∃ f : Word Ω → Bool, Batched 1 (h + 2 * r + 1) f ∧ Robust f h r) ↔
      h + 2 ^ h * (2 * r + 1) ≤ Fintype.card Ω) ∧
    (0 < h → ∀ f : Word Ω → Bool, Robust f h r →
      ∀ (G : Finset Ω) (V : (G → Bool) → Finset Ω),
        (∀ w, G.card + (V w).card ≤ h + 2 * r + 1) →
        (∀ w, DependsOn (fun x => f (override G w x)) (V w)) →
          G.card = h ∧ (∀ w, (V w).card = 2 * r + 1 ∧ Disjoint (V w) G) ∧
            Pairwise fun w w' => Disjoint (V w) (V w'))

/-- R0265 Least number of coordinates for robust functions with h + 2r + 1 queries in R batches: for
  all R ≥ 2 and h, r ∈ ℕ, the least N such that some (h,r)-robust f : {0,1}^N → {0,1} (as in R0263)
  lies in B_R(h + 2r + 1) (as in R0264) exists, and for M = max(log₂(h + 2r + 2), (h + 1)^(1/(R−1)))
  the least g ∈ ℕ with h + 2r + 2 ≤ 2^g and h + 1 ≤ g^(R−1) satisfies M ≤ g ≤ M + 1,
  g ≤ ⌈log₂ N⌉ + 1 and ⌈log₂ N⌉ ≤ 180000 · 2^(R−2) · g -/
def LeastCoordinatesForBatches : Prop :=
  ∀ R h r : ℕ, 2 ≤ R → ∃ n g : ℕ, IsLeast {N | Feasible R h r N} n ∧
    IsLeast {t | h + 2 * r + 2 ≤ 2 ^ t ∧ h + 1 ≤ t ^ (R - 1)} g ∧
    max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) ≤ g ∧
    (g : ℝ) ≤ max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) + 1 ∧
    g ≤ Nat.clog 2 n + 1 ∧ Nat.clog 2 n ≤ 180000 * 2 ^ (R - 2) * g

/-- R0266 Robust functions with h + 2r + 1 queries in ⌈h/t⌉ + 1 batches on (h + 2r + 1) · 2^O(t)
  coordinates: for all h, r, t ∈ ℕ with t ≥ 64 + ⌈log₂(h + 2r + 2)⌉ there is
  N ≤ (h + 2r + 1) · 2^((2^27 + 2^20)t) such that some (h,r)-robust f : {0,1}^N → {0,1} (as in
  R0263) lies in B_{⌈h/t⌉+1}(h + 2r + 1) (as in R0264) -/
def ManyBatchCoordinates : Prop :=
  ∀ h r t : ℕ, 64 + Nat.clog 2 (h + 2 * r + 2) ≤ t →
    ∃ N, N ≤ (h + 2 * r + 1) * 2 ^ ((2 ^ 27 + 2 ^ 20) * t) ∧
      Feasible ((h + t - 1) / t + 1) h r N

end Statements

end B0113
