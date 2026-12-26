module

public import B0047.Statements.Main
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0140

open B0047

open scoped Classical in
noncomputable def subgroupState {κ : Type} {q : ℕ} (C : AddSubgroup (κ → ZMod q))
    (x : κ → Fin q) : ℂ :=
  if (fun i => ((x i : ℕ) : ZMod q)) ∈ C then ((Real.sqrt (Nat.card C) : ℝ) : ℂ)⁻¹ else 0

noncomputable def siteEntropy {κ V : Type} [Fintype κ] [DecidableEq κ] [DecidableEq V] {q : ℕ}
    (place : κ → V) (ψ : (κ → Fin q) → ℂ) (U : Finset V) : ℝ :=
  entropy (Finset.univ.filter fun r => place r ∈ U) ψ / Real.log q

def siteLabelWeight {L : Type} [DecidableEq L] (c : ℝ) : Option L ⊕ L → Option L ⊕ L → ℝ
  | .inl (some x), .inr y => if x = y then c else 0
  | .inr y, .inl (some x) => if x = y then c else 0
  | _, _ => 0

def IsSymTable {L : Type} [Fintype L] [DecidableEq L] (t : Finset L → ℝ) : Prop :=
  t ∅ = 0 ∧ ∀ X, t Xᶜ = t X

abbrev Label (k : ℕ) := Fin (k + 7)

def labelSet (k : ℕ) (s : Finset ℕ) : Finset (Label k) :=
  Finset.univ.filter fun p => p.val ∈ s

def familyA (k : ℕ) : Finset (Label k) :=
  Finset.univ.filter fun p => p.val = 2 ∨ (7 ≤ p.val ∧ p.val % 2 = 1)

def familyB (k : ℕ) : Finset (Label k) :=
  Finset.univ.filter fun p => p.val = 3 ∨ (8 ≤ p.val ∧ p.val % 2 = 0)

def familyZ (k t : ℕ) : Finset (Label k) :=
  Finset.univ.filter fun p => p.val = 4 ∨ p.val = 5 ∨ (7 + 2 * t ≤ p.val ∧ p.val % 2 = 1)

def familyP (k t : ℕ) : Finset (Label k) :=
  Finset.univ.filter fun p => p.val = 3 ∨ (8 ≤ p.val ∧ p.val < 8 + 2 * t ∧ p.val % 2 = 0)

def familyLeft (k : ℕ) : List (ℕ × Finset (Label k)) :=
  [(2, labelSet k {1, 4} ∪ familyB k), (1, labelSet k {1, 6} ∪ familyB k),
      (3, labelSet k {1, 4, 5}), (2, labelSet k {1, 4, 6}), (1, labelSet k {4, 6} ∪ familyA k),
      (1, labelSet k {4, 6} ∪ familyB k), (1, labelSet k {5, 6} ∪ familyB k),
      (2, labelSet k {1, 5, 6} ∪ familyA k), (1, labelSet k {4, 5} ∪ familyA k),
      (1, familyZ k 0 ∪ labelSet k {6}),
      (if k % 2 = 1 then 2 else 3, labelSet k {4, 5} ∪ familyB k)] ++
    (List.range ((k + 1) / 2)).map (fun s => (1, familyZ k s ∪ familyP k s)) ++
    (List.range (k / 2)).map (fun s => (1, familyZ k (s + 1) ∪ familyP k s ∪ labelSet k {6}))

def familyRight (k : ℕ) : List (ℕ × Finset (Label k)) :=
  [(1, familyA k), (2, labelSet k {1, 4}), (1, labelSet k {1, 5}), (2, labelSet k {1, 6}),
      (2, labelSet k {4} ∪ familyB k), (1, labelSet k {5} ∪ familyB k),
      (1, labelSet k {6} ∪ familyB k), (1, labelSet k {4, 6}),
      (1, labelSet k {5, 6} ∪ familyA k), (2, labelSet k {1, 4, 5} ∪ familyB k),
      (1, labelSet k {1, 4, 6} ∪ familyB k), (2, labelSet k {1, 4, 5, 6} ∪ familyA k),
      (2, labelSet k {4, 5}), (1, familyZ k 0)] ++
    (List.range (k / 2)).map (fun s => (1, familyZ k (s + 1) ∪ familyP k s)) ++
    (List.range ((k + 1) / 2)).map (fun s => (1, familyZ k s ∪ familyP k s ∪ labelSet k {6})) ++
    [(if k % 2 = 0 then 1 else 0, labelSet k {4, 5, 6} ∪ familyB k)]

def evalTerms {L : Type} (t : Finset L → ℝ) (l : List (ℕ × Finset L)) : ℝ :=
  (l.map fun e => (e.1 : ℝ) * t e.2).sum

def familyF (k : ℕ) (t : Finset (Label k) → ℝ) : ℝ :=
  evalTerms t (familyLeft k) - evalTerms t (familyRight k)

namespace Statements

/-- R0342 The boundary failure of R0104 occurs for every n ≥ 6 parties, with every grouping of the n
  + 2 bulk sites a min-cut table: for every k ≥ 0, with n = 6 + k, the labels 0, 1, …, n, A = {2} ∪
  {7, 9, …}, B = {3} ∪ {8, 10, …}, Z_t = {4, 5} ∪ {7 + 2s : s ≥ t} and P_t = {3} ∪ {8 + 2s : s < t}
  (labels only), juxtaposition for union, [·] for the indicator and F_n(t) = 2t(14B) + t(16B) +
  3t(145) + 2t(146) + t(46A) + t(46B) + t(56B) + 2t(156A) + t(45A) + t(Z_0 6) + (3 − [k odd])t(45B)
  + Σ_{s<⌈k/2⌉} t(Z_sP_s) + Σ_{s<⌊k/2⌋} t(Z_{s+1}P_s 6) − t(A) − 2t(14) − t(15) − 2t(16) − 2t(4B) −
  t(5B) − t(6B) − t(46) − t(56A) − 2t(145B) − t(146B) − 2t(1456A) − 2t(45) − t(Z_0) − Σ_{s<⌊k/2⌋}
  t(Z_{s+1}P_s) − Σ_{s<⌈k/2⌉} t(Z_sP_s 6) − [k even]t(456B) for tables t on the sets of labels, F_n
  ≥ 0 is an n-party holographic entropy inequality, and there are a prime p, a finite set of
  registers each placed at one of the n + 2 sites, which are a site x′ for each label x and one
  further site g, a subgroup C of (ℤ/p)^registers and a real c ≥ 0 such that, with h(U) the base-p
  von Neumann entropy of the marginal on the registers at the sites in U of the uniform
  superposition over C, for every map φ from the sites to the labels the table S ↦ h(φ⁻¹(S)) is the
  table of min-cut entropies of a graph with nonnegative edge weights and the labels as boundary
  vertices, the boundary table H(S), the minimum over sets W of sites of h(W) plus the weight of the
  edge cut of W ∪ S in the graph on the sites and the labels joining each site x′ to the label x
  with weight c, has F_n(H) = −3, and H is the base-p von Neumann entropy table of the uniform
  superposition over a subgroup of (ℤ/p)^R′ for a finite set R′ of registers each placed at a label
  -/
def AllPartyBoundaryViolation : Prop :=
  ∀ k : ℕ, IsHolographicEntropyInequality (familyF k) ∧
    ∃ (p : ℕ) (_ : p.Prime) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (place : κ → Option (Label k)) (C : AddSubgroup (κ → ZMod p)) (c : ℝ),
    0 ≤ c ∧
    (∀ φ : Option (Label k) → Label k, IsMinCutTable fun S =>
        siteEntropy place (subgroupState C) (Finset.univ.filter fun v => φ v ∈ S)) ∧
    familyF k (minGeneralizedEntropy (siteLabelWeight c) (siteEntropy place (subgroupState C))) =
      -3 ∧
    ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (place' : κ' → Label k)
        (C' : AddSubgroup (κ' → ZMod p)), ∀ S,
      minGeneralizedEntropy (siteLabelWeight c) (siteEntropy place (subgroupState C)) S =
        siteEntropy place' (subgroupState C') S

end Statements

end B0140
