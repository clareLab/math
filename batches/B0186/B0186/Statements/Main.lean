module

public import B0096.ArtinGroup.Defs
public import B0174.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.ResiduallyFinite

@[expose] public section
namespace B0186.Statements

open Matrix
open scoped Classical
noncomputable section
universe u v

abbrev Mat (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F
abbrev UnitMat (F : Type*) [CommRing F] (n : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) F

def dist {F : Type*} [Field F] {n m : ℕ} (A : Mat F n) (B : Mat F m) : ℕ :=
  B0174.Statements.padDist A B

def relRank {F : Type*} [Field F] {S : Type} {n : ℕ}
    (A : S → UnitMat F n) (r : FreeGroup S) : ℕ :=
  ((FreeGroup.lift A r).val - 1).rank

def defectLt {F : Type*} [Field F] {S : Type} {n : ℕ} (R : Set (FreeGroup S))
    (A : S → UnitMat F n) (δ : ℝ) : Prop :=
  ∀ r ∈ R, (relRank A r : ℝ) < δ * n

def exactOn {F : Type*} [Field F] {S : Type} {m : ℕ} (R : Set (FreeGroup S))
    (B : S → UnitMat F m) : Prop :=
  ∀ r ∈ R, FreeGroup.lift B r = 1

def admissible (F : Type*) [Field F] {S : Type} (R : Set (FreeGroup S))
    (flex : Bool) (ε δ : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ A : S → UnitMat F n, defectLt R A δ →
    ∃ (m : ℕ) (B : S → UnitMat F m), 0 < m ∧ (flex = true ∨ m = n) ∧
      exactOn R B ∧ ∀ s, (dist (A s).val (B s).val : ℝ) < ε * n

def stable (F : Type*) [Field F] {S : Type} (R : Set (FreeGroup S))
    (flex : Bool) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ admissible F R flex ε δ

def separated {F : Type*} [Field F] {S : Type} {n : ℕ} (R : Set (FreeGroup S))
    (A : S → UnitMat F n) (c : ℝ) : Prop :=
  ∀ (m : ℕ) (B : S → UnitMat F m), exactOn R B →
    ∃ s, c * n ≤ (dist (A s).val (B s).val : ℝ)

def separatedAt {F : Type*} [Field F] {S : Type} {n : ℕ} (R : Set (FreeGroup S))
    (A : S → UnitMat F n) (flex : Bool) (c : ℝ) : Prop :=
  ∀ (m : ℕ) (B : S → UnitMat F m), (flex = true ∨ m = n) → exactOn R B →
    ∃ s, c * n ≤ (dist (A s).val (B s).val : ℝ)

def substTuple {S T : Type} {R : Type*} [CommRing R] {n : ℕ}
    (a : FreeGroup T →* FreeGroup S) (A : S → UnitMat R n) : T → UnitMat R n :=
  fun t => FreeGroup.lift A (a (FreeGroup.of t))

def mapped {R F : Type*} [CommRing R] [CommRing F] {S : Type} {n : ℕ}
    (f : R →+* F) (A : S → UnitMat R n) : S → UnitMat F n :=
  fun s => Matrix.GeneralLinearGroup.map f (A s)

def areaLE {S : Type} (R : Set (FreeGroup S)) (K : ℕ) (z : FreeGroup S) : Prop :=
  ∃ l : List (FreeGroup S × FreeGroup S × Bool), l.length ≤ K ∧
    (∀ x ∈ l, x.2.1 ∈ R) ∧
    (l.map fun x => x.1 * (if x.2.2 then x.2.1 else x.2.1⁻¹) * x.1⁻¹).prod = z

def liftBounds {S T : Type} (R : Set (FreeGroup S)) (U : Set (FreeGroup T))
    (a : FreeGroup T →* FreeGroup S) (b : FreeGroup S →* FreeGroup T)
    (K L : ℕ) : Prop :=
  0 < K ∧ 0 < L ∧ (∀ t ∈ U, areaLE R K (a t)) ∧
    (∀ s, areaLE R K (a (b (FreeGroup.of s)) * (FreeGroup.of s)⁻¹)) ∧
    (∀ s, ∃ l : List (T × Bool), l.length ≤ L ∧ FreeGroup.mk l = b (FreeGroup.of s)) ∧
    (∀ r ∈ R, b r ∈ Subgroup.normalClosure U)

def loss (flex : Bool) (L : ℕ) : ℝ := if flex then (L : ℝ) + 1 else L
def pairModulus (ε : ℝ) : ℝ := (2 : ℝ) ^ (-(2 : ℝ) ^ ((128 / ε) ^ 8))
def rankGap : ℝ := 1 / (644 * 10 ^ 13)
abbrev rels {V : Type} (G : SimpleGraph V) := B0096.commutatorRelators G
abbrev artin {V : Type} (G : SimpleGraph V) := PresentedGroup (rels G)

def matching {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v a b, G.Adj v a → G.Adj v b → a = b

def edgeExact {V : Type} {F : Type*} [Field F] {m : ℕ}
    (G : SimpleGraph V) (B : V → Mat F m) : Prop :=
  ∀ v w, G.Adj v w → B v * B w = B w * B v

def edgeFar {V : Type} {F : Type*} [Field F] {n : ℕ}
    (G : SimpleGraph V) (A : V → UnitMat F n) (c : ℝ) : Prop :=
  ∀ (m : ℕ) (B : V → Mat F m), edgeExact G B →
    ∃ v, c * n ≤ (dist (A v).val (B v) : ℝ)

def MatchingRepair : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < pairModulus ε ∧
    ∀ (V : Type) (G : SimpleGraph V), matching G →
    ∀ (F : Type u) [Field F], admissible F (rels G) false ε (pairModulus ε) ∧
    ∀ (n : ℕ), 0 < n → ∀ A : V → Mat F n,
      (∀ v w, G.Adj v w → ((A v * A w - A w * A v).rank : ℝ) < pairModulus ε * n) →
      ∃ B : V → Mat F n, edgeExact G B ∧
        (∀ v, (¬ ∃ w, G.Adj v w) → B v = A v) ∧
        ∀ v, ((A v - B v).rank : ℝ) < ε * n ∧ (IsUnit (A v) → IsUnit (B v))

def IncidentEdges : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (v a b : V),
    G.Adj v a → G.Adj v b → a ≠ b → ∀ p : ℕ, p.Prime → p ≠ 2 →
    let d := p ^ 2 + p
    let n := 11 * (p - 1) * d
    ∃ A : V → UnitMat ℚ n, (∀ x, x ≠ v → x ≠ a → x ≠ b → A x = 1) ∧
      (A v).val.IsDiag ∧ (∀ k, ∃ i : ℕ, 1 ≤ i ∧ i ≤ p - 1 ∧ (A v).val k k = i) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ p - 1 →
        (Finset.univ.filter fun k => (A v).val k k = i).card = 11 * d) ∧
      ((A a).val - 1) ^ 5 = 0 ∧ ((A b).val - 1) ^ 5 = 0 ∧
      ∀ (F : Type u) [Field F] [CharZero F],
        let C := mapped (algebraMap ℚ F) A
        (∀ i j,
          ((C i).val * (C j).val - (C j).val * (C i).val).rank =
            if (i = v ∧ j = a) ∨ (i = a ∧ j = v) then 2 * d else 0) ∧
        ∀ (m : ℕ) (T X Y : Mat F m), T * X = X * T → T * Y = Y * T →
          rankGap * n ≤ ((max (dist (C v).val T)
            (max (dist (C a).val X) (dist (C b).val Y)) : ℕ) : ℝ)

def IncidentEdgeSeparation : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (v a b : V),
    G.Adj v a → G.Adj v b → a ≠ b → ∀ δ : ℝ, 0 < δ → ∀ N : ℕ,
    ∃ (n : ℕ) (A : V → UnitMat ℚ n), N < n ∧
      ∀ (F : Type u) [Field F] [CharZero F],
        let C := mapped (algebraMap ℚ F) A
        defectLt (rels G) C δ ∧
        ∀ (m : ℕ) (B : V → Mat F m), B v * B a = B a * B v → B v * B b = B b * B v →
          ∃ i, rankGap * n ≤ (dist (C i).val (B i) : ℝ)

def RankClassification : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Type) [Fintype S]
    (R : Set (FreeGroup S)), R.Finite → Nonempty (PresentedGroup R ≃* artin G) →
    ∀ (F : Type u) [Field F] [CharZero F],
      (matching G ↔ stable F R false) ∧ (matching G ↔ stable F R true)

def QuantitativeClassification : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Type) [Fintype S]
    (R : Set (FreeGroup S)), R.Finite → Nonempty (PresentedGroup R ≃* artin G) →
    (∃ a b K H L, liftBounds R (rels G) b a K H ∧ liftBounds (rels G) R a b K L) ∧
    ∀ a b K H L, liftBounds R (rels G) b a K H → liftBounds (rels G) R a b K L →
      (matching G → ∀ ε : ℝ, 0 < ε →
        let δ := min (ε / 2) (pairModulus (ε / (2 * (H : ℝ)))) / K
        0 < δ ∧ ∀ (F : Type u) [Field F], admissible F R false ε δ) ∧
      (¬ matching G → ∀ flex : Bool, ∀ c : ℝ, 0 < c → c < rankGap / loss flex L →
        ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ (n : ℕ) (A : S → UnitMat ℚ n), N < n ∧
          ∀ (F : Type u) [Field F] [CharZero F],
            defectLt R (mapped (algebraMap ℚ F) A) δ ∧
            separatedAt R (mapped (algebraMap ℚ F) A) flex c)

def cross (I J : Type) : Set (FreeGroup (I ⊕ J)) :=
  {z | ∃ (i : I) (j : J),
    z = FreeGroup.of (Sum.inr j : I ⊕ J) * FreeGroup.of (Sum.inl i : I ⊕ J) *
      (FreeGroup.of (Sum.inr j : I ⊕ J))⁻¹ * (FreeGroup.of (Sum.inl i : I ⊕ J))⁻¹}

abbrev pathRels := cross (Fin 2) Unit
abbrev FreeTwo := FreeGroup (Fin 2)
abbrev Cyclic := Multiplicative ℤ

def FreeTimesCyclic : Prop :=
  pathRels.Finite ∧ Nonempty (PresentedGroup pathRels ≃* (FreeTwo × Cyclic)) ∧
    Nonempty (FreeGroup Unit ≃* Cyclic) ∧ Group.ResiduallyFinite Cyclic ∧
    (∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ (n : ℕ) (A : Fin 2 ⊕ Unit → UnitMat ℚ n), N < n ∧
      ∀ (F : Type u) [Field F] [CharZero F],
        defectLt pathRels (mapped (algebraMap ℚ F) A) δ ∧
        separated pathRels (mapped (algebraMap ℚ F) A) rankGap) ∧
    (∀ (F : Type u) [Field F] [CharZero F], ¬ stable F pathRels true)

def WordEstimate : Prop :=
  ∀ (F : Type u) [Field F] (S : Type) (n m ρ : ℕ)
    (A : S → UnitMat F n) (B : S → UnitMat F m),
    (∀ s, dist (A s).val (B s).val ≤ ρ) →
    ∀ l : List (S × Bool),
      dist (FreeGroup.lift A (FreeGroup.mk l)).val (FreeGroup.lift B (FreeGroup.mk l)).val ≤
        l.length * ρ + (max n m - min n m)

def BoundedLifts : Prop :=
  ∀ (S T : Type) (R : Set (FreeGroup S)) (U : Set (FreeGroup T)), Finite S → U.Finite →
    ∀ (i : PresentedGroup R →* PresentedGroup U) (p : PresentedGroup U →* PresentedGroup R),
      (∀ x, p (i x) = x) →
      ∀ (a : FreeGroup T →* FreeGroup S) (b : FreeGroup S →* FreeGroup T),
        (∀ z, PresentedGroup.mk R (a z) = p (PresentedGroup.mk U z)) →
        (∀ z, PresentedGroup.mk U (b z) = i (PresentedGroup.mk R z)) →
        ∃ K L, liftBounds R U a b K L

def RetractTransfer : Prop :=
  ∀ (S T : Type) (R : Set (FreeGroup S)) (U : Set (FreeGroup T)),
    (Finite S → U.Finite →
      ∀ (i : PresentedGroup R →* PresentedGroup U) (p : PresentedGroup U →* PresentedGroup R),
        (∀ x, p (i x) = x) →
        ∃ a b K L, liftBounds R U a b K L ∧
          (∀ z, PresentedGroup.mk R (a z) = p (PresentedGroup.mk U z)) ∧
          (∀ z, PresentedGroup.mk U (b z) = i (PresentedGroup.mk R z))) ∧
     (∀ a b K L, liftBounds R U a b K L →
       ∀ (F : Type u) [Field F],
        (∀ (flex : Bool) (ε δ : ℝ), 0 < ε → 0 < δ →
          admissible F U flex (ε / (2 * loss flex L)) δ →
          admissible F R flex ε (min (ε / 2) δ / K)) ∧
        (∀ (n : ℕ), 0 < n → ∀ (A : S → UnitMat F n) (δ c θ : ℝ),
          0 < δ → 0 < c → 0 < θ → θ < 1 →
          defectLt R A (min δ (θ * c) / K) → separated R A c →
          defectLt U (substTuple a A) δ ∧
          ∀ flex : Bool, separatedAt U (substTuple a A) flex ((1 - θ) * c / loss flex L)))

def PresentationIndependence : Prop :=
  ∀ (F : Type u) [Field F] (S T : Type) [Fintype S] [Fintype T]
    (R : Set (FreeGroup S)) (U : Set (FreeGroup T)), R.Finite → U.Finite →
    Nonempty (PresentedGroup R ≃* PresentedGroup U) →
      ∀ flex : Bool, stable F R flex ↔ stable F U flex

def SharpWordEstimate : Prop :=
  ∀ L : ℕ, ∃ B : Fin L → UnitMat ℤ (L + 1),
    ∀ (F : Type u) [Field F],
      let C := mapped (Int.castRingHom F) B
      (∀ i, dist (1 : Mat F L) (C i).val = 1) ∧
      ∀ l : List (Fin L), l.Nodup → (∀ i, i ∈ l) →
        dist (1 : Mat F L)
          (FreeGroup.lift C (FreeGroup.mk (l.map fun i => (i, false)))).val = L + 1

def DirectProductCriterion : Prop :=
  (∀ (S : Type),
    Nonempty (PresentedGroup (∅ : Set (FreeGroup S)) ≃* FreeGroup S) ∧
    Group.ResiduallyFinite (FreeGroup S) ∧
    ∀ (F : Type u) [Field F], stable F (∅ : Set (FreeGroup S)) false) ∧
  ∀ (I J : Type) [Fintype I] [Fintype J],
    (cross I J).Finite ∧
    Nonempty (PresentedGroup (cross I J) ≃* (FreeGroup I × FreeGroup J)) ∧
    Group.ResiduallyFinite (FreeGroup I × FreeGroup J) ∧
    ∀ (S : Type) [Fintype S] (R : Set (FreeGroup S)), R.Finite →
      Nonempty (PresentedGroup R ≃* (FreeGroup I × FreeGroup J)) →
      let h := IsEmpty I ∨ IsEmpty J ∨ (Subsingleton I ∧ Subsingleton J)
      (h → ∀ (F : Type u) [Field F], stable F R false) ∧
      (∀ (F : Type u) [Field F] [CharZero F] (flex : Bool), h ↔ stable F R flex)

def FreeCyclicRetract : Prop :=
  ∀ (T : Type) (U : Set (FreeGroup T)), U.Finite →
    ∀ (i : PresentedGroup pathRels →* PresentedGroup U)
      (p : PresentedGroup U →* PresentedGroup pathRels), (∀ x, p (i x) = x) →
      ∀ (F : Type u) [Field F] [CharZero F], ¬ stable F U true

def FreeCyclicSeparation : Prop :=
  ∀ (T : Type) (U : Set (FreeGroup T)) (a : FreeGroup T →* FreeGroup (Fin 2 ⊕ Unit))
    (b : FreeGroup (Fin 2 ⊕ Unit) →* FreeGroup T) (K L : ℕ), liftBounds pathRels U a b K L →
    ∀ flex : Bool, ∀ c : ℝ, 0 < c → c < rankGap / loss flex L →
      ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ (n : ℕ) (A : T → UnitMat ℚ n), N < n ∧
        ∀ (F : Type u) [Field F] [CharZero F],
          defectLt U (mapped (algebraMap ℚ F) A) δ ∧
          separatedAt U (mapped (algebraMap ℚ F) A) flex c

def GraphPresentationCriterion : Prop :=
  ∀ (V : Type) (G : SimpleGraph V),
    (∀ (F : Type u) [Field F] [CharZero F] (flex : Bool),
      matching G ↔ stable F (rels G) flex) ∧
    (¬ matching G → ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ (n : ℕ) (A : V → UnitMat ℚ n), N < n ∧
      ∀ (F : Type u) [Field F] [CharZero F],
        defectLt (rels G) (mapped (algebraMap ℚ F) A) δ ∧
        edgeFar G (mapped (algebraMap ℚ F) A) rankGap)

/-- R0486 Rank stability of right-angled Artin groups, extending R0441: for every finite simple
  graph G and finite presentation P of its right-angled Artin group, over each field of
  characteristic zero, every vertex has at most one neighbour iff P is same-size rank-stable iff P
  is flexibly rank-stable. Mutually inverse substitutions modulo relators between P and the graph
  presentation exist with positive integral bounds H, L on generator lengths to and from the graph
  and K on areas of substituted relators and of w(s)s⁻¹ for either composite w and each generator s.
  For any such substitutions and bounds, in the stable case, for every ε > 0 the positive same-size
  tolerance min(ε/2, b(ε/(2H)))/K works over every field, with b(t) = 2^(−2^((128/t)^8)) as in
  R0356. Otherwise for every 0 < c < 1/(644·10¹³·J) and δ > 0 there are arbitrarily large n and
  tuples in GL_n(ℚ) of defect < δ and distance ≥ c from all exact tuples of size n for J = L or of
  any size including zero for J = L+1, simultaneously over all fields of characteristic zero, using
  maximum ranks after zero padding divided by n -/
def ArtinGroupRankStability : Prop :=
  RankClassification.{u} ∧ QuantitativeClassification.{u}

/-- R0487 Rank stability for edge commutations on arbitrary simple graphs, extending R0087 and the
  matrix bounds of R0439 and R0440: over each field of characteristic zero the graph presentation is
  rank-stable in either size convention iff every vertex has at most one neighbour, with defect and
  repair error measured by maxima over all edges and vertices respectively (empty maxima zero). For
  every ε > 0 the positive same-size tolerance b(ε) of R0486 works on all such graphs over every
  field, also for arbitrary matrices of positive size with normalised additive commutator ranks <
  b(ε) on edges, preserving invertibility wherever present and leaving isolated vertices unchanged.
  Otherwise for every δ > 0 there are arbitrarily large n and tuples in GL_n(ℚ) of defect < δ at
  maximum zero-padded rank distance ≥ n/(644·10¹³) from every edge-commuting tuple of arbitrary
  matrices of any common size including zero, simultaneously over all such fields of characteristic
  zero. For any distinct neighbours a,b of v this holds even for targets required to commute only on
  {v,a} and {v,b}. For each odd prime p put d = p²+p and n = 11(p−1)d. There is a tuple A in
  GL_n(ℚ), identity off v,a,b, with A_v diagonal with entries 1,…,p−1 each of multiplicity 11d and
  (A_a−I)⁵ = (A_b−I)⁵ = 0. Over every field of characteristic zero it has additive commutator rank
  2d on {v,a} and zero on every other pair, with the same lower bound on the maximum zero-padded
  rank distance on v,a,b for these two commutations -/
def GraphRankStability : Prop :=
  GraphPresentationCriterion.{u} ∧ MatchingRepair.{u} ∧ IncidentEdges.{u} ∧
    IncidentEdgeSeparation.{u}

/-- R0488 Rank stability of direct products of free groups: free groups are residually finite and
  their presentations without relators are same-size rank-stable over every field. Two finitely
  generated free groups have residually finite product with finite presentation by cross
  commutators. For every finite presentation of the product, if one rank is zero or both are at most
  one, same-size rank stability holds over every field. Over each field of characteristic zero this
  condition is equivalent to rank stability in either size convention. In particular the
  two-commutator presentation of F₂ × ℤ, with ℤ residually finite and free of rank one, fails
  flexible rank stability over each such field. For every δ > 0 it has tuples in GL_n(ℚ) for
  arbitrarily large n of defect < δ at maximum zero-padded rank distance ≥ n/(644·10¹³) from all
  exact tuples of any size including zero simultaneously over all such fields. Every presentation
  with finitely many relators whose group retracts onto F₂ × ℤ fails flexible rank stability in
  characteristic zero. For any presentation with such a retraction and any pair of word lifts with
  bounds K, L as in R0489, put J = L for targets of size n and J = L+1 for targets of any size
  including zero. For each 0 < c < 1/(644·10¹³·J) and δ > 0 there are arbitrarily large n and tuples
  in GL_n(ℚ) of defect < δ at maximum zero-padded rank distance ≥ cn from all exact targets of the
  specified sizes, simultaneously over all fields of characteristic zero -/
def FreeGroupDirectProducts : Prop :=
  DirectProductCriterion.{u} ∧ FreeTimesCyclic.{u} ∧ FreeCyclicRetract.{u} ∧
    FreeCyclicSeparation.{u}

/-- R0489 Rank stability of retracts: for presentations P = ⟨S | R⟩ and Q = ⟨T | U⟩ with S and U
  finite, every retraction Q → P and section have word lifts, and every such pair of lifts has
  positive integral bounds K on the R-areas of the lifted U-relators and of the composite on each s
  times s⁻¹, and L on section lengths. For arbitrary presentations and any such lifts over any
  field, put J = L at fixed size and J = L+1 otherwise. A tolerance δ at ε means defect < δ permits
  repair error < ε at positive input and output sizes, using maximum rank errors over all relators
  and generators divided by input size, with zero padding and empty maxima zero. For ε, δ > 0 a
  Q-tolerance δ at ε/(2J) gives a P-tolerance min(ε/2,δ)/K at ε. At any positive input size, δ,c > 0
  and 0 < θ < 1, substitution along the retraction takes P-tuples of defect < min(δ,θc)/K at
  distance ≥ c from all exact tuples of any size to Q-tuples of defect < δ at distance ≥ (1−θ)c/J
  from all exact tuples in the chosen size convention, allowing every target size including zero in
  the flexible case. Over every field both forms of rank stability are independent of finite
  presentation -/
def RetractRankStability : Prop :=
  RetractTransfer.{u} ∧ BoundedLifts ∧ PresentationIndependence.{u}

/-- R0490 Sharp rank bound for words at different matrix sizes: over any field, for two tuples of
  invertible matrices of sizes n,m ≥ 0 at zero-padded rank distance at most ρ per generator, ρ ∈ ℕ,
  evaluations of every word of length ℓ have zero-padded rank distance at most ℓρ + |n−m|. For every
  L ∈ ℕ there are L matrices in GL_{L+1}(ℤ) such that over every field each has zero-padded rank
  distance one from I_L and the product of their inverses in any order has zero-padded rank distance
  L+1 from I_L -/
def OptimalWordBound : Prop :=
  WordEstimate.{u} ∧ SharpWordEstimate.{u}

end
end B0186.Statements
