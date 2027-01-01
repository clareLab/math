module

public import B0198.Moment.Means.ActiveExistence
public import B0198.Moment.Means.DistinctCells
public import B0198.Moment.Means.TupleSpecifications
public import B0198.Moment.ReferencePairs

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment

variable {D : Datum}

abbrev FrameData (D : Datum) (k : ℕ) :=
  (Fin k → B0198.Moment.Cube.GridRecord D k) × B0198.Moment.Cube.GridRecord D k ×
    B0198.Moment.Cube.GridRecord D k × Finset (PrimeIdeal D.F) × SquareClass D.F

abbrev mkFrame (d : LowDatum D) (k X : ℕ) (x : FrameData D k) : B0198.Moment.Cube.CubeFrame D :=
  ⟨d, k, X, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩

theorem mkFrame_injective (d : LowDatum D) (k X : ℕ) : Function.Injective (mkFrame d k X) := by
  rintro ⟨a₁, a₂, a₃, a₄, a₅⟩ ⟨b₁, b₂, b₃, b₄, b₅⟩ h
  simp only [mkFrame, B0198.Moment.Cube.CubeFrame.mk.injEq, true_and] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  subst h₁ h₂ h₃ h₄ h₅
  rfl

def IsChosenData (d : LowDatum D) (k X : ℕ) (a : SquareClass D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice 2)
    (q : FrameData D k × B0198.Moment.Cube.ActiveTuple k D.F) : Prop :=
  (mkFrame d k X q.1).IsAdmissible q.2 ∧ (mkFrame d k X q.1).twistAt q.2 = a ∧
    (mkFrame d k X q.1).IsFirstEligible ((mkFrame d k X q.1).strictLabel 2 q.2 θ)

def noInteriorEnd (k X : ℕ) (a : SquareClass D.F) : Prop :=
  ∀ p ∈ largePrimes D X a, ∀ i : ℕ, 0 < i → i < k →
    B0198.Moment.Cube.cellLevel X (B0198.Moment.Cube.cellOf X p) ≠ bOf X ^ (0.35 : ℝ) +
      i * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k

theorem exists_chosenData (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (d : LowDatum D) {k : ℕ} (hk : 7 ≤ k) : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ (a : SquareClass D.F), Req D k X a → ∀ θ ∈ representatives d 2 a,
    (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) → IsFull d 2 X a θ →
    noInteriorEnd k X a → ∃ q, IsChosenData d k X a θ q := by
  obtain ⟨X₀, hX₀⟩ := activePositionExistence_of hbig hsec D d k hk
  refine ⟨X₀, fun X hX a hreq θ hθ hcol hfull hend => ?_⟩
  obtain ⟨⟨⟨d₁, k₁, X₁, pr, rA, rB, ina, bs⟩, t⟩, h, hk₁, hX₁, hadm, htw, hfirst⟩ :=
    hX₀ X hX a hreq θ hθ hcol hfull hend
  dsimp only at h hk₁ hX₁
  subst h hk₁ hX₁
  exact ⟨((pr, rA, rB, ina, bs), t), hadm, htw, hfirst⟩

theorem chosenData_unique (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    {d : LowDatum D} {k X : ℕ} {a : SquareClass D.F}
    (hcell : ∀ p ∈ largePrimes D X a, ∀ q ∈ largePrimes D X a,
      B0198.Moment.Cube.cellOf X p = B0198.Moment.Cube.cellOf X q → p = q)
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    {q q' : FrameData D k × B0198.Moment.Cube.ActiveTuple k D.F}
    (hq : IsChosenData d k X a θ q) (hq' : IsChosenData d k X a θ q') : q = q' := by
  have h := activePositionUniqueness_from hbig hsec D d k X a hcell θ
    ⟨mkFrame d k X q.1, q.2⟩ ⟨mkFrame d k X q'.1, q'.2⟩
    ⟨rfl, rfl, rfl, hq.1, hq.2.1, hq.2.2⟩ ⟨rfl, rfl, rfl, hq'.1, hq'.2.1, hq'.2.2⟩
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  have e₁ := mkFrame_injective d k X h₁
  obtain ⟨x, t⟩ := q
  obtain ⟨x', t'⟩ := q'
  dsimp only at e₁ h₂
  subst e₁
  rw [eq_of_heq h₂]

open scoped Classical in
def chosenData (d : LowDatum D) (k X : ℕ) (a : SquareClass D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice 2) :
    Option (FrameData D k × B0198.Moment.Cube.ActiveTuple k D.F) :=
  if h : ∃ q, IsChosenData d k X a θ q then some (Classical.choose h) else none

theorem chosenData_spec {d : LowDatum D} {k X : ℕ} {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2} (h : ∃ q, IsChosenData d k X a θ q) :
    ∃ q, chosenData d k X a θ = some q ∧ IsChosenData d k X a θ q := by
  classical
  refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
  unfold chosenData
  rw [dite_eq_left h]

theorem chosenData_isChosen {d : LowDatum D} {k X : ℕ} {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2} {q : FrameData D k ×
      B0198.Moment.Cube.ActiveTuple k D.F} (h : chosenData d k X a θ = some q) :
    IsChosenData d k X a θ q := by
  classical
  unfold chosenData at h
  split_ifs at h with hq
  · cases h
    exact Classical.choose_spec hq

def IsGoodTwist (k X : ℕ) (a : SquareClass D.F) : Prop :=
  a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ a ∈ Good' D k X ∧ noInteriorEnd k X a

def fullTwo (d : LowDatum D) (X : ℕ) (a : SquareClass D.F) :
    Set (Gal(D.L/D.F) → Residue D d.lattice 2) :=
  {θ | θ ∈ representatives d 2 a ∧ (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) ∧
    IsFull d 2 X a θ}

def goodPairs (d : LowDatum D) (k X : ℕ) :
    Set (SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2)) :=
  {p | IsGoodTwist (D := D) k X p.1 ∧ p.2 ∈ fullTwo d X p.1}

theorem goodPairs_finite (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (d : LowDatum D) (k X : ℕ) : (goodPairs d k X).Finite := by
  have hs := sample_finite (F := D.F) hfin X
  refine (hs.biUnion fun a _ => (Set.finite_singleton a).prod
    (representatives_finite d 2 a)).subset ?_
  rintro ⟨a, θ⟩ ⟨⟨ha, -, -⟩, hθ, -, -⟩
  exact Set.mem_biUnion ha ⟨Set.mem_singleton a, hθ⟩

theorem cell_injective_of_good {k X : ℕ} {a : SquareClass D.F} (ha : a ∈ Good' D k X) :
    ∀ p ∈ largePrimes D X a, ∀ q ∈ largePrimes D X a,
      B0198.Moment.Cube.cellOf X p = B0198.Moment.Cube.cellOf X q → p = q := by
  intro p hp q hq e
  by_contra hne
  exact ha.2.1.2.2.2.1 p ⟨hp.1, hp.2⟩ q ⟨hq.1, hq.2⟩ hne e

end B0198.Moment.Means
