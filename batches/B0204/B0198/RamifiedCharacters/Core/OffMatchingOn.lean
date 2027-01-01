module

public import B0198.RamifiedCharacters.Core.FirstPairs
public import B0198.RamifiedCharacters.Core.SupportSums

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

abbrev LargePositionOn (P : Finset (PrimeIdeal D.F)) (Q : Set (PrimeIdeal D.F)) :=
  {p : P // p.1 ∈ Q}

def secondValueOn (d : LowDatum D) {P : Finset (PrimeIdeal D.F)}
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (p : P)
    (m : P → Residue D d.lattice 1 × ZMod 2) : Residue D d.lattice 1 :=
  (zS (selPhi D.L p.1) + ∑ q, sectionExtended d q.1 (m q) (selPhi D.L p.1)).1 +
    (zS (selPhi D.L p.1) + ∑ q, sectionExtended d q.1 (m q) (selPhi D.L p.1)).2 • (m p).1 -
      frobeniusOffset d p.1 (m p).1

def fullLabelsOn (d : LowDatum D) (P : Finset (PrimeIdeal D.F)) (Q : Set (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    Set (P → Residue D d.lattice 1 × ZMod 2) :=
  {m | ((∀ p, (m p).2 = 1) ∧
    (∀ p, d.column (selPhi D.L p.1) =
      residueAction D d.lattice 1 (selPhi D.L p.1) (m p).1 - (m p).1) ∧
    ∀ p, p.1 ∉ Q → secondValueOn d zS p m ∈ frobeniusImage d p.1) ∧
    AddSubgroup.closure {x | ∃ p, p.1 ∈ Q ∧ ∃ g : Gal(D.L/D.F),
      x = extendedAction d g (m p)} = ⊤}

open scoped Classical in
def dualTuplesOn (d : LowDatum D) (P : Finset (PrimeIdeal D.F)) (Q : Set (PrimeIdeal D.F)) :
    Finset (LargePositionOn P Q → (Residue D d.lattice 1 →+ ZMod 2)) :=
  Fintype.piFinset fun i : LargePositionOn P Q => Finset.univ.filter
    fun l : Residue D d.lattice 1 →+ ZMod 2 => ∀ h ∈ frobeniusImage d i.1.1, l h = 0

def matchingSetOn (d : LowDatum D) (X : ℕ) (P : Finset (PrimeIdeal D.F))
    (Q : Set (PrimeIdeal D.F)) (Dstar : ℝ) (m : P → Residue D d.lattice 1 × ZMod 2) :
    Set (LargePositionOn P Q → (Residue D d.lattice 1 →+ ZMod 2)) :=
  {l | ∀ i j : LargePositionOn P Q, IsFar X Dstar i.1.1 j.1.1 → ∀ σ : Gal(D.L/D.F),
    dualLift d (m j.1).1 (l j) (extendedAction d σ (m i.1)) =
      dualLift d (m i.1).1 (l i) (extendedAction d σ⁻¹ (m j.1))}

open scoped Classical in
def offMatchingOn (d : LowDatum D) (X : ℕ) (P : Finset (PrimeIdeal D.F))
    (Q : Set (PrimeIdeal D.F)) (Dstar : ℝ)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) : ℝ :=
  ∑ m ∈ (Set.toFinite (fullLabelsOn d P Q zS)).toFinset,
    ∑ l ∈ (dualTuplesOn d P Q).filter (fun l => l ∉ matchingSetOn d X P Q Dstar m),
      if ∑ i, l i (secondValueOn d zS i.1 m) = 0 then (1 : ℝ) else -1

theorem offMatching_eq_offMatchingOn (d : LowDatum D) (X : ℕ) (a : SquareClass D.F)
    (Dstar : ℝ) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    offMatching d X a Dstar zS =
      offMatchingOn d X (oddSupportFinset D a) (largePrimes D X a) Dstar zS :=
  rfl

open scoped Classical in
theorem prod_annihilatorCard_eq_on (d : LowDatum D) (X : ℕ) (a : SquareClass D.F) :
    ∏ i : LargePosition D X a, (annihilatorCard d i.1.1 : ℝ) =
      ∏ i : LargePositionOn (oddSupportFinset D a) (largePrimes D X a),
        (annihilatorCard d i.1.1 : ℝ) :=
  rfl

theorem oddSupportFinset_supportTwist {U : Finset (PrimeIdeal D.F)}
    (h : ∃ a : SquareClass D.F, oddSupport (enlargedSet D) a = ↑U) :
    oddSupportFinset D (supportTwist D U) = U := by
  apply Finset.coe_injective
  rw [← oddSupport_supportTwist h]
  exact Set.Finite.coe_toFinset _

theorem largePrimes_supportTwist {U : Finset (PrimeIdeal D.F)}
    (h : ∃ a : SquareClass D.F, oddSupport (enlargedSet D) a = ↑U) (X : ℕ) :
    largePrimes D X (supportTwist D U) = {p | p ∈ U ∧ Real.exp (bOf X ^ 8) < primeNorm p} := by
  unfold largePrimes
  rw [oddSupport_supportTwist h]
  rfl

end B0198.Moment
