module

public import B0198.RamifiedCharacters.Core.LabelCounts
public import B0198.Moment.ReferencePairs

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

theorem oddSupportFinset_congr {a a' : SquareClass D.F}
    (h : oddSupport (enlargedSet D) a = oddSupport (enlargedSet D) a') :
    oddSupportFinset D a = oddSupportFinset D a' := by
  ext p
  rw [mem_oddSupportFinset, mem_oddSupportFinset]
  exact Set.ext_iff.1 h p

theorem largePrimes_congr {a a' : SquareClass D.F}
    (h : oddSupport (enlargedSet D) a = oddSupport (enlargedSet D) a') (X : ℕ) :
    largePrimes D X a = largePrimes D X a' := by
  unfold largePrimes
  rw [h]

theorem smallPrimes_congr {a a' : SquareClass D.F}
    (h : oddSupport (enlargedSet D) a = oddSupport (enlargedSet D) a') (X : ℕ) :
    smallPrimes D X a = smallPrimes D X a' := by
  unfold smallPrimes
  rw [h]

theorem smallRank'_congr {a a' : SquareClass D.F}
    (h : oddSupport (enlargedSet D) a = oddSupport (enlargedSet D) a') (X : ℕ) :
    SmallRank' D X a ↔ SmallRank' D X a' := by
  unfold SmallRank'
  rw [smallPrimes_congr h, largePrimes_congr h]

def labelSetOn (d : LowDatum D) (P : Finset (PrimeIdeal D.F)) (Q : Set (PrimeIdeal D.F))
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    Set (P → Residue D d.lattice 1 × ZMod 2) :=
  {m | (∀ p, (m p).2 = 1) ∧
    (∀ p, d.column (selPhi D.L p.1) =
      residueAction D d.lattice 1 (selPhi D.L p.1) (m p).1 - (m p).1) ∧
    (∀ p, FrobeniusCondition d p.1 (m p).1
      (zS (selPhi D.L p.1) + ∑ q, sectionExtended d q.1 (m q) (selPhi D.L p.1))) ∧
    AddSubgroup.closure {x | ∃ p, p.1 ∈ Q ∧ ∃ g : Gal(D.L/D.F),
      x = extendedAction d g (m p)} = ⊤}

theorem labelSet_eq_labelSetOn (d : LowDatum D) (X : ℕ) (a : SquareClass D.F)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    labelSet d X a zS = labelSetOn d (oddSupportFinset D a) (largePrimes D X a) zS :=
  rfl

theorem ncard_labelSet_congr (d : LowDatum D) (X : ℕ) {a a' : SquareClass D.F}
    (h : oddSupport (enlargedSet D) a = oddSupport (enlargedSet D) a')
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    (labelSet d X a zS).ncard = (labelSet d X a' zS).ncard := by
  rw [labelSet_eq_labelSetOn, labelSet_eq_labelSetOn, oddSupportFinset_congr h,
    largePrimes_congr h]

end B0198.Moment
