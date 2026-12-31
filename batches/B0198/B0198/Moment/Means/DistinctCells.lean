module

public import B0198.Moment.Cube.ActivePositionExistence

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment

variable {D : Datum}

def IsLargePosition (fr : B0198.Moment.Cube.CubeFrame D) : B0198.Moment.Cube.Position fr → Prop
  | .inl p => Real.exp (bOf fr.X ^ 8) < primeNorm p.1
  | .inr _ => True

def HasDistinctCells (fr : B0198.Moment.Cube.CubeFrame D) : Prop :=
  ∀ P Q : B0198.Moment.Cube.Position fr, IsLargePosition fr P → IsLargePosition fr Q →
    fr.positionCell P = fr.positionCell Q → P = Q

theorem isLargePosition_of_large {fr : B0198.Moment.Cube.CubeFrame D}
    {t : B0198.Moment.Cube.ActiveTuple fr.k D.F} (P : B0198.Moment.Cube.Position fr)
    (hP : Real.exp (bOf fr.X ^ 8) < primeNorm (fr.primeAt t P)) : IsLargePosition fr P := by
  rcases P with p | i | _ | _
  · exact hP
  all_goals trivial

theorem large_of_position {fr : B0198.Moment.Cube.CubeFrame D}
    {t : B0198.Moment.Cube.ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    (P : B0198.Moment.Cube.Position fr) (hP : IsLargePosition fr P) :
    Real.exp (bOf fr.X ^ 8) < primeNorm (fr.primeAt t P) := by
  rcases P with p | i | _ | _
  · exact hP
  · exact (ht.1 i).2.1
  · exact ht.2.1.2.1
  · exact ht.2.2.1.2.1

theorem cell_injective_of_distinctCells (hS : IsEnlargedSet D (enlargedSet D))
    {fr : B0198.Moment.Cube.CubeFrame D} (hsec : IsSectionData fr.d (sectionData fr.d))
    (hdc : HasDistinctCells fr) {t : B0198.Moment.Cube.ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) :
    ∀ p ∈ largePrimes D fr.X (fr.twistAt t), ∀ q ∈ largePrimes D fr.X (fr.twistAt t),
      B0198.Moment.Cube.cellOf fr.X p = B0198.Moment.Cube.cellOf fr.X q → p = q := by
  intro p hp q hq e
  obtain ⟨P, rfl⟩ := (fr.mem_oddSupport_twistAt hS hsec ht p).mp hp.1
  obtain ⟨Q, rfl⟩ := (fr.mem_oddSupport_twistAt hS hsec ht q).mp hq.1
  have hPQ := hdc P Q (isLargePosition_of_large P hp.2) (isLargePosition_of_large Q hq.2)
    (by rw [fr.positionCell_eq ht P, fr.positionCell_eq ht Q]; exact e)
  rw [hPQ]

theorem distinctCells_of_cell_injective (hS : IsEnlargedSet D (enlargedSet D))
    {fr : B0198.Moment.Cube.CubeFrame D} (hsec : IsSectionData fr.d (sectionData fr.d))
    {t : B0198.Moment.Cube.ActiveTuple fr.k D.F} (ht : fr.IsAdmissible t)
    (hcell : ∀ p ∈ largePrimes D fr.X (fr.twistAt t), ∀ q ∈ largePrimes D fr.X (fr.twistAt t),
      B0198.Moment.Cube.cellOf fr.X p = B0198.Moment.Cube.cellOf fr.X q → p = q) :
    HasDistinctCells fr := by
  intro P Q hP hQ e
  have hmem : ∀ R, IsLargePosition fr R → fr.primeAt t R ∈ largePrimes D fr.X (fr.twistAt t) :=
    fun R hR => ⟨(fr.mem_oddSupport_twistAt hS hsec ht _).mpr ⟨R, rfl⟩, large_of_position ht R hR⟩
  have h := hcell _ (hmem P hP) _ (hmem Q hQ)
    (by rw [← fr.positionCell_eq ht P, ← fr.positionCell_eq ht Q]; exact e)
  exact ht.2.2.2.1 h

end B0198.Moment.Means
