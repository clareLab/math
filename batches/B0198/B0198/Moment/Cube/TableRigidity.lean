module

public import B0198.Moment.Cube.CornerClosure

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

namespace CubeFrame

variable (fr : CubeFrame D)

theorem eq_of_table (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t)
    (htab : ∀ P, fr.lowTable (fr.primeAt t P) (fr.primeAt t P) =
      fr.lowTable (fr.primeAt t' P) (fr.primeAt t' P)) : t = t' := by
  refine activeTuple_ext fun y => ?_
  by_contra hne
  have hp := positionPrime_not_mem ht y
  have hp2 := odd_of_not_mem_enlargedSet hS hp
  have hτ : selTau D.L (positionPrime t y) ∈ decomposition D.L (.inl (positionPrime t y)) :=
    Ideal.inertia_le_stabilizer _ (selTau_spec (L := D.L) _ hp2).1
  have h := congrFun (congrFun (congrArg TableEntry.localScalar (htab (.inr y)))
    (.inl (positionPrime t y))) ⟨_, hτ⟩
  rw [fr.primeAt_inr, fr.primeAt_inr] at h
  simp only [CubeFrame.lowTable] at h
  have hno : ¬ (IsOld (enlargedSet D) (.inl (positionPrime t y)) ∨
      (Sum.inl (positionPrime t y) : Place D.F) = .inl (positionPrime t' y)) := by
    rintro (h1 | h1)
    · exact hp h1
    · exact hne (Sum.inl_injective h1)
  rw [ite_eq_left (Or.inr rfl), ite_eq_right hno,
    (sectionScalar_spec fr.d hsec _ hp2 hp).2.2.1] at h
  exact one_ne_zero h

end CubeFrame

theorem tableDecidesCounts_of (hS : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) :
    TableDecidesCounts := by
  intro D fr t t' ht ht' htab
  obtain rfl := fr.eq_of_table (hS D) (hsec D fr.d) ht fun P => htab P P
  exact ⟨rfl, rfl, fun _ _ _ => rfl,
    fun _ _ _ _ hl => fr.isFull_iff_of_label (hS D) (hsec D fr.d) ht ht' hl⟩

end B0198.Moment.Cube
