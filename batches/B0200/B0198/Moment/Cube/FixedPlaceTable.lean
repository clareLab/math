module

public import B0198.Moment.Cube.TableRigidity
public import B0198.Moment.Cube.StrictLabels

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

namespace CubeFrame

variable (fr : CubeFrame D)

theorem sectionScalar_eq_of_fixedTable {t t' : ActiveTuple fr.k D.F}
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q))
    (P Q : Position fr) (v : Place D.F)
    (hv : IsOld (enlargedSet D) v ∨ (v = .inl (fr.primeAt t Q) ∧ fr.primeAt t Q ∈ fr.inactive))
    (hv' : IsOld (enlargedSet D) v ∨
      (v = .inl (fr.primeAt t' Q) ∧ fr.primeAt t' Q ∈ fr.inactive))
    (g : decomposition D.L v) :
    sectionScalar fr.d (fr.primeAt t P) 1 g.1 = sectionScalar fr.d (fr.primeAt t' P) 1 g.1 := by
  have h := congrFun (congrFun (congrArg TableEntry.localScalar (htab P Q)) v) g
  simp only [CubeFrame.fixedPlaceTable, hv, hv', ↓reduceIte] at h
  exact h

theorem localAllowed_eq_of_fixedTable (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) {t t' : ActiveTuple fr.k D.F}
    (ht : fr.IsAdmissible t) (ht' : fr.IsAdmissible t')
    (htab : ∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q))
    (m : ℕ) (v : Place D.F) (hv : IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) :
    localAllowed fr.d m (fr.twistAt t) v = localAllowed fr.d m (fr.twistAt t') v := by
  have hs : ∀ P (g : decomposition D.L v),
      sectionScalar fr.d (fr.primeAt t P) 1 g.1 = sectionScalar fr.d (fr.primeAt t' P) 1 g.1 := by
    intro P g
    rcases hv with ho | ⟨p, hp, rfl⟩
    · exact fr.sectionScalar_eq_of_fixedTable htab P (.inr (.inr false)) v (Or.inl ho)
        (Or.inl ho) g
    · exact fr.sectionScalar_eq_of_fixedTable htab P (.inl ⟨p, hp⟩) _ (Or.inr ⟨rfl, hp⟩)
        (Or.inr ⟨rfl, hp⟩) g
  refine localAllowed_congr fun g => quadraticCharacter_eq_of_quadraticBit ?_
  have h0 : ∀ i, sectionScalar fr.d (t.1 i) 1 g.1 = sectionScalar fr.d (t'.1 i) 1 g.1 :=
    fun i => hs (.inr (.inl i)) g
  have hA : sectionScalar fr.d t.2.1 1 g.1 = sectionScalar fr.d t'.2.1 1 g.1 :=
    hs (.inr (.inr false)) g
  have hB : sectionScalar fr.d t.2.2 1 g.1 = sectionScalar fr.d t'.2.2 1 g.1 :=
    hs (.inr (.inr true)) g
  rw [fr.twistAt_spec hS hsec t ht, fr.twistAt_spec hS hsec t' ht',
    Finset.sum_congr rfl fun i _ => h0 i, hA, hB]

end CubeFrame

theorem tableDecidesLocalDataFixed_of (hS : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) :
    TableDecidesLocalDataFixed := fun D fr _ _ ht ht' htab =>
  ⟨fun m v hv => fr.localAllowed_eq_of_fixedTable (hS D) (hsec D fr.d) ht ht' htab m v hv,
    fun _ _ _ _ hl => fr.isFull_iff_of_label (hS D) (hsec D fr.d) ht ht' hl⟩

theorem specifiedChoiceFixed_of (h : StrictLabelInjective) : SpecifiedChoiceFixed := by
  intro D fr spec t hst
  obtain ⟨ht, -, c, hc, hcl, hcol, -⟩ := hst
  refine ⟨c, ⟨hc, hcl, hcol⟩, fun θ hθ => ?_⟩
  exact h D fr t 2 (by norm_num) ht θ hθ.1 c hc (hθ.2.1.trans hcl.symm)

end B0198.Moment.Cube
