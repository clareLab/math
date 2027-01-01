module

public import B0198.Moment.Means.TwistTotals

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment Finset

variable {D : Datum}

theorem liftSet'_mem_iff (hS : D.S ⊆ enlargedSet D) {d : LowDatum D} {R k X : ℕ}
    (i : liftCarrier d X) (ha : i.1.1 ∈ LowGood' D X) :
    i ∈ liftSet' d R (k + 1) X ↔ i.2.1 ∈ fullThreeOf d X i.1.1 ∧
      CountsBounded d X R i.1.1 ∧ HasLift d 3 (k + 1) i.1.1 i.2.1 := by
  obtain ⟨⟨a, ha'⟩, ⟨c, hc⟩⟩ := i
  dsimp only at ha ⊢
  rw [mem_fullThreeOf]
  constructor
  · rintro ⟨-, h0, hR, hA, hfull, hcol, hlift⟩
    have hcol2 : ∀ g, residueMap D d.lattice 2 1 (residueMap D d.lattice 3 2 (c g)) =
        d.column g := fun g => by
      rw [residueMap_residueMap d.lattice (show 2 ≤ 3 by norm_num) (show 1 ≤ 2 by norm_num)]
      exact hcol g
    exact ⟨⟨hc, reduce_mem_representatives d (show 2 ≤ 3 by norm_num) a hc, hcol2,
      isFull_reduce hS hcol hfull⟩, ⟨h0, hR, hA⟩, hlift⟩
  · rintro ⟨⟨-, -, hcol2, hfull2⟩, ⟨h0, hR, hA⟩, hlift⟩
    have hcol : ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g := fun g => by
      rw [← residueMap_residueMap d.lattice (show 2 ≤ 3 by norm_num) (show 1 ≤ 2 by norm_num)]
      exact hcol2 g
    exact ⟨ha, h0, hR, hA, (isFull_reduce_iff hS hcol).mpr hfull2, hcol, hlift⟩

open scoped Classical in
theorem finsum_liftSet' (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    {d : LowDatum D} (R j X : ℕ) (f : liftCarrier d X → ℂ) :
    ∑ᶠ i ∈ liftSet' d R j X, f i =
      ∑ a ∈ (sample_finite (F := D.F) hfin X).toFinset,
        ∑ c ∈ (representatives_finite d 3 a).toFinset,
          if h : a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ c ∈ representatives d 3 a then
            (if (⟨⟨a, h.1⟩, ⟨c, h.2⟩⟩ : liftCarrier d X) ∈ liftSet' d R j X then
              f ⟨⟨a, h.1⟩, ⟨c, h.2⟩⟩ else 0) else 0 := by
  have hfinL : (liftSet' d R j X).Finite := by
    have := liftCarrier_finite hfin d X
    exact Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum f hfinL]
  refine Eq.trans ?_ (Finset.sum_sigma _ _ fun p : (Σ _ : SquareClass D.F,
    Gal(D.L/D.F) → Residue D d.lattice 3) =>
      if h : p.1 ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧
          p.2 ∈ representatives d 3 p.1 then
        (if (⟨⟨p.1, h.1⟩, ⟨p.2, h.2⟩⟩ : liftCarrier d X) ∈ liftSet' d R j X then
          f ⟨⟨p.1, h.1⟩, ⟨p.2, h.2⟩⟩ else 0) else 0)
  refine Finset.sum_bij_ne_zero (fun i _ _ => ⟨i.1.1, i.2.1⟩) ?_ ?_ ?_ ?_
  · intro i _ _
    exact Finset.mem_sigma.mpr ⟨(Set.Finite.mem_toFinset _).mpr i.1.2,
      (Set.Finite.mem_toFinset _).mpr i.2.2⟩
  · intro i _ _ i' _ _ e
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := i
    obtain ⟨⟨a', ha'⟩, ⟨c', hc'⟩⟩ := i'
    simp only [Sigma.mk.injEq] at e
    obtain ⟨rfl, e2⟩ := e
    cases eq_of_heq e2
    rfl
  · rintro ⟨a, c⟩ hac hne
    have hmem := Finset.mem_sigma.mp hac
    have ha := (Set.Finite.mem_toFinset _).mp hmem.1
    have hc := (Set.Finite.mem_toFinset _).mp hmem.2
    have hh : a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ c ∈ representatives d 3 a :=
      ⟨ha, hc⟩
    dsimp only at hne
    rw [dite_eq_left_of_eq_true (eq_true hh)] at hne
    by_cases hL : (⟨⟨a, ha⟩, ⟨c, hc⟩⟩ : liftCarrier d X) ∈ liftSet' d R j X
    · refine ⟨⟨⟨a, ha⟩, ⟨c, hc⟩⟩, (Set.Finite.mem_toFinset _).mpr hL, ?_, rfl⟩
      rw [ite_eq_left hL] at hne
      exact hne
    · rw [ite_eq_right hL] at hne
      exact absurd rfl hne
  · intro i hi _
    have hL := (Set.Finite.mem_toFinset _).mp hi
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := i
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ⟨ha, hc⟩), ite_eq_left hL]

end B0198.Moment.Means
