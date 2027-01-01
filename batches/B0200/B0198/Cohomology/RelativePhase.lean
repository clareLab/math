module

public import B0198.Cohomology.ChangeOfLift

public section

namespace B0198.Cohomology

variable {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}
  {r : ∀ v, Localization X (Y v)} {P : Pairing X} {C : LocalConditions r P}
  {j : ℕ} {c : X.G → P.D}

theorem phase_eq (F : RelativeGroup r →+ Circle)
    (hj : 8 ≤ j) (he : P.IsExactLevel j) (a : Lift C j c) :
    phase F C j c = F (QuotientAddGroup.mk (a.cycleOf hj he)) := by
  have h : ∃ z : relativeCycles r, ∃ b : Lift C j c, z.val = b.pair :=
    ⟨a.cycleOf hj he, a, rfl⟩
  rw [phase, dite_eq_left h]
  obtain ⟨b, hb⟩ := h.choose_spec
  have e : h.choose = b.cycleOf hj he := Subtype.ext hb
  rw [e]
  apply congrArg F
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk' (relativeBoundaries r) (b.cycleOf hj he) -
    QuotientAddGroup.mk' (relativeBoundaries r) (a.cycleOf hj he) = 0
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (b.change a hj he)

theorem relativePhase : Statements.RelativePhase := by
  intro V X Y r P C F j hj he c a
  refine ⟨a.cycleOf hj he, rfl, fun b => ⟨b.cycleOf hj he, rfl, a.change b hj he⟩,
    (phase_eq F hj he a).symm, ?_, ?_⟩
  · have h : (8 : ℕ) • a.cycleOf hj he = 0 := Subtype.ext a.eight_pair
    rw [phase_eq F hj he a]
    change (8 : ℕ) • (F.comp (QuotientAddGroup.mk' (relativeBoundaries r))) _ = 0
    rw [← map_nsmul, h, map_zero]
  · rintro ⟨b, db, eb⟩
    have h : b.cycleOf hj he = 0 := by
      apply Subtype.ext
      change b.pair = 0
      apply Prod.ext
      · funext g h k
        simp [Lift.pair, db]
      · funext v g h
        simp [Lift.pair, eb]
    rw [phase_eq F hj he b, h]
    exact (F.comp (QuotientAddGroup.mk' (relativeBoundaries r))).map_zero

end B0198.Cohomology
