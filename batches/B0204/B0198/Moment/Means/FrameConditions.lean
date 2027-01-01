module

public import B0198.Moment.Means.TwistIdentity

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment

variable {D : Datum}

theorem cell_nonneg_of_candidate {k X : ℕ} {e : B0198.Moment.Cube.GridRecord D k}
    {p : PrimeIdeal D.F} (hp : p ∈ B0198.Moment.Cube.candidates D k X e) : 0 ≤ e.1 := by
  obtain ⟨-, hZ, hc, -⟩ := hp
  rw [← hc]
  have hZ0 : 0 < Real.exp (Real.log (Real.log X) ^ 8) := Real.exp_pos _
  have hρ : 1 < 1 + Real.exp (-Real.log (Real.log X)) := by
    linarith [Real.exp_pos (-Real.log (Real.log X))]
  have h1 : 1 < primeNorm p / Real.exp (Real.log (Real.log X) ^ 8) := by
    rw [lt_div_iff₀ hZ0, one_mul]
    exact hZ
  exact Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg h1.le) (Real.log_nonneg hρ.le))

section Frames

variable {d : LowDatum D} {k X : ℕ}

theorem prefixCells_injective (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    {x : FrameData D k} (hx : x ∈ frameSet d k X) :
    Function.Injective fun i => ((mkFrame d k X x).prefixRecords i).1 := by
  intro i j e
  have h := frameSet_distinctCells hbig hsec hx (.inr (.inl i)) (.inr (.inl j)) trivial trivial e
  simp only [Sum.inr.injEq, Sum.inl.injEq] at h
  exact h

theorem recordCells_nonneg {x : FrameData D k} (hx : x ∈ frameSet d k X) :
    (∀ i, 0 ≤ ((mkFrame d k X x).prefixRecords i).1) ∧ 0 ≤ (mkFrame d k X x).recordA.1 ∧
      0 ≤ (mkFrame d k X x).recordB.1 := by
  obtain ⟨p, -, t, h⟩ := hx
  have hc := (chosenData_isChosen h).1
  exact ⟨fun i => cell_nonneg_of_candidate (hc.1 i), cell_nonneg_of_candidate hc.2.1,
    cell_nonneg_of_candidate hc.2.2.1⟩

theorem inactive_card_le (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    {x : FrameData D k} (hx : x ∈ frameSet d k X) :
    ∃ a ∈ Good' D k X, ((mkFrame d k X x).inactive : Set (PrimeIdeal D.F)) ⊆
      oddSupport (enlargedSet D) a := by
  obtain ⟨p, hp, t, h⟩ := hx
  have hc := chosenData_isChosen h
  refine ⟨p.1, hp.1.2.1, fun q hq => ?_⟩
  have := ((mkFrame d k X x).mem_oddSupport_twistAt (hbig D)
    (Classical.epsilon_spec (hsec D d)) hc.1 q).mpr ⟨.inl ⟨q, hq⟩, rfl⟩
  rw [hc.2.1] at this
  exact this

end Frames

end B0198.Moment.Means
