module

public import B0179.Machine.SecondaryMatrix
public import B0179.Machine.Exit

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

namespace Multiplicity.Layout

variable {M : Machine} {m t n : ℕ} {β : ℝ} {d : Multiplicity M m t β} (A : d.Layout n)

open RingExpr

variable (F : Type u) [Field F] (c : Binary.Clock n) (hk : 0 < M.counters)
  (hw : M.WellFormed) (hr : M.Run (M.initial m) t)
  (hl : M.config (M.initial m) t = (M.final, M.initial m))

theorem eval_source_eq (q : Fin M.states) (b : Fin 2) (l : Fin 64) :
    eval (A.assignment F c) (M.source q b l) = projection F (A.part (sourceSide l) q b) := by
  rw [eval_source, assignment]
  rfl

theorem eval_shift (s : Shift) :
    eval (A.assignment F c) (M.shiftWord s) =
      shiftMatrix (constant F 2) (constant F 2⁻¹) s := by
  rw [eval_shiftWord, assignment, assignment]

theorem eval_ite (p : Prop) [Decidable p] (x y : M.Word) :
    eval (A.assignment F c) (if p then x else y) =
      if p then eval (A.assignment F c) x else eval (A.assignment F c) y := by
  split <;> rfl

theorem part_split (s : Fin 2) (q : Fin M.states) :
    projection F (A.region s q) = projection F (A.part s q 0) + projection F (A.part s q 1) := by
  apply projection_split
  · intro i
    unfold part
    split <;> simp
  · intro i
    unfold part
    split <;> simp

theorem part_zero (s : Fin 2) {q : Fin M.states} {j : Fin M.counters} (hq : M.test q = some j) :
    powers F (A.value j) * projection F (A.part s q 0) = projection F (A.part s q 0) := by
  apply powers_zero
  intro i hi
  by_contra h
  have H := hi.2
  simp [tested, hq, h] at H

variable [CharZero F]

theorem part_positive (s : Fin 2) {q : Fin M.states} {j : Fin M.counters}
    (hq : M.test q = some j) :
    projection F (A.part s q 1) = testInverse F (A.tested q) * (powers F (A.value j) - 1) *
      projection F (A.part s q 1) := by
  rw [show A.tested q = A.value j by funext i; simp [tested, hq]]
  apply powers_positive
  intro i hi h
  have H := hi.2
  simp [tested, hq, h] at H

set_option maxHeartbeats 2400000 in
include hk hw hr hl in
theorem satisfies (e : Equation M.states M.counters) (hne : e ≠ .clockStepCover) :
    eval (A.assignment F c) (M.system e).1 = eval (A.assignment F c) (M.system e).2 := by
  cases e <;> simp only [system, hk, ↓reduceDIte, commute, eval, eval_ite, eval_sumFin,
    eval_sub, assignment]
  case inverseLeft => exact constant_inverse F
  case clockCover => exact c.start_cover F
  case clockStartSupport => exact c.start_support F _
  case clockStartCommute => exact constant_comm _ _ _
  case clockZeroTest => exact powers_zero F c.exponent_zero
  case clockZeroSub => simp
  case clockPositiveSub => simp
  case clockStepCover => contradiction
  case clockStepSupport => exact c.step_support F _
  case clockStepCommute => exact constant_comm _ _ _
  case clockStepShift => exact c.step_shift F _
  case clockPositiveTest => exact powers_positive F c.exponent_pos
  case inputSplit =>
    exact projection_split F A.input_partition (fun _ h h' => h.2.ne h'.2)
  case inputIdempotent b =>
    split <;> exact (projection_sub F (fun _ h => h)).symm
  case inputCommute => exact constant_comm _ _ _
  case inputCounterCommute => split <;> exact powers_comm _ _ _
  case inputStartSub => exact projection_sub F (fun _ hi => hi.1)
  case inputStartZero =>
    apply powers_zero
    intro i hi
    simp [value, hi.1, hi.2]
  case inputStepSupport => exact A.input_support F _
  case inputStepCommute => exact constant_comm _ _ _
  case inputStepShift => exact A.input_shift F hk _
  case inputStepRetraction => exact A.input_inverse F _ _
  case entrySupport => exact A.entry_support F
  case entryCommute => exact constant_comm _ _ _
  case entryCounter => exact A.entry_counter F _
  case entryRetraction => exact A.entry_inverse F
  case split s q =>
    cases hq : M.test q with
    | none => rfl
    | some j => exact A.part_split F s q
  case zeroTest s q =>
    cases hq : M.test q with
    | none => rfl
    | some j => exact A.part_zero F s hq
  case positiveTest s q =>
    cases hq : M.test q with
    | none => rfl
    | some j =>
      simp only [eval, eval_sub, assignment]
      exact A.part_positive F s hq
  case branchCommute s q b =>
    cases M.test q with
    | none => rfl
    | some j => simp only [eval, assignment]; exact constant_comm _ _ _
  case branchCounterCommute s q b =>
    cases M.test q with
    | none => rfl
    | some j => simp only [eval, assignment]; exact powers_comm _ _ _
  case primarySupport q b a =>
    cases hq : M.test q with
    | none => rfl
    | some j => exact A.primary_support hr hq F a
  case primaryCommute q b a =>
    cases M.test q with
    | none => rfl
    | some j => simp only [eval, assignment]; exact constant_comm _ _ _
  case primaryTransport q b a i =>
    cases hq : M.test q with
    | none => rfl
    | some j =>
      simp only [eval, assignment, eval_shift]
      exact A.primary_counter hr hq F hw a i
  case primaryRetraction q b a a' =>
    cases hq : M.test q with
    | none => rfl
    | some j =>
      simp only [eval, assignment, eval_ite]
      exact A.primary_inverse hr hq F a a'
  case secondarySupport q b a =>
    cases hq : M.test q with
    | none => rfl
    | some j =>
      by_cases ha : (M.edge q b).label.Active a
      · simp only [ha, ↓reduceIte, eval, eval_ite, assignment, eval_source_eq]
        have H := A.secondary_support hr hq F ha
        split
        · next h =>
          have hs : sourceSide a = 1 := by
            rw [h] at ha
            simp [sourceSide, show a.val < 32 from ha]
          rwa [hs] at H
        · exact H
      · simp only [ha, ↓reduceIte, zeroEquation]
  case secondaryCommute q b a =>
    cases M.test q with
    | none => rfl
    | some j =>
      by_cases ha : (M.edge q b).label.Active a
      · simp only [ha, ↓reduceIte, eval, assignment]
        exact constant_comm _ _ _
      · simp only [ha, ↓reduceIte, zeroEquation]
  case secondaryTransport q b a i =>
    cases hq : M.test q with
    | none => rfl
    | some j =>
      by_cases ha : (M.edge q b).label.Active a
      · simp only [ha, ↓reduceIte, eval, assignment, eval_shift]
        exact A.secondary_counter hr hq F hw ha i
      · simp only [ha, ↓reduceIte, zeroEquation]
  case secondaryRetraction q b a a' =>
    cases hq : M.test q with
    | none => rfl
    | some j =>
      by_cases hn : (M.edge q b).label = Label.divide
      · simp only [hn, ↓reduceIte, zeroEquation]
      · by_cases ha : (M.edge q b).label.Active a ∧ (M.edge q b).label.Active a'
        · simp only [hn, ha, and_self, ↓reduceIte, eval, eval_ite, assignment, eval_source_eq]
          exact A.secondary_inverse hr hq F hn ha.1 ha.2
        · simp only [hn, ha, ↓reduceIte, zeroEquation]
  case secondaryCover q b =>
    cases hq : M.test q with
    | none => rfl
    | some j =>
      by_cases hn : (M.edge q b).label = Label.divide
      · simp only [hn, ↓reduceIte, eval, eval_sumFin, assignment]
        exact A.secondary_cover hr hq F hn
      · simp only [hn, ↓reduceIte, zeroEquation]
  case mergeSupport s =>
    have H := A.merge_support F hr hl s
    by_cases h : s = 0 <;> simpa only [mergeSource, h, ↓reduceIte] using H
  case mergeCommute => exact constant_comm _ _ _
  case mergeShift => exact A.merge_counter F hr hl hk _
  case mergeRetraction s u =>
    have H := A.merge_inverse F hr hl s u
    by_cases h : s = 0 <;> simpa only [mergeSource, h, ↓reduceIte] using H
  case outputSplit =>
    apply projection_split
    · intro i
      unfold block positive row
      by_cases h : (A.read i).time = 0 <;> simp [h]
    · exact fun _ h h' => h'.2 h.2
  case outputZeroTest =>
    apply powers_zero
    intro i hi
    simp [value, hi.1, hi.2]
  case outputPositiveTest =>
    apply powers_positive
    intro i hi
    have H : (A.read i).row = .output := hi.1
    simpa [value, H] using hi.2
  case outputCommute => exact constant_comm _ _ _
  case outputCounterCommute => split <;> exact powers_comm _ _ _
  case outputSupport => exact A.output_support F _
  case outputMapCommute => exact constant_comm _ _ _
  case outputMapCounter => exact A.output_counter F hk _
  case outputCover => exact A.output_cover F

end Multiplicity.Layout

end B0179.Machine
