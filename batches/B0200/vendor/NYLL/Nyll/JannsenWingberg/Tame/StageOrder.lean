/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Tame.SplitTameStages
public import Mathlib.GroupTheory.Index

/-! # Orders and unique normal forms in finite tame stages -/

public section

namespace JannsenWingberg.TamePresentation

/-- The order of a finite tame stage is the product of its inertia and Frobenius periods. -/
theorem natCard_stage {q M : ℕ} (hq : 1 < q) (hM : 0 < M) (m : ℕ) :
    Nat.card (Stage q M m) = inertiaPeriod q M m * frobeniusPeriod M m := by
  obtain ⟨hf, h, E, _, _⟩ := exists_stage_marked_mulEquiv_split hq hM m
  exact (Nat.card_congr E.toEquiv).trans (natCard_finiteTameGroup hf h)

/-- The index of the stage kernel in terms of the initial period and the stage number. -/
theorem index_stageKernel {q M : ℕ} (hq : 1 < q) (hM : 0 < M) (m : ℕ) :
    (stageKernel q M m).index = (q ^ (M * m.factorial) - 1) * (M * m.factorial) :=
  natCard_stage hq hM m

/-- Every stage element has unique exponents for tame inertia followed by Frobenius,
with each exponent taken in its respective period. -/
theorem stage_powers_bijective {q M : ℕ} (hq : 1 < q) (hM : 0 < M) (m : ℕ) :
    Function.Bijective (fun ij : Fin (inertiaPeriod q M m) × Fin (frobeniusPeriod M m) =>
      stageProjection q M m (tau q) ^ ij.1.val * stageProjection q M m (sigma q) ^ ij.2.val) := by
  let : Finite (Stage q M m) := stage_finite hq hM m
  apply (stage_powers_surjective hq hM m).bijective_of_nat_card_le
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, natCard_stage hq hM m]

end JannsenWingberg.TamePresentation
