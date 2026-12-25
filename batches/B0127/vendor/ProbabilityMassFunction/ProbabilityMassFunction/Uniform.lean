-- Ported to Lean v4.36.0 and Mathlib fc4f59e: copied from Mathlib c55e6e7; see NOTICE.
/-
Copyright (c) 2024 Josha Dekker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josha Dekker, Devon Tuma, Kexing Ying
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace PMF

variable {α : Type*}

open scoped NNReal ENNReal

section UniformOn

/-- Uniform distribution taking the same non-zero probability on the nonempty finset `s` -/
noncomputable def uniformOn (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine ofFinset (fun a => if a ∈ s then s.card⁻¹ else 0) s ?_ ?_
  · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have : (s.card : ℝ≥0∞) ≠ 0 := by
      simpa only [Ne, Nat.cast_eq_zero, Finset.card_eq_zero] using
        Finset.nonempty_iff_ne_empty.1 hs
    exact ENNReal.mul_inv_cancel this <| ENNReal.natCast_ne_top s.card
  · exact fun x hx => by simp only [hx, ite_false]

variable {s : Finset α} (hs : s.Nonempty) {a : α}

open scoped Classical in
@[simp]
theorem uniformOn_apply (a : α) :
    uniformOn s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

theorem uniformOn_apply_of_mem (ha : a ∈ s) : uniformOn s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  simp [ha]

theorem uniformOn_apply_of_notMem (ha : a ∉ s) : uniformOn s hs a = 0 := by simp [ha]

@[simp]
theorem support_uniformOn : (uniformOn s hs).support = s := by
  ext a
  simp [mem_support_iff]

theorem mem_support_uniformOn_iff (a : α) : a ∈ (uniformOn s hs).support ↔ a ∈ s := by
  simp

end UniformOn

section Uniform

/-- The uniform pmf taking the same uniform value on all of the fintype `α` -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformOn Finset.univ Finset.univ_nonempty

variable [Fintype α] [Nonempty α]

@[simp]
theorem uniform_apply (a : α) : uniform α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [uniform, Finset.mem_univ, uniformOn_apply]

@[simp]
theorem support_uniform (α : Type*) [Fintype α] [Nonempty α] :
    (uniform α).support = ⊤ :=
  Set.ext fun x => by simp [mem_support_iff]

theorem mem_support_uniform (a : α) : a ∈ (uniform α).support := by simp

end Uniform

end PMF
