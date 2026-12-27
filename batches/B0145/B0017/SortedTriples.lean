module

public import B0017.PlaneModel
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0017.Z4Cube
open B0017.Statements
open Finset
noncomputable section

variable {K : Type} [Field K] {keep : Label → Bool} {v : Label → Triple K}

def Sorted (keep : Label → Bool) (v : Label → Triple K) :=
  ∀ i j : Label, i < j → ∀ k, j < k →
    (det (v i) (v j) (v k) = 0 ↔ Admissible keep i j k)

instance [DecidableEq K] (keep : Label → Bool) (v : Label → Triple K) :
    Decidable (Sorted keep v) := by unfold Sorted; infer_instance

private def Check (t : Label → Bool) (v : Label → Triple K) (i j k : Label) :=
  det (v i) (v j) (v k) = 0 ↔ Admissible t i j k

private theorem flip {i j k : Label} (h : Check keep v i j k) : Check keep v j i k := by
  have eq : ∀ i j, point j i = point i j := by decide +kernel
  have neg : det (v j) (v i) (v k) = -det (v i) (v j) (v k) := by unfold det; ring
  unfold Check Admissible at *
  rw [neg, neg_eq_zero, eq, or_left_comm]
  exact h

private theorem turn {i j k : Label} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : Check keep v i j k) : Check keep v i k j := by
  have fact : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (k ∈ line (point i j) ↔ j ∈ line (point i k)) ∧
      (k ∈ line (point i j) → point i j = point i k) := by decide +kernel
  have neg : det (v i) (v k) (v j) = -det (v i) (v j) (v k) := by unfold det; ring
  obtain ⟨inc, eq⟩ := fact i j k ij ik jk
  unfold Check Admissible at *
  simp only [neg, neg_eq_zero, ij.symm, ik.symm, jk, jk.symm, false_or, ← inc] at *
  by_cases on_ : k ∈ line (point i j)
  · rwa [← eq on_]
  simpa only [on_, false_and] using h

theorem Sorted.checked (ok : Sorted keep v) : Model keep v := by
  intro i j ij k
  by_cases ik : i = k
  · subst k
    exact iff_of_true (by unfold det; ring) (Or.inl rfl)
  by_cases jk : j = k
  · subst k
    exact iff_of_true (by unfold det; ring) (Or.inr (Or.inl rfl))
  have asc (a b c : Label) (ab : a < b) (ac : a ≠ c) (bc : b ≠ c) : Check keep v a b c := by
    rcases lt_or_gt_of_ne bc with lt | gt
    · exact ok a b ab c lt
    rcases lt_or_gt_of_ne ac with alt | agt
    · exact turn alt.ne ab.ne gt.ne (ok a c alt b gt)
    exact turn ac ab.ne gt.ne (flip (show Check keep v c a b from ok c a agt b ab))
  rcases lt_or_gt_of_ne ij with lt | gt
  · exact asc i j k lt ik jk
  exact flip (asc j i k gt jk ik)

end
end B0017.Z4Cube
