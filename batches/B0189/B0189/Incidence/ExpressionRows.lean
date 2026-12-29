module

public import B0189.Incidence.MultiplicationRows

@[expose] public section

noncomputable section

namespace B0189.Incidence.MeasurementRow.Resolution

open PlaneConfiguration
open scoped Classical

variable {n : ℕ} {p : Resolution n} {J : Type} {v : J → MeasurementRow}
  {a b : Scalar n} {u w : Expression J}

inductive Evaluation (p : Resolution n) (v : J → MeasurementRow) :
    Expression J → Scalar n → Prop where
  | input {a : Scalar n} (j : J) : p.Point (v j) a 0 1 → Nonnegative a →
      Evaluation p v (.variable j) a
  | add {a b : Scalar n} {u w : Expression J} : Evaluation p v u a → Evaluation p v w b →
      Nonnegative (a + b) → Evaluation p v (.add u w) (a + b)
  | mul {a b : Scalar n} {u w : Expression J} : Evaluation p v u a → Evaluation p v w b →
      Nonnegative (a * b) → Evaluation p v (.mul u w) (a * b)

def length : Expression J → ℕ
  | .variable _ => 0
  | .add x y => length x + length y + 7
  | .mul x y => length x + length y + 6

theorem Evaluation.nonnegative (h : p.Evaluation v u a) : Nonnegative a := by
  cases h <;> assumption

theorem Evaluation.realize (h : p.Evaluation v u a) (hn : 0 < n) :
    ∃ r : Finset MeasurementRow, ProjectiveRows r (length u) (length u * (n - 1)) ∧
      ∀ {s : Finset MeasurementRow} (hs : frameDataRows ⊆ s) (V : J → s),
      (∀ j, (V j).val = v j) → r ⊆ s →
      ∃ M : s, (plane hs).Represents V u M ∧ p.Point M.val a 0 1 := by
  induction h with
  | input j h _ =>
    refine ⟨∅, ⟨⟨by simp, by simp [excess]⟩, by simp⟩, ?_⟩
    intro s hs V hv _
    exact ⟨V j, .input j, by rw [hv]; exact h⟩
  | @add a b u w hu hw hc iu iw =>
    obtain ⟨r, hr, er⟩ := iu
    obtain ⟨t, ht, et⟩ := iw
    refine ⟨r ∪ t ∪ p.rows (additionRows a b), ?_, ?_⟩
    · simpa only [length, Nat.add_mul] using
        (hr.union ht).union (p.rows_bounds (additionRows a b) hn)
    · intro s hs V hv h
      obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp h
      obtain ⟨h₃, h₄⟩ := Finset.union_subset_iff.mp h₁
      obtain ⟨A, hA, ha⟩ := er hs V hv h₃
      obtain ⟨B, hB, hb⟩ := et hs V hv h₄
      exact addition hu.nonnegative hw.nonnegative hc h₂ hA hB ha hb
  | @mul a b u w hu hw hc iu iw =>
    obtain ⟨r, hr, er⟩ := iu
    obtain ⟨t, ht, et⟩ := iw
    refine ⟨r ∪ t ∪ p.rows (multiplicationRows a b), ?_, ?_⟩
    · simpa only [length, Nat.add_mul] using
        (hr.union ht).union (p.rows_bounds (multiplicationRows a b) hn)
    · intro s hs V hv h
      obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp h
      obtain ⟨h₃, h₄⟩ := Finset.union_subset_iff.mp h₁
      obtain ⟨A, hA, ha⟩ := er hs V hv h₃
      obtain ⟨B, hB, hb⟩ := et hs V hv h₄
      exact multiplication hu.nonnegative hw.nonnegative hc h₂ hA hB ha hb

def Equation (v : J → MeasurementRow) (u w : Expression J) (k l : ℕ) :=
  ∃ r : Finset MeasurementRow, ProjectiveRows r k l ∧
    ∀ {s : Finset MeasurementRow} (hs : frameDataRows ⊆ s) (V : J → s),
    (∀ j, (V j).val = v j) → r ⊆ s → (plane hs).Equality V u w

theorem Evaluation.equation (hu : p.Evaluation v u a) (hw : p.Evaluation v w b)
    (hn : 0 < n) (he : ∀ i, p.effect i ≠ 0 → a.1 i = b.1 i ∧ a.2 i = b.2 i) :
    Equation v u w (length u + length w + 1) ((length u + length w + 1) * (n - 1)) := by
  obtain ⟨r, hr, er⟩ := hu.realize hn
  obtain ⟨t, ht, et⟩ := hw.realize hn
  refine ⟨r ∪ t ∪ p.rows (equalityRows a), ?_, ?_⟩
  · simpa only [Nat.add_mul] using (hr.union ht).union (p.rows_bounds (equalityRows a) hn)
  · intro s hs V hv h
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp h
    obtain ⟨h₃, h₄⟩ := Finset.union_subset_iff.mp h₁
    obtain ⟨A, hA, ha⟩ := er hs V hv h₃
    obtain ⟨B, hB, hb⟩ := et hs V hv h₄
    exact equality hu.nonnegative he h₂ hA hB ha hb

end B0189.Incidence.MeasurementRow.Resolution

end
