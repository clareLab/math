module

public import B0068.Statements.Main
public import B0068.Median.Odd

@[expose] public section

namespace B0068

theorem median_equality : Statements.MedianEquality := by
  intro d k w x hw hV hμ
  classical
  have : NeZero k := neZero_of_firstIntrinsicVolume_pos hμ
  constructor
  · intro h
    obtain ⟨hx, ⟨y₁, y₂, -, hY, hmin⟩ | h⟩ := cases_of_medianValue_eq hw hV hμ h
    · exact ⟨hx, Or.inl ⟨y₁, y₂, hY, hmin⟩⟩
    · exact ⟨hx, Or.inr h⟩
  · rintro ⟨hx, ⟨y₁, y₂, hY, hmin⟩ | h⟩
    · refine medianValue_eq_of_cases hw hx (Or.inl ⟨y₁, y₂, fun he ↦ ?_, hY, hmin⟩)
      obtain ⟨l, hl⟩ := exists_ne_of_firstIntrinsicVolume_pos hμ y₁
      have hxl := hx l
      rw [hY, ← he, Set.pair_eq_singleton, convexHull_singleton] at hxl
      exact hl hxl
    · exact medianValue_eq_of_cases hw hx (Or.inr h)

theorem odd_median_equality : Statements.OddMedianEquality := by
  intro m d hm x hμ
  classical
  exact odd_median_equality_iff hm hμ

end B0068
