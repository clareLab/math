module

public import B0209.Separation

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements

open scoped ComplexOrder

def scalarState : TracialState ℂ where
  toLinearMap := LinearMap.id
  map_one := rfl
  nonneg a := by
    rw [LinearMap.id_apply]
    exact star_mul_self_nonneg a
  map_mul_comm a b := by
    rw [LinearMap.id_apply, LinearMap.id_apply, mul_comm]

abbrev extremalOutcome (s : SquareOutcome) : Prop :=
  s = (1, false, false) ∨ s = (2, false, false) ∨ s = (3, false, false) ∨ s = (4, false, false)

theorem extremalOutcome_confusable :
    ∀ s t, extremalOutcome s → extremalOutcome t → squareConfusable s t := by
  decide +kernel

theorem extremalOutcome_row : ∀ s : SquareOutcome, s.1.val = 0 → ¬ extremalOutcome s := by
  decide +kernel

def extremalFamily (s : SquareOutcome) : ℂ := if extremalOutcome s then 1 else 0

theorem trace_inequality_attained : ∃ (A : Type) (_ : CStarAlgebra A) (τ : TracialState A)
    (p : SquareOutcome → A),
    (∀ s, sixteenOutcome s → s.1.val = 0 → ∃ b : A, p s = star b * b ∧ ‖b‖ ≤ 1) ∧
    (∀ s, sixteenOutcome s → s.1.val ≠ 0 → IsStarProjection (p s)) ∧
    (∀ s t, sixteenOutcome s → sixteenOutcome t → ¬ (s.1.val = 0 ∧ t.1.val = 0) →
      ¬ squareConfusable s t → p s * p t = 0) ∧
    4 = (∑ s with sixteenOutcome s, τ.toLinearMap (p s)).re := by
  refine ⟨ℂ, inferInstance, scalarState, extremalFamily, fun s _ h0 => ⟨0, ?_, by simp⟩,
    fun s _ _ => ?_, fun s t _ _ _ hst => ?_, ?_⟩
  · rw [extremalFamily, ite_eq_right (extremalOutcome_row s h0), star_zero, zero_mul]
  · rw [extremalFamily]
    split_ifs
    · exact IsStarProjection.one ℂ
    · exact IsStarProjection.zero ℂ
  · by_cases hs : extremalOutcome s
    · by_cases ht : extremalOutcome t
      · exact absurd (extremalOutcome_confusable s t hs ht) hst
      · simp only [extremalFamily, ite_eq_right ht, mul_zero]
    · simp only [extremalFamily, ite_eq_right hs, zero_mul]
  · have e : ∀ s, scalarState.toLinearMap (extremalFamily s) = extremalFamily s := fun _ => rfl
    simp only [e]
    rw [trace_filter_sum]
    simp (disch := decide) only [extremalFamily, ite_eq_left, ite_eq_right]
    norm_num

theorem magicSquareRanksAndRadii : MagicSquareRanksAndRadii := by
  refine ⟨⟨trace_inequality_attained, ?_⟩, cloneTraceBound, fun G hG => ?_⟩
  · rintro x ⟨A, inst, τ, p, hpos, hproj, horth, rfl⟩
    exact squareTraceInequality A inst τ p hpos hproj horth
  · obtain ⟨hT, hA, hP⟩ := magicSquareRanks G hG
    obtain ⟨h1, h2, -, h4⟩ := magicSquareRadii G hG
    exact ⟨hT, hA, hP, h1, h2, h4⟩

end B0209
