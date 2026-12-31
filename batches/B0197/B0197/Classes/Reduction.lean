module

public import B0197.Embedding.Space
public import B0197.Classes.Corollaries
public import B0197.Classes.Rescaling
public import B0197.Classes.Nested

@[expose] public section

namespace B0197

open Statements

noncomputable section

def LatticeBallsUnbounded : Prop :=
  ∀ (k : ℕ) (hk : 0 < k) (l : ℕ), k < l → ∀ C : ℝ, ∃ R : ℕ,
    ¬ BallDistortionLE l (evaluationSpan k hk) R C

theorem heisenbergClassesStrict_of_latticeBallsUnbounded (h : LatticeBallsUnbounded) :
    HeisenbergClassesStrict := by
  intro k hk1
  have hk : 0 < k := hk1
  refine ⟨fun X _ => heisenbergClasses_nested hk1 X, evaluationSpan k hk, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_⟩
  have hg := groupEmbeds_evaluationSpan hk
  have hl := latticeEmbeds_of_groupEmbeds hk hg
  refine ⟨hl, hg, ballsEmbedUniformly_of_latticeEmbeds hl, ?_, ?_, fun l hl' => ?_⟩
  · rintro ⟨c, hc⟩
    obtain ⟨R, hR⟩ := h k hk (k + 1) (Nat.lt_succ_self k) c
    exact hR (ballDistortionLE_of_linear_copies hc R)
  · intro C
    obtain ⟨R, hR⟩ := h k hk (k + 1) (Nat.lt_succ_self k)
      (max C 0 * (3 * (2 * ((k + 1 : ℕ) : ℝ) + 10)))
    refine ⟨R, fun l hl' hb => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ l from hl')
    exact hR (ballDistortionLE_of_add (by omega : 0 < k + 1) m hb)
  · intro r hr hf
    exact ballsEmbedUniformly_of_unbounded (h k hk l hl')
      (ballsEmbedUniformly_of_ball (hk.trans hl') hr hf)

end

end B0197
