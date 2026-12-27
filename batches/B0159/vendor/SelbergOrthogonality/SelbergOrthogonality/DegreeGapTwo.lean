module

public import SelbergOrthogonality.GapTwo.Assemble

@[expose] public section

noncomputable section

namespace Selberg

theorem no_degree_between_one_and_two : ∀ (b : Coeff) (A : Archimedean) (m : ℕ) (g : ℂ → ℂ),
    SelbergClass b → Continuation b A m g → 1 < A.degree → A.degree < 2 → False :=
  fun _ _ _ _ hb h h1 h2 => GapTwo.gap_two h hb.1 ⟨h1, h2⟩

end Selberg
