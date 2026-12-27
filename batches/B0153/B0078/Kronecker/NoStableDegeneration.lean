module

public import B0078.Modules.Matrices
public import B0078.OrbitClosure.Family

@[expose] public section

namespace B0078

theorem no_stable_degeneration {k : ℕ} (hk : 1 ≤ k) {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁) :
    ¬ Rep.Degenerates ((M.copies k).sum Z) ((N.copies k).sum Z) := by
  intro h
  obtain ⟨W, ⟨s⟩⟩ := OrbitClosure.exists_ses_of_degenerates h
  exact (no_ses_rep hk Z W).false s

end B0078
