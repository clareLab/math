module

public import B0193.Arithmetic.ClassNorm

public section

namespace B0193

theorem class_norm_invariant : Statements.ClassNormInvariant := by
  intro R S _ _ _ _ _ _ _ N hN σ x
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  rw [ClassGroup.mulEquiv_mk0, hN I (idealNorm R S I) rfl]
  exact hN _ _ (Ideal.relNorm_map_algEquiv σ I.val)

end B0193
