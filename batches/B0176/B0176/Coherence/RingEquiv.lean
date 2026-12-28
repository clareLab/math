module

public import B0176.Statements.Auxiliary

@[expose] public section

noncomputable section

namespace B0176

universe u v

variable {S : Type u} {T : Type v} [Ring S] [Ring T]

theorem map_symm_map (e : S ≃+* T) {m n : ℕ} (A : Mat T m n) : (A.map e.symm).map e = A := by
  ext i j
  simp

theorem IsRightCoherent.of_ringEquiv (e : S ≃+* T) (h : IsRightCoherent S) :
    IsRightCoherent T := by
  intro a b A
  obtain ⟨l, U, hU, hspan⟩ := h (A.map e.symm)
  refine ⟨l, U.map e, ?_, ?_⟩
  · rw [← map_symm_map e A, ← Matrix.map_mul, hU, Matrix.map_zero _ (map_zero e)]
  · intro y hy
    obtain ⟨d, hd⟩ := hspan (y.map e.symm) (by
      rw [← Matrix.map_mul, hy, Matrix.map_zero _ (map_zero e.symm)])
    refine ⟨d.map e, ?_⟩
    rw [← Matrix.map_mul, ← hd, map_symm_map]

theorem IsRightCoherent.ringEquiv_iff (e : S ≃+* T) : IsRightCoherent S ↔ IsRightCoherent T :=
  ⟨IsRightCoherent.of_ringEquiv e, IsRightCoherent.of_ringEquiv e.symm⟩

end B0176
