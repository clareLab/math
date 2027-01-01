module

public import B0198.RamifiedCharacters.Algebra.AffineIsometries
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

theorem affine_difference_span : Statements.AffineDifferenceSpan := by
  intro A G I V _ _ _ _ ρ one mul c hc w b L y z
  have gen (g : G) (i j : I) : ρ g (w i) - c g - w j ∈ L :=
    Submodule.subset_span ⟨g, i, j, rfl⟩
  have unit : c 1 = 0 := by
    have e := hc 1 1
    rw [one_mul, one] at e
    exact add_left_cancel (e.symm.trans (add_zero (c 1)).symm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    have le : L ≤ L.comap (ρ g) := by
      apply Submodule.span_le.mpr
      rintro x ⟨h, i, j, rfl⟩
      change ρ g (ρ h (w i) - c h - w j) ∈ L
      have m := L.sub_mem (gen (g * h) i b) (gen g j b)
      rw [mul, hc] at m
      convert m using 1
      rw [map_sub, map_sub]
      abel
    exact fun _ hx => le hx
  · have eq (g : G) (i j : I) : ρ g (y i) - z g - y j = ρ g (w i) - c g - w j := by
      simp only [y, z, map_sub]
      abel
    simp only [L, affineDifferenceSpan, eq]
  · intro i
    simpa only [one, unit, sub_zero] using gen 1 i b
  · intro g
    have neg : z g = -(ρ g (w b) - c g - w b) := by unfold z; abel
    rw [neg]
    exact L.neg_mem (gen g b b)
  intro g h
  simp only [z, mul, hc, map_sub]
  abel

end B0198.RamifiedCharacters
