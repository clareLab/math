module

public import B0198.RamifiedCharacters.Arithmetic.DecompositionImage

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

theorem involution_pow {Q : Type} [Group Q] {x : Q} (h : x ^ 2 = 1) (n : ℕ) :
    x ^ n = 1 ∨ x ^ n = x := by
  induction n with
  | zero => exact Or.inl (pow_zero _)
  | succ n ih =>
    rw [pow_succ]
    rcases ih with a | a
    · exact Or.inr (by rw [a, one_mul])
    exact Or.inl (by rw [a, ← pow_two, h])

theorem quadratic_inertia_image : Statements.QuadraticInertiaImage := by
  intro F L _ _ _ _ _ p P odd prime lies D x y hx mx hy k Q _ hk ρ cρ dx
  obtain ⟨gen, form⟩ := decomposition_image F L p P odd prime lies x y hx mx hy k hk ρ cρ
  have cent (g : D) : Commute (ρ g) (ρ x) := by
    have mem : g * x * g⁻¹ ∈ P.inertia D :=
      Subgroup.Normal.conj_mem x (show x ∈ P.inertia D from hx) g
    obtain ⟨n, hn⟩ := gen _ mem
    rw [map_mul, map_mul, map_inv] at hn
    rcases involution_pow dx n with h | h
    · rw [h, mul_inv_eq_one, mul_eq_left] at hn
      rw [hn]
      exact Commute.one_right _
    rw [h, mul_inv_eq_iff_eq_mul] at hn
    exact hn
  have cy (g : D) : Commute (ρ g) (ρ y) := by
    obtain ⟨i, j, e⟩ := form g
    rw [e]
    exact ((cent y).symm.pow_left i).mul_left ((Commute.refl _).pow_left j)
  constructor
  · intro g h
    obtain ⟨i, j, e⟩ := form h
    rw [e]
    exact ((cent g).pow_right i).mul_right ((cy g).pow_right j)
  intro g
  obtain ⟨i, j, e⟩ := form g
  refine ⟨j, ?_⟩
  rcases involution_pow dx i with h | h
  · exact Or.inl (by rw [e, h, one_mul])
  exact Or.inr (by rw [e, h])

end B0198.RamifiedCharacters
