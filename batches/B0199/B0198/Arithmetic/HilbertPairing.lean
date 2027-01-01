module

public import B0198.Arithmetic.HilbertPatterns

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] (a b c : Kˣ) (v : Place K)

theorem localNorm_mul_of_same (h : localNorm a b v ↔ localNorm a c v) :
    localNorm a (b * c) v := by
  by_cases hn : nonsplit a v
  · obtain ⟨U, hU⟩ : ∃ U : Finset (PrimeIdeal K), v ∈ allPlaces U := by
      cases v with
      | inl p => exact ⟨{p}, inl_mem_disjSum.mpr (mem_singleton_self _)⟩
      | inr w => exact ⟨∅, inr_mem_disjSum.mpr (mem_univ w)⟩
    obtain ⟨S, hS, _, _, hi, _⟩ := normPlaces_extension a (nonsplit_not_square a v hn) U
    have hv : v ∈ allPlaces S := disjSum_mono hS (Subset.refl _) hU
    let f (w : Place K) := if w = v then c else b
    obtain ⟨x, hx⟩ := exists_localSquare_pattern S f
    have he (w : Place K) (hw : w ∈ allPlaces S) : localNorm a (x⁻¹ * f w) w :=
      localNorm_of_square_right a _ _ (hx w hw)
    have ht : x⁻¹ * b ∈ localNormSubgroup a (allPlaces S) := by
      apply localNorm_of_same_pattern a S hi
      intro w hw
      rw [localNorm_iff_of_mul a _ _ _ (he w (mem_filter.mp hw).1)]
      unfold f
      split
      · subst w
        exact h.symm
      · exact Iff.rfl
    have hc := he v hv
    rw [show f v = c from ite_eq_left rfl] at hc
    have hm := localNorm_mul a _ _ v (localNorm_inv a _ v (ht v hv)) hc
    have hs : localNorm a (b * b) v :=
      localNorm_of_quadraticNorm a _ (by
        rw [Units.val_mul, ← sq]; exact quadraticNorm_of_square _ _) v
    have hf := localNorm_mul a _ _ v hs hm
    rwa [show b * b * ((x⁻¹ * b)⁻¹ * (x⁻¹ * c)) = b * c by group] at hf
  · exact (hilbertSymbol_eq_zero a _ v).mp (hilbertSymbol_split a _ v hn)

theorem hilbertSymbol_mul : hilbertSymbol a (b * c) v =
    hilbertSymbol a b v + hilbertSymbol a c v := by
  have he : localNorm a (b * c) v ↔ (localNorm a b v ↔ localNorm a c v) := by
    refine ⟨fun h => ?_, localNorm_mul_of_same a b c v⟩
    constructor
    · intro hb
      simpa using localNorm_mul a _ _ v (localNorm_inv a _ v hb) h
    · intro hc
      simpa using localNorm_mul a _ _ v h (localNorm_inv a _ v hc)
  unfold hilbertSymbol
  rw [he]
  by_cases hb : localNorm a b v <;> by_cases hc : localNorm a c v <;>
    simp [hb, hc, show (1 : ZMod 2) + 1 = 0 by decide]

theorem hilbertSymbol_mul_left : hilbertSymbol (a * b) c v =
    hilbertSymbol a c v + hilbertSymbol b c v := by
  rw [hilbertSymbol_symm, hilbertSymbol_mul, hilbertSymbol_symm c, hilbertSymbol_symm c]

end B0198.Arithmetic
