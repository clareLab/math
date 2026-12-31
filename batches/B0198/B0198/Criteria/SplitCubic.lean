module

public import B0198.Criteria.Curves.SplitCubic
public import B0198.Criteria.Galois.Residual
public import B0198.Criteria.Galois.Divisibility
public import B0198.Criteria.Galois.Powers
public import B0198.Criteria.Galois.QuadraticSigns
public import B0198.Criteria.Galois.Embeddings
public import B0198.Criteria.Galois.Spanning
public import B0198.Ranks.EllipticCurves

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Twists WeierstrassCurve.Affine
open scoped Classical

section Points

variable {F L : Type} [Field F] [Field L] [Algebra F L] [Algebra ℚ L] [CharZero L] {a b : ℚ}

theorem conjugation_fix (τ : Gal(L/ℚ)) (P : geometricPoints L (splitCubic F a b))
    (hP : 2 • P = 0) : conjugation L a b τ P = P := by
  rcases eq_root_of_two_smul (hasCubicRoots_splitCubic L a b) two_ne_zero P hP with
    h | ⟨x, hx, rfl, h⟩
  · rw [h, map_zero]
  · rw [conjugation_some τ hx (nonsingular_conjugate L a b τ hx), Point.some.injEq, map_zero]
    refine ⟨?_, rfl⟩
    rcases h with rfl | rfl | rfl
    · exact map_zero τ
    · exact map_ratCast τ a
    · exact map_ratCast τ b

theorem exists_galois_data [IsAlgClosed L] [IsGalois ℚ L]
    (hab : IndependentSquareClasses ![-1, a, b, b - a]) :
    ∃ (Q₀ Q₁ T₀ T₁ : geometricPoints L (splitCubic F a b)) (τ υ : Gal(L/ℚ)),
      2 • Q₀ = T₀ ∧ 2 • Q₁ = T₁ ∧ 2 • T₀ = 0 ∧ 2 • T₁ = 0 ∧
      (∀ P : geometricPoints L (splitCubic F a b), 2 • P = 0 → ∃ α β : ℕ, P = α • T₀ + β • T₁) ∧
      conjugation L a b τ Q₀ = Q₀ + T₁ ∧ conjugation L a b τ Q₁ = Q₁ ∧
      conjugation L a b υ Q₀ = Q₀ ∧ conjugation L a b υ Q₁ = Q₁ + T₀ := by
  have hd0 := ne_zero_of_independent hab
  have ha : a ≠ 0 := by simpa using hd0 1
  have hb : b ≠ 0 := by simpa using hd0 2
  have hba : b - a ≠ 0 := by simpa using hd0 3
  have ha' : (a : L) ≠ 0 := Rat.cast_ne_zero.mpr ha
  have hb' : (b : L) ≠ 0 := Rat.cast_ne_zero.mpr hb
  have hab' : (a : L) ≠ b := fun e => hba (by rw [Rat.cast_injective e, sub_self])
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) two_pos
  obtain ⟨sa, hsa⟩ := IsAlgClosed.exists_pow_nat_eq (a : L) two_pos
  obtain ⟨sb, hsb⟩ := IsAlgClosed.exists_pow_nat_eq (b : L) two_pos
  obtain ⟨sc, hsc⟩ := IsAlgClosed.exists_pow_nat_eq ((b : L) - a) two_pos
  set s : Fin 4 → L := ![i, sa, sb, sc] with hs_def
  have hs : ∀ j, s j ^ 2 = algebraMap ℚ L (![-1, a, b, b - a] j) := by
    intro j
    fin_cases j <;> simp [s, hi, hsa, hsb, hsc, eq_ratCast]
  obtain ⟨τ, hτ⟩ := exists_rootSign_eq hs hab ![0, 0, 1, 0]
  obtain ⟨υ, hυ⟩ := exists_rootSign_eq hs hab ![0, 0, 0, 1]
  have hτi : τ i = i := apply_root_eq_self (s := s) (i := 0) (by rw [hτ]; rfl)
  have hτa : τ sa = sa := apply_root_eq_self (s := s) (i := 1) (by rw [hτ]; rfl)
  have hτb : τ sb = -sb := apply_root_eq_neg hs (i := 2) (by rw [hτ]; rfl)
  have hτc : τ sc = sc := apply_root_eq_self (s := s) (i := 3) (by rw [hτ]; rfl)
  have hυi : υ i = i := apply_root_eq_self (s := s) (i := 0) (by rw [hυ]; rfl)
  have hυa : υ sa = sa := apply_root_eq_self (s := s) (i := 1) (by rw [hυ]; rfl)
  have hυb : υ sb = sb := apply_root_eq_self (s := s) (i := 2) (by rw [hυ]; rfl)
  have hυc : υ sc = -sc := apply_root_eq_neg hs (i := 3) (by rw [hυ]; rfl)
  have hi0 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  have hsa0 : sa ≠ 0 := by
    rintro rfl
    exact ha' (by rw [← hsa]; ring)
  have hsb0 : sb ≠ 0 := by
    rintro rfl
    exact hb' (by rw [← hsb]; ring)
  have hsc0 : sc ≠ 0 := by
    rintro rfl
    exact sub_ne_zero.mpr hab'.symm (by rw [← hsc]; ring)
  have hW := hasCubicRoots_splitCubic (F := F) L a b
  have hT₀ := hW.nonsingular (Ne.symm ha') (Ne.symm hb')
  have hT₁ := hW.swap.nonsingular ha' hab'
  have hα : i * sa ≠ 0 := mul_ne_zero hi0 hsa0
  have hβ : i * sb ≠ 0 := mul_ne_zero hi0 hsb0
  have h₁ : (a : L) = 0 - (i * sa) ^ 2 := by rw [mul_pow, hi, hsa]; ring
  have h₂ : (b : L) = 0 - (i * sb) ^ 2 := by rw [mul_pow, hi, hsb]; ring
  have h₂' : (b : L) = 0 - (-(i * sb)) ^ 2 := by rw [neg_sq]; exact h₂
  have hsq : (i * sa + i * sb) * (i * sa - i * sb) ≠ 0 := by
    have e : (i * sa + i * sb) * (i * sa - i * sb) = b - a := by
      linear_combination h₁ - h₂
    rw [e]
    exact sub_ne_zero.mpr hab'.symm
  have hαβ : i * sa + i * sb ≠ 0 := left_ne_zero_of_mul hsq
  have hαβ' : i * sa + -(i * sb) ≠ 0 := by
    rw [← sub_eq_add_neg]; exact right_ne_zero_of_mul hsq
  have hQ₀ := nonsingular_quarter hW h₁ h₂ two_ne_zero hα hβ hαβ
  have hQ₀' := nonsingular_quarter hW h₁ h₂' two_ne_zero hα (neg_ne_zero.mpr hβ) hαβ'
  have hδ : i * sc ≠ 0 := mul_ne_zero hi0 hsc0
  have k₁ : (0 : L) = a - sa ^ 2 := by rw [hsa]; ring
  have k₂ : (b : L) = a - (i * sc) ^ 2 := by rw [mul_pow, hi, hsc]; ring
  have k₂' : (b : L) = a - (-(i * sc)) ^ 2 := by rw [neg_sq]; exact k₂
  have hsq' : (sa + i * sc) * (sa - i * sc) ≠ 0 := by
    have e : (sa + i * sc) * (sa - i * sc) = b := by linear_combination k₁ - k₂
    rw [e]
    exact hb'
  have hγδ : sa + i * sc ≠ 0 := left_ne_zero_of_mul hsq'
  have hγδ' : sa + -(i * sc) ≠ 0 := by
    rw [← sub_eq_add_neg]; exact right_ne_zero_of_mul hsq'
  have hQ₁ := nonsingular_quarter hW.swap k₁ k₂ two_ne_zero hsa0 hδ hγδ
  have hQ₁' := nonsingular_quarter hW.swap k₁ k₂' two_ne_zero hsa0 (neg_ne_zero.mpr hδ) hγδ'
  refine ⟨.some _ _ hQ₀, .some _ _ hQ₁, .some _ _ hT₀, .some _ _ hT₁, τ, υ,
    two_smul_quarter hW h₁ h₂ two_ne_zero hα hβ hαβ hQ₀ hT₀,
    two_smul_quarter hW.swap k₁ k₂ two_ne_zero hsa0 hδ hγδ hQ₁ hT₁,
    two_smul_root hW hT₀, two_smul_root hW hT₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    rcases eq_root_of_two_smul hW two_ne_zero P hP with h | ⟨x, hx, rfl, h⟩
    · exact ⟨0, 0, by rw [h]; simp⟩
    · rcases h with rfl | rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
      · exact ⟨1, 1, by rw [one_smul, one_smul, root_add_root hW (Ne.symm ha') hT₀ hT₁ hx]⟩
  · rw [conjugation_some τ hQ₀ (nonsingular_conjugate L a b τ hQ₀), ← quarter_neg_eq_add hW h₁ h₂
      hα hαβ hQ₀ hQ₀' hT₁, Point.some.injEq]
    constructor <;> simp only [map_add, map_mul, map_zero, hτi, hτa, hτb] <;> ring
  · rw [conjugation_some τ hQ₁ (nonsingular_conjugate L a b τ hQ₁), Point.some.injEq]
    constructor <;> simp only [map_add, map_mul, map_ratCast, hτi, hτa, hτc]
  · rw [conjugation_some υ hQ₀ (nonsingular_conjugate L a b υ hQ₀), Point.some.injEq]
    constructor <;> simp only [map_add, map_mul, map_zero, hυi, hυa, hυb]
  · rw [conjugation_some υ hQ₁ (nonsingular_conjugate L a b υ hQ₁), ← quarter_neg_eq_add
      hW.swap k₁ k₂ hsa0 hγδ hQ₁ hQ₁' hT₀, Point.some.injEq]
    constructor <;> simp only [map_add, map_mul, map_ratCast, hυi, hυa, hυc] <;> ring

end Points

end B0198.Criteria
