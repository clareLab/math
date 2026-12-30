module

public import B0192.Sylvester.ScalarFactorization
public import B0192.Hughes.Expansion

public section

namespace B0192

open Matrix SkewLaurentSeries

variable {E D : Type*} [DivisionRing E] [DivisionRing D] {ι κ μ : Type*} [Fintype κ]
  {f : E →+* D} {Z : Matrix κ μ D}

theorem IndependentRowsOver.eq_zero_of_mul_constant (hi : IndependentRowsOver f Z)
    (V : Matrix ι κ (SkewLaurentSeries D 1))
    (hv : ∀ i j n, (V i j).coeff n ∈ Set.range f)
    (h : V * Z.map (C 1) = 0) : V = 0 := by
  ext i j : 1
  apply (eq_zero_iff_coeff _).mpr
  intro n
  choose c hc using fun k => hv i k n
  have hz (a : μ) : ∑ k, f (c k) * Z k a = 0 := by
    have he : (∑ k, V i k * C 1 (Z k a)) = 0 := congrArg (fun M => M i a) h
    have he' : (∑ k, V i k * C 1 (Z k a)).coeff n = 0 := by rw [he, coeff_zero]
    rw [coeff_sum] at he'
    refine (Finset.sum_congr rfl fun k _ => ?_).trans he'
    rw [hc, C_apply, coeff_mul_single, sub_zero, one_zpow]
    rfl
  change (V i j).coeff n = 0
  rw [← hc, hi c hz j, map_zero]

theorem IndependentRowsOver.eq_of_mul_constant (hi : IndependentRowsOver f Z)
    (W : Matrix ι κ E) (V : Matrix ι κ (SkewLaurentSeries D 1))
    (hv : ∀ i j n, (V i j).coeff n ∈ Set.range f)
    (h : (W.map f * Z).map (C 1) = V * Z.map (C 1)) :
    V = (W.map f).map (C 1) := by
  rw [Matrix.map_mul] at h
  apply sub_eq_zero.mp
  apply hi.eq_zero_of_mul_constant
  · intro i j n
    obtain ⟨a, ha⟩ := hv i j n
    refine ⟨a - if n = 0 then W i j else 0, ?_⟩
    change f _ = (V i j - C 1 (f (W i j))).coeff n
    rw [map_sub, ha, sub_eq_add_neg, sub_eq_add_neg (V i j), coeff_add, coeff_neg,
      C_apply, coeff_single]
    split <;> simp
  · rw [Matrix.sub_mul, h, sub_self]

theorem IndependentRowsOver.eq_of_pivot [DecidableEq κ] [Fintype μ]
    (hi : IndependentRowsOver f Z)
    (W : Matrix ι κ E) (V : Matrix ι κ (SkewLaurentSeries D 1))
    (hv : ∀ i j n, (V i j).coeff n ∈ Set.range f)
    (r : κ → ι) (hw : W.submatrix r id = 1) (hp : V.submatrix r id = 1)
    (h : LinearMap.range (mulVecRight ((W.map f * Z).map (C 1))) ≤
      LinearMap.range (mulVecRight V)) :
    V = (W.map f).map (C 1) := by
  obtain ⟨Y, hy⟩ := (range_mulVecRight_le_iff _ _).mp h
  have hz : (W.submatrix r id).map f * Z = (W.map f * Z).submatrix r id := rfl
  have he : (W.map f * Z).submatrix r id = Z := by
    rw [← hz, hw, Matrix.map_one _ (map_zero f) (map_one f), Matrix.one_mul]
  have hy' : ((W.map f * Z).map (C 1)).submatrix r id = V.submatrix r id * Y :=
    congrArg (fun A => A.submatrix r id) hy
  rw [submatrix_map, he, hp, Matrix.one_mul] at hy'
  exact hi.eq_of_mul_constant W V hv (hy'.symm ▸ hy)

end B0192
