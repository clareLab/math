module

public import B0198.Signs.GlobalSign

public section

namespace B0200

open B0198.Arithmetic B0198.Twists NumberField InfinitePlace Completion
open scoped Classical

theorem quadraticNorm_neg_one_iff (c : ℝ) : quadraticNorm c (-1) ↔ 0 < c := by
  constructor
  · rintro ⟨X, Y, h⟩
    by_contra hc
    replace hc := not_lt.mp hc
    nlinarith [sq_nonneg X, sq_nonneg Y, mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg Y)]
  · intro hc
    refine ⟨0, (Real.sqrt c)⁻¹, ?_⟩
    rw [inv_pow, Real.sq_sqrt hc.le, mul_inv_cancel₀ hc.ne']
    norm_num

variable {F : Type} [Field F]

theorem quadraticNorm_iff_pos {v : InfinitePlace F} (hv : v.IsReal) (c : v.Completion) :
    quadraticNorm c (-1) ↔ 0 < ringEquivRealOfIsReal hv c := by
  rw [← quadraticNorm_neg_one_iff]
  set e := ringEquivRealOfIsReal hv
  constructor
  · rintro ⟨X, Y, h⟩
    exact ⟨e X, e Y, by rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, ← h, map_neg, map_one]⟩
  · rintro ⟨X, Y, h⟩
    refine ⟨e.symm X, e.symm Y, e.injective ?_⟩
    rw [map_neg, map_one, h, map_sub, map_mul, map_pow, map_pow, e.apply_symm_apply,
      e.apply_symm_apply]

theorem localSign_mul_neg_one {v : InfinitePlace F} (hv : v.IsReal)
    (η : SquareClass v.Completion) :
    localSign (η * QuotientGroup.mk (-1)) = -localSign η := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective η
  rw [← QuotientGroup.mk_mul]
  unfold localSign
  rw [if_congr (quadraticNorm_out _ _) rfl rfl, if_congr (quadraticNorm_out _ _) rfl rfl,
    if_congr (quadraticNorm_iff_pos hv _) rfl rfl, if_congr (quadraticNorm_iff_pos hv _) rfl rfl]
  have hy : ringEquivRealOfIsReal hv y.val ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact y.ne_zero
  simp only [Units.val_neg, mul_neg, mul_one, map_neg]
  split_ifs with h1 h2 h2
  · exfalso
    linarith
  · simp
  · simp
  · exfalso
    replace h1 := not_lt.mp h1
    replace h2 := not_lt.mp h2
    exact hy (le_antisymm h2 (neg_nonpos.mp h1))

end B0200
