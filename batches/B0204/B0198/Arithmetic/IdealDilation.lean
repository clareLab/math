module

public import B0198.Arithmetic.MixedDilation
public import B0198.Arithmetic.RaySectors
public import B0198.Arithmetic.PrincipalRay

@[expose] public section

namespace B0198.Arithmetic

open Module MeasureTheory Metric NumberField InfinitePlace mixedEmbedding
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def placeDilation (d : InfinitePlace K → ℝ) (hd : ∀ w, 0 < d w) :
    mixedSpace K ≃L[ℝ] mixedSpace K where
  toFun x := (fun w => d w.val • x.1 w, fun w => d w.val • x.2 w)
  invFun x := (fun w => (d w.val)⁻¹ • x.1 w, fun w => (d w.val)⁻¹ • x.2 w)
  map_add' x y := by
    exact Prod.ext (funext fun _ => smul_add _ _ _) (funext fun _ => smul_add _ _ _)
  map_smul' r x := by
    exact Prod.ext (funext fun _ => smul_comm _ r _) (funext fun _ => smul_comm _ r _)
  left_inv x := by
    exact Prod.ext (funext fun w => inv_smul_smul₀ (hd w.val).ne' _)
      (funext fun w => inv_smul_smul₀ (hd w.val).ne' _)
  right_inv x := by
    exact Prod.ext (funext fun w => smul_inv_smul₀ (hd w.val).ne' _)
      (funext fun w => smul_inv_smul₀ (hd w.val).ne' _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [NumberField K] in
theorem placeDilation_normAtPlace (d : InfinitePlace K → ℝ) (hd : ∀ w, 0 < d w)
    (w : InfinitePlace K) (x : mixedSpace K) :
    normAtPlace w (placeDilation d hd x) = d w * normAtPlace w x := by
  rcases w.isReal_or_isComplex with h | h
  · rw [normAtPlace_apply_of_isReal h, normAtPlace_apply_of_isReal h]
    exact (norm_smul (d w) (x.1 ⟨w, h⟩)).trans
      (by rw [Real.norm_eq_abs, abs_of_pos (hd w)])
  · rw [normAtPlace_apply_of_isComplex h, normAtPlace_apply_of_isComplex h]
    exact (norm_smul (d w) (x.2 ⟨w, h⟩)).trans
      (by rw [Real.norm_eq_abs, abs_of_pos (hd w)])

theorem placeDilation_norm (d : InfinitePlace K → ℝ) (hd : ∀ w, 0 < d w) (x : mixedSpace K) :
    mixedEmbedding.norm (placeDilation d hd x) =
      (∏ w, d w ^ mult w) * mixedEmbedding.norm x := by
  simp only [mixedEmbedding.norm_apply, placeDilation_normAtPlace, mul_pow, Finset.prod_mul_distrib]

noncomputable abbrev dilatedLattice (I : IntegralIdeal K) (d : InfinitePlace K → ℝ)
    (hd : ∀ w, 0 < d w) :=
  ZLattice.comap ℝ (idealLattice K (FractionalIdeal.mk0 K I))
    (placeDilation d hd).symm.toLinearMap

theorem covolume_dilatedLattice (I : IntegralIdeal K) (d : InfinitePlace K → ℝ)
    (hd : ∀ w, 0 < d w) :
    ZLattice.covolume (dilatedLattice I d hd) volume =
      (∏ w, d w ^ mult w) * ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K I)) := by
  rw [dilatedLattice, covolume_linear_image volume _ (placeDilation d hd),
    mixed_dilation_det _ d hd (placeDilation_normAtPlace d hd)]

theorem idealLattice_norm (I : IntegralIdeal K) (x : mixedSpace K)
    (hx : x ∈ idealLattice K (FractionalIdeal.mk0 K I)) (hn : x ≠ 0) :
    idealNorm I ≤ mixedEmbedding.norm x := by
  obtain ⟨y, hy, rfl⟩ := (mem_integral_lattice I).mp hx
  have hy' : y ≠ 0 := fun h => hn (by simp [h])
  have hd := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hy)
  have he : (0 : ℕ) < Ideal.absNorm (Ideal.span {y}) :=
    Ideal.absNorm_pos_of_nonZeroDivisors (principalIdeal y hy')
  have h := generator_norm (I := principalIdeal y hy') (L := 1) (x := y)
    (by rw [mul_one]; rfl)
  rw [h, show idealNorm (1 : IntegralIdeal K) = 1 by simp [idealNorm], mul_one]
  exact Nat.cast_le.mpr (Nat.le_of_dvd he hd)

theorem mixed_norm_le_one {x : mixedSpace K} (h : ‖x‖ < 1) : mixedEmbedding.norm x < 1 := by
  rw [mixedEmbedding.norm_apply]
  have hu (w : InfinitePlace K) : normAtPlace w x ≤ ‖x‖ := by
    rw [norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun w => normAtPlace w x) (Finset.mem_univ _)
  refine (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (normAtPlace_nonneg _ _) _)
    (fun w _ => pow_le_pow_left₀ (normAtPlace_nonneg _ _) (hu w) (mult w))).trans_lt ?_
  rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  exact pow_lt_one₀ (norm_nonneg _) h Module.finrank_pos.ne'

end B0198.Arithmetic
