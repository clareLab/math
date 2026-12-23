module

public import B0078.Curve.Bases

@[expose] public section

open Polynomial Module
open scoped Polynomial.Bivariate nonZeroDivisors WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain WeierstrassCurve.Affine

lemma degN_xc_sub (x₀ : ℂ) : degN (xc - algebraMap ℂ R x₀) = 2 := by
  have h : xc - algebraMap ℂ R x₀ = (X - C x₀) • (1 : R) + (0 : ℂ[X]) • yc := by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one, map_sub, xc,
      IsScalarTower.algebraMap_apply ℂ ℂ[X] R]
    rfl
  have hd : (nrm (xc - algebraMap ℂ R x₀)).degree = 2 := by
    rw [h, degree_nrm, degree_X_sub_C, degree_zero]; decide
  exact natDegree_eq_of_degree_eq_some hd

lemma degN_yc_add (y₀ : ℂ) : degN (yc + algebraMap ℂ R y₀) = 3 := by
  have h : yc + algebraMap ℂ R y₀ = C y₀ • (1 : R) + (1 : ℂ[X]) • yc := by
    rw [one_smul, Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply ℂ ℂ[X] R, add_comm]
    rfl
  have hd : (nrm (yc + algebraMap ℂ R y₀)).degree = 3 := by
    rw [h, degree_nrm, degree_one]
    rcases eq_or_ne y₀ 0 with rfl | hy
    · rw [map_zero, degree_zero]; decide
    · rw [degree_C hy]; decide
  exact natDegree_eq_of_degree_eq_some hd

lemma yK_add_five : yK + 5 = algebraMap R K (yc + algebraMap ℂ R 5) := by
  rw [map_add, algK_C, map_ofNat]

lemma val_vp_xK_sub : val (some vp) (xK - 3) = WithZero.exp (-1) := by
  rw [xK_sub_three, val_some, HeightOneSpectrum.valuation_of_algebraMap]
  exact intValuation_xc_sub p_eq (by norm_num)

lemma val_vp_yK_add : val (some vp) (yK + 5) = 1 := by
  rw [yK_add_five, val_some, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmem
  have h5 : yc - algebraMap ℂ R 5 ∈ vp.asIdeal := yc_sub_mem 3 5
  have := Submodule.sub_mem _ hmem h5
  rw [show yc + algebraMap ℂ R 5 - (yc - algebraMap ℂ R 5) = algebraMap ℂ R 10 by
    rw [show (10 : ℂ) = 5 + 5 by norm_num, map_add]; ring] at this
  exact algebraMap_C_notMem vp (by norm_num) this

lemma val_vp_z : val (some vp) z = WithZero.exp 1 := by
  rw [z, map_div₀, val_vp_xK_sub, val_vp_yK_add, one_div, ← WithZero.exp_neg, neg_neg]

lemma vInf_z : vInf z = WithZero.exp 1 := by
  rw [z, map_div₀, yK_add_five, xK_sub_three, vInf_algebraMap, vInf_algebraMap,
    vR_apply (fun h => by
      have := degN_yc_add 5; rw [h, degN_zero] at this; exact absurd this (by norm_num)),
    vR_apply (xc_sub_ne_zero 3), degN_yc_add, degN_xc_sub, ← WithZero.exp_sub]
  norm_num

lemma yc_sub_eq_smul (y₀ : ℂ) : yc - algebraMap ℂ R y₀ = (-C y₀) • (1 : R) + (1 : ℂ[X]) • yc := by
  have : algebraMap ℂ R y₀ = algebraMap ℂ[X] R (C y₀) := IsScalarTower.algebraMap_apply ℂ ℂ[X] R y₀
  rw [this, one_smul, Algebra.smul_def, mul_one, map_neg]; ring

lemma yc_sub_ne_zero (y₀ : ℂ) : yc - algebraMap ℂ R y₀ ≠ 0 := by
  intro h
  rw [yc_sub_eq_smul] at h
  exact one_ne_zero (smul_basis_eq_zero h).2

lemma yK_sub_five_ne_zero : yK - 5 ≠ 0 := by
  rw [show yK - 5 = algebraMap R K (yc - algebraMap ℂ R 5) by rw [map_sub, algK_C, map_ofNat]]
  exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (yc_sub_ne_zero 5)

lemma val_z_le_one {v : HeightOneSpectrum R} (hv : v ≠ vp) : val (some v) z ≤ 1 := by
  by_cases hx : xc - algebraMap ℂ R 3 ∈ v.asIdeal
  · by_cases hy : yc - algebraMap ℂ R 5 ∈ v.asIdeal
    · exfalso
      apply hv
      have hle : vp.asIdeal ≤ v.asIdeal := by
        change ptIdeal 3 5 ≤ v.asIdeal
        rw [ptIdeal, CoordinateRing.XYIdeal, Ideal.span_le, Set.insert_subset_iff,
          Set.singleton_subset_iff, ← xc_sub_eq, ← yc_sub_eq]
        exact ⟨hx, hy⟩
      exact HeightOneSpectrum.ext ((ptIdeal_isMaximal p_eq).eq_of_le v.isPrime.ne_top hle).symm
    · rw [z_eq' yK_sub_five_ne_zero, map_div₀]
      have hden : val (some v) (yK - 5) = 1 := by
        rw [show yK - 5 = algebraMap R K (yc - algebraMap ℂ R 5) by
            rw [map_sub, algK_C, map_ofNat], val_some,
          HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
        exact hy
      rw [hden, div_one]
      have : xK ^ 2 + 3 * xK + 9 = algebraMap R K (xc ^ 2 + algebraMap ℂ R 3 * xc +
          algebraMap ℂ R 9) := by
        rw [map_add, map_add, map_mul, map_pow, algK_C, algK_C, map_ofNat, map_ofNat]
      rw [this]
      exact val_some_algebraMap_le_one v _
  · rw [z, map_div₀]
    have hden : val (some v) (xK - 3) = 1 := by
      rw [xK_sub_three, val_some, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_one_iff]
      exact hx
    rw [hden, div_one, yK_add_five]
    exact val_some_algebraMap_le_one v _

lemma z_mem : z ∈ L (Finsupp.single none 1 + Finsupp.single (some vp) 1) := by
  intro q
  cases q with
  | none =>
    rw [val_none, vInf_z]
    simp
  | some v =>
    by_cases hv : v = vp
    · subst hv; rw [val_vp_z]; simp
    · refine (val_z_le_one hv).trans ?_
      simp [Ne.symm hv]

lemma z_notMem_range : z ∉ LinearMap.range toK := by
  rintro ⟨r, hr⟩
  have h := val_some_algebraMap_le_one vp r
  rw [← toK_apply, hr, val_vp_z] at h
  exact absurd h (by rw [not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)

end Curve

end

end B0078
