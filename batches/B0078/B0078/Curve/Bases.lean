module

public import B0078.Curve.RiemannRoch

@[expose] public section

open Polynomial Module
open scoped Polynomial.Bivariate nonZeroDivisors WithZero

namespace B0078

noncomputable section

namespace Curve

open IsDedekindDomain WeierstrassCurve.Affine

def ptIdeal (x₀ y₀ : ℂ) : Ideal R := CoordinateRing.XYIdeal W.toAffine x₀ (C y₀)

lemma xc_sub_eq (x₀ : ℂ) : xc - algebraMap ℂ R x₀ = CoordinateRing.XClass W.toAffine x₀ := by
  rw [CoordinateRing.XClass, map_sub, IsScalarTower.algebraMap_apply ℂ ℂ[X] R]
  rfl

lemma yc_sub_eq (y₀ : ℂ) : yc - algebraMap ℂ R y₀ = CoordinateRing.YClass W.toAffine (C y₀) := by
  rw [CoordinateRing.YClass, map_sub, IsScalarTower.algebraMap_apply ℂ ℂ[X] R]
  rfl

lemma xc_sub_mem (x₀ y₀ : ℂ) : xc - algebraMap ℂ R x₀ ∈ ptIdeal x₀ y₀ := by
  rw [xc_sub_eq]; exact Ideal.subset_span (Set.mem_insert _ _)

lemma yc_sub_mem (x₀ y₀ : ℂ) : yc - algebraMap ℂ R y₀ ∈ ptIdeal x₀ y₀ := by
  rw [yc_sub_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

lemma mem_ptIdeal_iff {x₀ y₀ : ℂ} {f : R} :
    f ∈ ptIdeal x₀ y₀ ↔ ∃ r s : R,
        f = r * (xc - algebraMap ℂ R x₀) + s * (yc - algebraMap ℂ R y₀) := by
  rw [ptIdeal, CoordinateRing.XYIdeal, ← xc_sub_eq, ← yc_sub_eq, Ideal.mem_span_pair]
  constructor
  · rintro ⟨r, s, h⟩; exact ⟨r, s, h.symm⟩
  · rintro ⟨r, s, h⟩; exact ⟨r, s, h.symm⟩

lemma eval_polynomial_eq_zero {x₀ y₀ : ℂ} (h : y₀ ^ 2 = x₀ ^ 3 - 2) :
    (W.toAffine.polynomial.eval (C y₀)).eval x₀ = 0 := by
  rw [polynomial_eq]
  simp only [cubic, eval_sub, eval_pow, eval_X, eval_C]
  linear_combination h

lemma ptIdeal_isMaximal {x₀ y₀ : ℂ} (h : y₀ ^ 2 = x₀ ^ 3 - 2) : (ptIdeal x₀ y₀).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ (MulEquiv.isField (Field.toIsField ℂ)
    (CoordinateRing.quotientXYIdealEquiv (eval_polynomial_eq_zero h)).toMulEquiv)

lemma xc_sub_ne_zero (x₀ : ℂ) : xc - algebraMap ℂ R x₀ ≠ 0 := by
  rw [xc_sub_eq]; exact CoordinateRing.XClass_ne_zero x₀

lemma ptIdeal_ne_bot (x₀ y₀ : ℂ) : ptIdeal x₀ y₀ ≠ ⊥ := fun h =>
  xc_sub_ne_zero x₀ (by simpa [h] using xc_sub_mem x₀ y₀)

def ptPlace {x₀ y₀ : ℂ} (h : y₀ ^ 2 = x₀ ^ 3 - 2) : HeightOneSpectrum R :=
  ⟨ptIdeal x₀ y₀, (ptIdeal_isMaximal h).isPrime, ptIdeal_ne_bot x₀ y₀⟩

lemma algebraMap_C_notMem (v : HeightOneSpectrum R) {c : ℂ} (hc : c ≠ 0) :
    algebraMap ℂ R c ∉ v.asIdeal := fun hmem =>
  v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem ((Ne.isUnit hc).map _))

lemma intValuation_xc_sub {x₀ y₀ : ℂ} (h : y₀ ^ 2 = x₀ ^ 3 - 2) (hy : y₀ ≠ 0) :
    (ptPlace h).intValuation (xc - algebraMap ℂ R x₀) = WithZero.exp (-1) := by
  set v := ptPlace h
  have hx : xc - algebraMap ℂ R x₀ ∈ v.asIdeal := xc_sub_mem x₀ y₀
  have hy' : yc - algebraMap ℂ R y₀ ∈ v.asIdeal := yc_sub_mem x₀ y₀
  have hplus : v.intValuation (yc + algebraMap ℂ R y₀) = 1 := by
    rw [HeightOneSpectrum.intValuation_eq_one_iff]
    intro hmem
    have : algebraMap ℂ R (2 * y₀) ∈ v.asIdeal := by
      have := Submodule.sub_mem _ hmem hy'
      rwa [show yc + algebraMap ℂ R y₀ - (yc - algebraMap ℂ R y₀) = algebraMap ℂ R (2 * y₀) by
        rw [map_mul, map_ofNat]; ring] at this
    exact algebraMap_C_notMem v (mul_ne_zero two_ne_zero hy) this
  have hle : v.intValuation (yc - algebraMap ℂ R y₀) ≤ v.intValuation (xc - algebraMap ℂ R x₀) := by
    have hprod : (yc - algebraMap ℂ R y₀) * (yc + algebraMap ℂ R y₀) =
        (xc - algebraMap ℂ R x₀) *
          (xc ^ 2 + algebraMap ℂ R x₀ * xc + algebraMap ℂ R x₀ ^ 2) := by
      have e1 : yc ^ 2 = xc ^ 3 - 2 := by
        rw [yc_sq, cubic, map_sub, map_pow, xc, map_ofNat]
        rfl
      have e2 : algebraMap ℂ R y₀ ^ 2 = algebraMap ℂ R x₀ ^ 3 - 2 := by
        rw [← map_pow, h, map_sub, map_pow, map_ofNat]
      linear_combination e1 - e2
    have := congrArg v.intValuation hprod
    rw [Valuation.map_mul, Valuation.map_mul, hplus, mul_one] at this
    rw [this]
    exact mul_le_of_le_one_right' (v.intValuation_le_one _)
  have hlt : v.intValuation (xc - algebraMap ℂ R x₀) < 1 := (v.intValuation_lt_one_iff_mem _).mpr hx
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hπmem : π ∈ v.asIdeal := by
    rw [← v.intValuation_lt_one_iff_mem, hπ]; exact WithZero.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨r, s, hrs⟩ := mem_ptIdeal_iff.mp hπmem
  have hπle : v.intValuation π ≤ v.intValuation (xc - algebraMap ℂ R x₀) := by
    rw [hrs]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]; exact mul_le_of_le_one_left' (v.intValuation_le_one r)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (v.intValuation_le_one s)).trans hle
  rw [hπ] at hπle
  have hne : v.intValuation (xc - algebraMap ℂ R x₀) ≠ 0 :=
    v.intValuation_ne_zero _ (xc_sub_ne_zero x₀)
  rw [← WithZero.exp_log hne] at hlt hπle ⊢
  rw [WithZero.exp_lt_one_iff] at hlt
  rw [WithZero.exp_le_exp] at hπle
  rw [WithZero.exp_inj]
  omega

lemma p_eq : (5 : ℂ) ^ 2 = 3 ^ 3 - 2 := by norm_num

def vp : HeightOneSpectrum R := ptPlace p_eq

abbrev xK : K := algebraMap R K xc
abbrev yK : K := algebraMap R K yc

lemma algK_C (c : ℂ) : algebraMap R K (algebraMap ℂ R c) = algebraMap ℂ K c :=
  (IsScalarTower.algebraMap_apply ℂ R K c).symm

lemma yc_sq' : yc ^ 2 = xc ^ 3 - algebraMap ℂ R 2 := by
  rw [yc_sq, cubic, map_sub, map_pow, IsScalarTower.algebraMap_apply ℂ ℂ[X] R]
  rfl

lemma yK_sq : yK ^ 2 = xK ^ 3 - 2 := by
  have := congrArg (algebraMap R K) yc_sq'
  rw [map_pow, map_sub, map_pow, algK_C, map_ofNat] at this
  exact this

lemma xK_sub_three : xK - 3 = algebraMap R K (xc - algebraMap ℂ R 3) := by
  rw [map_sub, algK_C, map_ofNat]

lemma xK_sub_three_ne_zero : xK - 3 ≠ 0 := by
  rw [xK_sub_three]
  exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (xc_sub_ne_zero 3)

def z : K := (yK + 5) / (xK - 3)

lemma xK_mul_z : xK * z = yK + 5 + 3 * z := by
  rw [z]; field_simp [xK_sub_three_ne_zero]; ring

lemma yK_mul_z : yK * z = xK ^ 2 + 3 * xK + 9 + 5 * z := by
  rw [z]; field_simp [xK_sub_three_ne_zero]; linear_combination yK_sq

lemma z_eq' (hy : yK - 5 ≠ 0) : z = (xK ^ 2 + 3 * xK + 9) / (yK - 5) := by
  rw [z, div_eq_div_iff xK_sub_three_ne_zero hy]; linear_combination yK_sq

end Curve

end

end B0078
