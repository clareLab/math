module

public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

open Polynomial
open scoped Polynomial.Bivariate nonZeroDivisors

namespace B0078

noncomputable section

def W : WeierstrassCurve ℂ := ⟨0, 0, 0, 0, -2⟩

abbrev R : Type := W.toAffine.CoordinateRing

abbrev K : Type := W.toAffine.FunctionField

namespace Curve

open WeierstrassCurve.Affine

@[simp] lemma W_a₁ : W.a₁ = 0 := rfl
@[simp] lemma W_a₂ : W.a₂ = 0 := rfl
@[simp] lemma W_a₃ : W.a₃ = 0 := rfl
@[simp] lemma W_a₄ : W.a₄ = 0 := rfl
@[simp] lemma W_a₆ : W.a₆ = -2 := rfl

abbrev cubic : ℂ[X] := X ^ 3 - C 2

def yc : R := CoordinateRing.mk W.toAffine Y

def xc : R := algebraMap ℂ[X] R X

def basis : Module.Basis (Fin 2) ℂ[X] R := CoordinateRing.basis W.toAffine

lemma basis_zero : basis 0 = 1 := CoordinateRing.basis_zero

lemma basis_one : basis 1 = yc := CoordinateRing.basis_one

instance : Module.Finite ℂ[X] R := Module.Finite.of_basis basis

instance : Algebra.IsIntegral ℂ[X] R := Algebra.IsIntegral.of_finite ℂ[X] R

lemma yc_mul_yc : yc * yc = algebraMap ℂ[X] R cubic := by
  have h := CoordinateRing.smul_basis_mul_Y (W' := W.toAffine) 0 1
  simp only [zero_smul, one_smul, zero_add, W_a₁, W_a₂, W_a₃, W_a₄, W_a₆, map_zero, zero_mul,
    add_zero, mul_zero, one_mul, zero_sub, neg_zero, map_neg, ← sub_eq_add_neg] at h
  rw [show yc = CoordinateRing.mk W.toAffine Y from rfl, h, Algebra.smul_def, mul_one]

lemma yc_sq : yc ^ 2 = algebraMap ℂ[X] R cubic := by rw [sq, yc_mul_yc]

lemma eq_smul_basis (f : R) : ∃ p q : ℂ[X], p • (1 : R) + q • yc = f :=
  CoordinateRing.exists_smul_basis_eq f

lemma smul_basis_eq_zero {p q : ℂ[X]} (h : p • (1 : R) + q • yc = 0) : p = 0 ∧ q = 0 :=
  CoordinateRing.smul_basis_eq_zero h

lemma smul_basis_inj {p q p' q' : ℂ[X]} (h : p • (1 : R) + q • yc = p' • (1 : R) + q' • yc) :
    p = p' ∧ q = q' := by
  have h' : (p - p') • (1 : R) + (q - q') • yc = 0 := by
    rw [sub_smul, sub_smul]; rw [← sub_eq_zero] at h; rw [← h]; abel
  obtain ⟨h1, h2⟩ := smul_basis_eq_zero h'
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

abbrev nrm (f : R) : ℂ[X] := Algebra.norm ℂ[X] f

lemma nrm_smul_basis (p q : ℂ[X]) : nrm (p • (1 : R) + q • yc) = p ^ 2 - q ^ 2 * cubic := by
  rw [nrm, show yc = CoordinateRing.mk W.toAffine Y from rfl, CoordinateRing.norm_smul_basis]
  simp only [W_a₁, W_a₂, W_a₃, W_a₄, W_a₆, map_zero, zero_mul, add_zero, mul_zero, sub_zero,
    map_neg, ← sub_eq_add_neg, cubic]

lemma nrm_ne_zero {f : R} (hf : f ≠ 0) : nrm f ≠ 0 := Algebra.norm_ne_zero_iff.mpr hf

lemma degree_nrm (p q : ℂ[X]) :
    (nrm (p • (1 : R) + q • yc)).degree = max (2 • p.degree) (2 • q.degree + 3) :=
  CoordinateRing.degree_norm_smul_basis p q

lemma polynomial_eq : W.toAffine.polynomial = Y ^ 2 - C cubic := by
  simp only [WeierstrassCurve.Affine.polynomial, W_a₁, W_a₂, W_a₃, W_a₄, W_a₆, map_zero,
    zero_mul, add_zero, map_neg, ← sub_eq_add_neg, cubic]

lemma eval₂_polynomial (r : R) :
    W.toAffine.polynomial.eval₂ (Algebra.ofId ℂ[X] R) r = r ^ 2 - algebraMap ℂ[X] R cubic := by
  rw [congrArg (fun p => p.eval₂ (Algebra.ofId ℂ[X] R : ℂ[X] →+* R) r) polynomial_eq]
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  rfl

def conjHom : R →ₐ[ℂ[X]] R :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId ℂ[X] R) (-yc)
    (by rw [eval₂_polynomial, neg_sq, yc_sq, sub_self])

lemma yc_eq_root : yc = AdjoinRoot.root W.toAffine.polynomial := AdjoinRoot.mk_X

lemma conjHom_yc : conjHom yc = -yc := by
  have h : conjHom (AdjoinRoot.root W.toAffine.polynomial) = -yc :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  rwa [← yc_eq_root] at h

lemma conjHom_conjHom : conjHom.comp conjHom = AlgHom.id ℂ[X] R := by
  apply AdjoinRoot.algHom_ext
  rw [← yc_eq_root, AlgHom.comp_apply, conjHom_yc, map_neg, conjHom_yc, neg_neg, AlgHom.id_apply]

def conj : R ≃ₐ[ℂ[X]] R := AlgEquiv.ofAlgHom conjHom conjHom conjHom_conjHom conjHom_conjHom

lemma conj_apply (f : R) : conj f = conjHom f := rfl

lemma conj_smul_basis (p q : ℂ[X]) : conj (p • (1 : R) + q • yc) = p • (1 : R) - q • yc := by
  rw [conj_apply, map_add, map_smul, map_smul, map_one, conjHom_yc, smul_neg, sub_eq_add_neg]

lemma mul_conj (f : R) : f * conj f = algebraMap ℂ[X] R (nrm f) := by
  obtain ⟨p, q, rfl⟩ := eq_smul_basis f
  rw [conj_smul_basis, nrm_smul_basis, map_sub, map_mul, map_pow, map_pow, ← yc_sq]
  simp only [Algebra.smul_def, mul_one]
  ring

lemma algebraMap_polyK_injective : Function.Injective (algebraMap ℂ[X] K) := by
  rw [IsScalarTower.algebraMap_eq ℂ[X] R K]
  exact (IsFractionRing.injective R K).comp (FaithfulSMul.algebraMap_injective ℂ[X] R)

lemma dvd_of_isIntegral_div {a c : ℂ[X]} (hc : c ≠ 0)
    (h : IsIntegral ℂ[X] (algebraMap ℂ[X] K a / algebraMap ℂ[X] K c)) : c ∣ a := by
  let F := FractionRing ℂ[X]
  let ι : F →ₐ[ℂ[X]] K :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId ℂ[X] K) algebraMap_polyK_injective
  have hι : Function.Injective ι := ι.toRingHom.injective
  have hιa (r : ℂ[X]) : ι (algebraMap ℂ[X] F r) = algebraMap ℂ[X] K r := by
    simp [ι]
  have hu : ι (algebraMap ℂ[X] F a / algebraMap ℂ[X] F c) =
      algebraMap ℂ[X] K a / algebraMap ℂ[X] K c := by
    rw [map_div₀, hιa, hιa]
  have hint : IsIntegral ℂ[X] (algebraMap ℂ[X] F a / algebraMap ℂ[X] F c) :=
    (isIntegral_algHom_iff ι hι).mp (hu ▸ h)
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨p, IsFractionRing.injective ℂ[X] F ?_⟩
  have hc' : algebraMap ℂ[X] F c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] F)).mpr hc
  rw [map_mul, hp, mul_div_cancel₀ _ hc']

lemma cubic_squarefree : Squarefree cubic :=
  (Polynomial.separable_X_pow_sub_C (2 : ℂ) (by norm_num) two_ne_zero).squarefree

lemma cubic_ne_zero : cubic ≠ 0 := cubic_squarefree.ne_zero

lemma dvd_of_sq_dvd {c q : ℂ[X]} (hc : c ≠ 0) (h : c ^ 2 ∣ q ^ 2 * cubic) : c ∣ q := by
  have h1 : c ∣ q * cubic := by
    rw [← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero, mul_pow]
    exact h.trans ⟨cubic, by ring⟩
  obtain ⟨s, hs⟩ := h1
  obtain ⟨m, hm⟩ := h
  have hs2 : s ^ 2 = m * cubic := by
    have : c ^ 2 * s ^ 2 = c ^ 2 * (m * cubic) := by
      rw [← mul_pow, ← hs, mul_pow, ← mul_assoc, ← hm]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hc) this
  have hdiv : cubic ∣ s := cubic_squarefree.isRadical 2 s ⟨m, by rw [hs2, mul_comm]⟩
  obtain ⟨s', hs'⟩ := hdiv
  refine ⟨s', mul_right_cancel₀ cubic_ne_zero ?_⟩
  rw [hs, hs']; ring

def conjK : K ≃ₐ[ℂ[X]] K := IsFractionRing.algEquivOfAlgEquiv conj

lemma conjK_algebraMap (f : R) : conjK (algebraMap R K f) = algebraMap R K (conj f) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap conj f

lemma isIntegral_mem_range {x : K} (hx : IsIntegral ℂ[X] x) :
    ∃ r : R, algebraMap R K r = x := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  set c := nrm g with hc_def
  have hc : c ≠ 0 := nrm_ne_zero hg0
  have hcK : algebraMap ℂ[X] K c ≠ 0 :=
    (map_ne_zero_iff _ algebraMap_polyK_injective).mpr hc
  obtain ⟨p, q, hpq⟩ := eq_smul_basis (f * conj g)
  have hRK (r : ℂ[X]) : algebraMap R K (algebraMap ℂ[X] R r) = algebraMap ℂ[X] K r :=
    (IsScalarTower.algebraMap_apply ℂ[X] R K r).symm
  have hgK : algebraMap R K g ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hg0
  have hcgK : algebraMap R K (conj g) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
      ((map_ne_zero_iff _ conj.injective).mpr hg0)
  have hx_eq : algebraMap R K f / algebraMap R K g =
      (algebraMap ℂ[X] K p + algebraMap ℂ[X] K q * (algebraMap R K yc)) / algebraMap ℂ[X] K c := by
    have h1 : algebraMap R K f * algebraMap R K (conj g) =
        algebraMap ℂ[X] K p + algebraMap ℂ[X] K q * (algebraMap R K yc) := by
      rw [← map_mul, ← hpq, map_add, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul,
        hRK, hRK]
    have h2 : algebraMap R K g * algebraMap R K (conj g) = algebraMap ℂ[X] K c := by
      rw [← map_mul, mul_conj, hRK]
    rw [← h1, ← h2, mul_div_mul_right _ _ hcgK]
  rw [hx_eq] at hx ⊢
  set u := (algebraMap ℂ[X] K p + algebraMap ℂ[X] K q * (algebraMap R K yc)) / algebraMap ℂ[X] K c
      with hu
  have hconj : conjK u = (algebraMap ℂ[X] K p - algebraMap ℂ[X] K q * (algebraMap R K yc)) /
      algebraMap ℂ[X] K c := by
    rw [hu, map_div₀, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes,
      conjK_algebraMap, conj_apply, conjHom_yc, map_neg, sub_eq_add_neg, neg_mul_eq_mul_neg]
  have hint_conj : IsIntegral ℂ[X] (conjK u) := (isIntegral_algEquiv conjK).mpr hx
  have htr : IsIntegral ℂ[X] (algebraMap ℂ[X] K (2 * p) / algebraMap ℂ[X] K c) := by
    have : u + conjK u = algebraMap ℂ[X] K (2 * p) / algebraMap ℂ[X] K c := by
      rw [hconj, hu, ← add_div]; congr 1; rw [map_mul, map_ofNat]; ring
    rw [← this]; exact hx.add hint_conj
  obtain ⟨p', hp'⟩ : c ∣ p := by
    have h2 := dvd_of_isIntegral_div hc htr
    have hunit : IsUnit (2 : ℂ[X]) := by
      rw [show (2 : ℂ[X]) = C 2 from (map_ofNat C 2).symm]
      exact isUnit_C.mpr (Ne.isUnit two_ne_zero)
    exact (hunit.dvd_mul_left).mp h2
  set t := algebraMap ℂ[X] K q * (algebraMap R K yc) / algebraMap ℂ[X] K c with ht
  have ht_eq : t = u - algebraMap ℂ[X] K p' := by
    rw [ht, hu, hp', map_mul]; field_simp; ring
  have ht_int : IsIntegral ℂ[X] t := by
    rw [ht_eq]; exact hx.sub isIntegral_algebraMap
  have hyK : (algebraMap R K yc) * (algebraMap R K yc) = algebraMap ℂ[X] K cubic := by
    rw [← map_mul, yc_mul_yc, hRK]
  have ht2 : t ^ 2 = algebraMap ℂ[X] K (q ^ 2 * cubic) / algebraMap ℂ[X] K (c ^ 2) := by
    rw [ht, div_pow, mul_pow, sq (algebraMap R K yc), hyK, map_mul, map_pow, map_pow]
  have ht2_int : IsIntegral ℂ[X] (algebraMap ℂ[X] K (q ^ 2 * cubic) /
      algebraMap ℂ[X] K (c ^ 2)) := by
    rw [← ht2]; exact ht_int.pow 2
  obtain ⟨q', hq'⟩ := dvd_of_sq_dvd hc (dvd_of_isIntegral_div (pow_ne_zero 2 hc) ht2_int)
  refine ⟨p' • (1 : R) + q' • yc, ?_⟩
  rw [map_add, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul, hRK, hRK, hu, hp', hq',
    map_mul, map_mul, eq_div_iff hcK]
  ring

instance : IsDedekindDomain R := by
  have h2 : Ring.DimensionLEOne R := Ring.DimensionLEOne.of_isIntegral ℂ[X] R
  have : IsDedekindRing R := (isDedekindRing_iff R K).mpr
    ⟨inferInstance, h2, fun {x} hx =>
      isIntegral_mem_range (isIntegral_trans (R := ℂ[X]) (A := R) x hx)⟩
  infer_instance

end Curve

end

end B0078
