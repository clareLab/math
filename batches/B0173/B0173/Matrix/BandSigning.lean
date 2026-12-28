module

public import B0173.Matrix.BandSigns

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

omit [Fintype m] [DecidableEq m] in
theorem posSemidef_sub_trans {X Y Z : Matrix m m ℂ} (h1 : (Y - X).PosSemidef)
    (h2 : (Z - Y).PosSemidef) : (Z - X).PosSemidef := by
  have := h1.add h2
  rwa [show Y - X + (Z - Y) = Z - X by abel] at this

omit [DecidableEq m] in
theorem posSemidef_conj_sub {X Y M : Matrix m m ℂ} (h : (Y - X).PosSemidef) (hM : Mᴴ = M) :
    (M * Y * M - M * X * M).PosSemidef := by
  have := posSemidef_conj h hM
  rwa [Matrix.mul_sub, Matrix.sub_mul] at this

omit [Fintype m] [DecidableEq m] in
theorem posSemidef_sum_sub {F : Type} [Fintype F] {X Y : F → Matrix m m ℂ}
    (h : ∀ e, (Y e - X e).PosSemidef) : (∑ e, Y e - ∑ e, X e).PosSemidef := by
  rw [← sum_sub_distrib]
  exact posSemidef_sum _ fun e _ => h e

theorem matrix_eq_of_mulVec' {A B : Matrix m m ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply,
    h])

section Relative

variable {H : Matrix m m ℂ} (hH : H.IsHermitian)

theorem rangeProjection_mul_inverseSquareRoot :
    rangeProjection hH * inverseSquareRoot hH = inverseSquareRoot hH := by
  rw [rangeProjection, inverseSquareRoot, spectralFunction_mul]
  refine spectralFunction_congr hH fun k => ?_
  split_ifs with h
  · rw [one_mul]
  · rw [Real.sqrt_eq_zero'.2 (not_lt.1 h), _root_.inv_zero, mul_zero]

theorem inverseSquareRoot_mul_rangeProjection :
    inverseSquareRoot hH * rangeProjection hH = inverseSquareRoot hH := by
  rw [rangeProjection, inverseSquareRoot, spectralFunction_mul]
  refine spectralFunction_congr hH fun k => ?_
  split_ifs with h
  · rw [mul_one]
  · rw [Real.sqrt_eq_zero'.2 (not_lt.1 h), _root_.inv_zero, zero_mul]

theorem inverseSquareRoot_mul_mul_self' :
    inverseSquareRoot hH * H * inverseSquareRoot hH = rangeProjection hH := by
  rw [show inverseSquareRoot hH * H * inverseSquareRoot hH =
      inverseSquareRoot hH * spectralFunction hH (fun t => t) * inverseSquareRoot hH by
    rw [spectralFunction_id]]
  rw [inverseSquareRoot, spectralFunction_mul, spectralFunction_mul, rangeProjection]
  refine spectralFunction_congr hH fun k => ?_
  split_ifs with h
  · rw [mul_comm _ (hH.eigenvalues k), mul_assoc, ← mul_inv, Real.mul_self_sqrt h.le,
      mul_inv_cancel₀ h.ne']
  · rw [Real.sqrt_eq_zero'.2 (not_lt.1 h), _root_.inv_zero, zero_mul, zero_mul]

theorem squareRoot_mul_inverseSquareRoot' :
    squareRoot hH * inverseSquareRoot hH = rangeProjection hH := by
  rw [squareRoot, inverseSquareRoot, spectralFunction_mul, rangeProjection]
  refine spectralFunction_congr hH fun k => ?_
  split_ifs with h
  · exact mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne'
  · rw [Real.sqrt_eq_zero'.2 (not_lt.1 h), zero_mul]

theorem inverseSquareRoot_mul_squareRoot' :
    inverseSquareRoot hH * squareRoot hH = rangeProjection hH := by
  rw [squareRoot, inverseSquareRoot, spectralFunction_mul, rangeProjection]
  refine spectralFunction_congr hH fun k => ?_
  split_ifs with h
  · exact inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne'
  · rw [Real.sqrt_eq_zero'.2 (not_lt.1 h), mul_zero]

theorem squareRoot_mul_self' (hHp : H.PosSemidef) : squareRoot hH * squareRoot hH = H := by
  rw [squareRoot, spectralFunction_mul]
  refine (spectralFunction_congr hH fun k => ?_).trans (spectralFunction_id hH)
  exact Real.mul_self_sqrt (hHp.eigenvalues_nonneg k)

theorem mul_one_sub_rangeProjection (hHp : H.PosSemidef) :
    H * (1 - rangeProjection hH) = 0 := by
  rw [show H * (1 - rangeProjection hH) = spectralFunction hH (fun t => t) *
      (1 - rangeProjection hH) by rw [spectralFunction_id]]
  rw [← spectralFunction_one hH, rangeProjection, spectralFunction_sub, spectralFunction_mul,
    ← spectralFunction_zero hH]
  refine spectralFunction_congr hH fun k => ?_
  split_ifs with h
  · ring
  · rw [le_antisymm (not_lt.1 h) (hHp.eigenvalues_nonneg k), zero_mul]

theorem conjTranspose_rangeProjection : (rangeProjection hH)ᴴ = rangeProjection hH :=
  conjTranspose_spectralFunction hH _

theorem rangeProjection_mul_eq_of_le {X : Matrix m m ℂ} (hHp : H.PosSemidef) (hX : X.PosSemidef)
    (hXH : (H - X).PosSemidef) : rangeProjection hH * X * rangeProjection hH = X := by
  have hK : X * (1 - rangeProjection hH) = 0 := by
    refine matrix_eq_of_mulVec' fun v => ?_
    rw [zero_mulVec, ← mulVec_mulVec]
    set w := (1 - rangeProjection hH) *ᵥ v
    have hHw : H *ᵥ w = 0 := by
      rw [mulVec_mulVec, mul_one_sub_rangeProjection hH hHp, zero_mulVec]
    have h1 := hXH.dotProduct_mulVec_nonneg w
    rw [sub_mulVec, dotProduct_sub, hHw, dotProduct_zero, zero_sub] at h1
    have h2 := hX.dotProduct_mulVec_nonneg w
    have h3 : star w ⬝ᵥ (X *ᵥ w) = 0 := le_antisymm (neg_nonneg.1 h1) h2
    exact hX.dotProduct_mulVec_zero_iff.1 h3
  have h1 : X * rangeProjection hH = X := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hK
    exact hK.symm
  have h2 : rangeProjection hH * X = X := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_rangeProjection, hX.1.eq] at this
  rw [h2, h1]

theorem rangeProjection_mul_self :
    rangeProjection hH * rangeProjection hH = rangeProjection hH := by
  rw [rangeProjection, spectralFunction_mul]
  congr 1
  funext t
  split_ifs <;> simp

theorem posSemidef_one_sub_rangeProjection :
    ((1 : Matrix m m ℂ) - rangeProjection hH).PosSemidef := by
  rw [← spectralFunction_one hH]
  exact posSemidef_spectralFunction_sub hH fun k => by split_ifs <;> norm_num

theorem upperProjection_mul_rangeProjection (band : ℝ → ℕ) (j : ℕ) :
    upperProjection hH band j * rangeProjection hH = upperProjection hH band j := by
  rw [upperProjection, rangeProjection, spectralFunction_mul]
  congr 1
  funext t
  split_ifs with h1 h2 <;> simp_all

theorem bandProjection_mul_rangeProjection (band : ℝ → ℕ) (j : ℕ) :
    bandProjection hH band j * rangeProjection hH = bandProjection hH band j := by
  rw [bandProjection, rangeProjection, spectralFunction_mul]
  congr 1
  funext t
  split_ifs with h1 h2 <;> simp_all

end Relative

variable {F : Type} [Fintype F] [DecidableEq F]

omit [Fintype m] [DecidableEq m] [DecidableEq F] in
theorem signedSum_add (Y Z : F → Matrix m m ℂ) (σ : F → Bool) :
    signedSum (fun e => Y e + Z e) σ = signedSum Y σ + signedSum Z σ := by
  unfold signedSum
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ => smul_add _ _ _

omit [Fintype m] [DecidableEq m] [DecidableEq F] in
theorem signedSum_sub (Y Z : F → Matrix m m ℂ) (σ : F → Bool) :
    signedSum (fun e => Y e - Z e) σ = signedSum Y σ - signedSum Z σ := by
  unfold signedSum
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun e _ => smul_sub _ _ _

section Signing

variable {H : Matrix m m ℂ} (hH : H.IsHermitian) (X : F → Matrix m m ℂ) (band : ℝ → ℕ)

def relativeTerm (e : F) : Matrix m m ℂ := inverseSquareRoot hH * X e * inverseSquareRoot hH

def bandTerm (j : ℕ) (e : F) : Matrix m m ℂ :=
  bandProjection hH band j * relativeTerm hH X e * upperProjection hH band j +
    upperProjection hH band j * relativeTerm hH X e * bandProjection hH band j -
      bandProjection hH band j * relativeTerm hH X e * bandProjection hH band j

omit [DecidableEq F] in
theorem signedSum_bandTerm (j : ℕ) (σ : F → Bool) :
    signedSum (bandTerm hH X band j) σ =
      bandProjection hH band j * signedSum (relativeTerm hH X) σ * upperProjection hH band j +
        upperProjection hH band j * signedSum (relativeTerm hH X) σ * bandProjection hH band j -
          bandProjection hH band j * signedSum (relativeTerm hH X) σ *
            bandProjection hH band j := by
  rw [mul_signedSum_mul, mul_signedSum_mul, mul_signedSum_mul, ← signedSum_add, ← signedSum_sub]
  rfl

omit [Fintype F] [DecidableEq F] in
theorem rangeProjection_mul_relativeTerm (e : F) :
    rangeProjection hH * relativeTerm hH X e * rangeProjection hH = relativeTerm hH X e := by
  unfold relativeTerm
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rangeProjection_mul_inverseSquareRoot hH,
    Matrix.mul_assoc, inverseSquareRoot_mul_rangeProjection hH]

omit [Fintype F] [DecidableEq F] in
theorem isHermitian_relativeTerm (hX : ∀ e, (X e).PosSemidef) (e : F) :
    (relativeTerm hH X e).IsHermitian :=
  (posSemidef_conj (hX e) (conjTranspose_inverseSquareRoot hH)).1

omit [Fintype F] [DecidableEq F] in
theorem isHermitian_bandTerm (hX : ∀ e, (X e).PosSemidef) (j : ℕ) (e : F) :
    (bandTerm hH X band j e).IsHermitian := by
  have hA := (isHermitian_relativeTerm hH X hX e).eq
  have hP := conjTranspose_bandProjection hH band j
  have hU := conjTranspose_upperProjection hH band j
  show (bandTerm hH X band j e)ᴴ = bandTerm hH X band j e
  unfold bandTerm
  simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul, hA, hP, hU,
    Matrix.mul_assoc]
  abel

variable {Lb : ℕ} (hband : ∀ k, 0 < hH.eigenvalues k → band (hH.eigenvalues k) < Lb)
include hband

omit [DecidableEq F] in
theorem sum_signedSum_bandTerm (σ : F → Bool) :
    ∑ j ∈ range Lb, signedSum (bandTerm hH X band j) σ = signedSum (relativeTerm hH X) σ := by
  simp only [signedSum_bandTerm]
  refine sum_band_decomposition hH band hband _ ?_
  rw [mul_signedSum_mul]
  exact congrArg (fun Y => signedSum Y σ) (funext fun e => rangeProjection_mul_relativeTerm hH X e)

omit hband in
theorem squareRoot_mul_relativeTerm (hX : ∀ e, (X e).PosSemidef) (hHX : H = ∑ e, X e)
    (hHp : H.PosSemidef) (e : F) :
    squareRoot hH * relativeTerm hH X e * squareRoot hH = X e := by
  have hle : (H - X e).PosSemidef := by
    rw [hHX, ← add_sum_erase univ X (mem_univ e), add_sub_cancel_left]
    exact posSemidef_sum _ fun f _ => hX f
  unfold relativeTerm
  calc squareRoot hH * (inverseSquareRoot hH * X e * inverseSquareRoot hH) * squareRoot hH
      = (squareRoot hH * inverseSquareRoot hH) * X e * (inverseSquareRoot hH * squareRoot hH) := by
        simp only [Matrix.mul_assoc]
    _ = X e := by
        rw [squareRoot_mul_inverseSquareRoot', inverseSquareRoot_mul_squareRoot',
          rangeProjection_mul_eq_of_le hH hHp (hX e) hle]

omit hband in
theorem re_dotProduct_eq_of_hermitian {M : Matrix m m ℂ} (hM : M.IsHermitian) (x : m → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) = (((star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) := by
  rw [dotProduct_mulVec_eq_sum hM, Complex.ofReal_re]

omit hband in
theorem re_band_le' {P R Δ Y : Matrix m m ℂ} (hP : Pᴴ = P) (hR : Rᴴ = R) (hΔ : Δᴴ = Δ)
    (hPP : P * P = P) (hPR : P * R = P) (hRP : R * P = P) (hRR : R * R = R)
    (hR1 : ((1 : Matrix m m ℂ) - R).PosSemidef) (hY : Y.IsHermitian)
    (hYeq : Y = P * Δ * R + R * Δ * P - P * Δ * P) {η : ℝ}
    (hη : ∀ k, |hY.eigenvalues k| < η) (hη0 : 0 ≤ η) {t : ℝ} (ht : 0 < t) (x : m → ℂ) :
    |(star x ⬝ᵥ (Y *ᵥ x)).re| ≤
      (t + η) * (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re + t⁻¹ * η ^ 2 * (star x ⬝ᵥ x).re := by
  subst hYeq
  exact re_band_le hP hR hΔ hPP hPR hRP hRR hR1 hY hη hη0 ht x

theorem sum_bandProjection_re_le (x : m → ℂ) :
    ∑ j ∈ range Lb, (star (bandProjection hH band j *ᵥ x) ⬝ᵥ
      (bandProjection hH band j *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
  have e : ∀ j, (star (bandProjection hH band j *ᵥ x) ⬝ᵥ (bandProjection hH band j *ᵥ x)).re =
      (star x ⬝ᵥ (bandProjection hH band j *ᵥ x)).re := by
    intro j
    have hP := conjTranspose_bandProjection hH band j
    have hPP : bandProjection hH band j * bandProjection hH band j = bandProjection hH band j := by
      rw [bandProjection_mul_bandProjection, ite_eq_left rfl]
    rw [dotProduct_idempotent hP hPP, ← dotProduct_mulVec_hermitian hP]
  simp only [e]
  rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, sum_bandProjection hH band hband]
  have := re_dotProduct_nonneg (posSemidef_one_sub_rangeProjection hH) x
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at this
  linarith

theorem signedSum_sandwich (hX : ∀ e, (X e).PosSemidef) (hHX : H = ∑ e, X e)
    (hHp : H.PosSemidef) (hLb : 1 ≤ Lb) {η : ℝ} (hη : 0 < η) (σ : F → Bool)
    (hgood : ∀ j < Lb, ∀ k,
      |(isHermitian_signedSum (isHermitian_bandTerm hH X band hX j) σ).eigenvalues k| < η) :
    ((((2 * Real.sqrt Lb + 1) * η : ℝ) : ℂ) • H - signedSum X σ).PosSemidef ∧
      (signedSum X σ + (((2 * Real.sqrt Lb + 1) * η : ℝ) : ℂ) • H).PosSemidef := by
  set Δ := signedSum (relativeTerm hH X) σ with hΔdef
  have hΔ : Δᴴ = Δ := (isHermitian_signedSum (isHermitian_relativeTerm hH X hX) σ).eq
  set δ := (2 * Real.sqrt Lb + 1) * η with hδ
  have hsq : 0 < Real.sqrt Lb := Real.sqrt_pos.2 (by exact_mod_cast hLb)
  set t := Real.sqrt Lb * η with ht
  have ht0 : 0 < t := mul_pos hsq hη
  have hquad : ∀ x, |(star x ⬝ᵥ (Δ *ᵥ x)).re| ≤ δ * (star x ⬝ᵥ x).re := by
    intro x
    have hsum : star x ⬝ᵥ (Δ *ᵥ x) =
        ∑ j ∈ range Lb, star x ⬝ᵥ (signedSum (bandTerm hH X band j) σ *ᵥ x) := by
      rw [hΔdef, ← sum_signedSum_bandTerm hH X band hband σ, sum_mulVec, dotProduct_sum]
    have hj : ∀ j ∈ range Lb, |(star x ⬝ᵥ (signedSum (bandTerm hH X band j) σ *ᵥ x)).re| ≤
        (t + η) * (star (bandProjection hH band j *ᵥ x) ⬝ᵥ (bandProjection hH band j *ᵥ x)).re +
          t⁻¹ * η ^ 2 * (star x ⬝ᵥ x).re := by
      intro j hj
      have hPP : bandProjection hH band j * bandProjection hH band j =
          bandProjection hH band j := by
        rw [bandProjection_mul_bandProjection, ite_eq_left rfl]
      exact re_band_le' (conjTranspose_bandProjection hH band j)
        (conjTranspose_upperProjection hH band j) hΔ hPP
        (bandProjection_mul_upperProjection hH band j)
        (upperProjection_mul_bandProjection hH band j) (upperProjection_mul_self hH band j)
        (posSemidef_one_sub_upperProjection hH band j) _ (signedSum_bandTerm hH X band j σ)
        (hgood j (mem_range.1 hj)) hη.le ht0 x
    have hP := sum_bandProjection_re_le hH band hband x
    have hx0 : 0 ≤ (star x ⬝ᵥ x).re := by
      rw [re_star_dotProduct_self]
      exact sum_nonneg fun c _ => Complex.normSq_nonneg _
    rw [hsum, Complex.re_sum]
    calc |∑ j ∈ range Lb, (star x ⬝ᵥ (signedSum (bandTerm hH X band j) σ *ᵥ x)).re|
        ≤ ∑ j ∈ range Lb, |(star x ⬝ᵥ (signedSum (bandTerm hH X band j) σ *ᵥ x)).re| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range Lb, ((t + η) * (star (bandProjection hH band j *ᵥ x) ⬝ᵥ
          (bandProjection hH band j *ᵥ x)).re + t⁻¹ * η ^ 2 * (star x ⬝ᵥ x).re) := sum_le_sum hj
      _ = (t + η) * ∑ j ∈ range Lb, (star (bandProjection hH band j *ᵥ x) ⬝ᵥ
          (bandProjection hH band j *ᵥ x)).re + Lb * (t⁻¹ * η ^ 2 * (star x ⬝ᵥ x).re) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      _ ≤ (t + η) * (star x ⬝ᵥ x).re + Lb * (t⁻¹ * η ^ 2 * (star x ⬝ᵥ x).re) := by
          have : 0 ≤ t + η := by linarith
          nlinarith
      _ = δ * (star x ⬝ᵥ x).re := by
          rw [hδ, ht]
          clear_value t δ
          set s := Real.sqrt Lb with hsdef
          have hs : s * s = (Lb : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          rw [← hs]
          field_simp
          ring
  have hM1 : ((δ : ℂ) • (1 : Matrix m m ℂ) - Δ).PosSemidef := by
    have hM : ((δ : ℂ) • (1 : Matrix m m ℂ) - Δ).IsHermitian := by
      show _ᴴ = _
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hΔ, Complex.star_def,
        Complex.conj_ofReal]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => ?_
    rw [re_dotProduct_eq_of_hermitian hM x, Complex.zero_le_real, sub_mulVec, smul_mulVec,
      one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul]
    have := abs_le.1 (hquad x)
    linarith
  have hM2 : (Δ + (δ : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
    have hM : (Δ + (δ : ℂ) • (1 : Matrix m m ℂ)).IsHermitian := by
      show _ᴴ = _
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hΔ, Complex.star_def,
        Complex.conj_ofReal]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => ?_
    rw [re_dotProduct_eq_of_hermitian hM x, Complex.zero_le_real, add_mulVec, smul_mulVec,
      one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul]
    have := abs_le.1 (hquad x)
    linarith
  have hS := conjTranspose_squareRoot hH
  have hSΔS : squareRoot hH * Δ * squareRoot hH = signedSum X σ := by
    rw [hΔdef, mul_signedSum_mul]
    exact congrArg (fun Y => signedSum Y σ)
      (funext fun e => squareRoot_mul_relativeTerm hH X hX hHX hHp e)
  have hSS := squareRoot_mul_self' hH hHp
  constructor
  · have h := posSemidef_conj hM1 hS
    rwa [Matrix.mul_sub, Matrix.sub_mul, hSΔS, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      hSS] at h
  · have h := posSemidef_conj hM2 hS
    rwa [Matrix.mul_add, Matrix.add_mul, hSΔS, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      hSS] at h

omit hband in
omit [DecidableEq F] in
theorem sum_relativeTerm (hHX : H = ∑ e, X e) :
    ∑ e, relativeTerm hH X e = rangeProjection hH := by
  unfold relativeTerm
  rw [← sum_mul, ← mul_sum, ← hHX, inverseSquareRoot_mul_mul_self']

omit hband in
omit [DecidableEq F] in
theorem sum_conj_relativeTerm (hHX : H = ∑ e, X e) {Q : Matrix m m ℂ}
    (hQ1 : Q * rangeProjection hH = Q) (_hQ2 : rangeProjection hH * Q = Q) :
    ∑ e, Q * relativeTerm hH X e * Q = Q * Q := by
  rw [← sum_mul, ← mul_sum, sum_relativeTerm hH X hHX, hQ1]

omit hband in
theorem rangeProjection_mul_upperProjection (j : ℕ) :
    rangeProjection hH * upperProjection hH band j = upperProjection hH band j := by
  have := congrArg conjTranspose (upperProjection_mul_rangeProjection hH band j)
  rwa [conjTranspose_mul, conjTranspose_rangeProjection, conjTranspose_upperProjection] at this

omit hband in
theorem rangeProjection_mul_bandProjection (j : ℕ) :
    rangeProjection hH * bandProjection hH band j = bandProjection hH band j := by
  have := congrArg conjTranspose (bandProjection_mul_rangeProjection hH band j)
  rwa [conjTranspose_mul, conjTranspose_rangeProjection, conjTranspose_bandProjection] at this

end Signing

theorem card_bad_le_of_bands {P U : Matrix m m ℂ} {A Y : F → Matrix m m ℂ} (hP : Pᴴ = P)
    (hU : Uᴴ = U) (hPP : P * P = P) (hUU : U * U = U) (hPU : P * U = P) (hUP : U * P = P)
    (hP1 : ((1 : Matrix m m ℂ) - P).PosSemidef) (hU1 : ((1 : Matrix m m ℂ) - U).PosSemidef)
    (hA : ∀ e, (A e).PosSemidef) (hsP : ∑ e, P * A e * P = P) (hsU : ∑ e, U * A e * U = U)
    (hYeq : ∀ e, Y e = P * A e * U + U * A e * P - P * A e * P)
    (hYh : ∀ e, (Y e).IsHermitian) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ e, ((κ : ℂ) • (1 : Matrix m m ℂ) - U * A e * U).PosSemidef) {η : ℝ} (_hη : 0 < η)
    (q : ℕ) :
    ((univ.filter fun σ : F → Bool =>
        η ^ (2 * q + 2) ≤ (trace (signedSum Y σ ^ (2 * q + 2))).re).card : ℝ) *
        η ^ (2 * q + 2) ≤
      (2 * q + 1 : ℝ) ^ (q + 1) * Fintype.card (F → Bool) * ((9 * κ) ^ (q + 1) * (trace P).re) := by
  have hAUA : ∀ e, ((κ : ℂ) • A e - A e * U * A e).PosSemidef := fun e =>
    posSemidef_smul_sub_mul_mul (hA e) hU hUU hκ0 (hκ e)
  have hPAP1 : ∀ e, ((κ : ℂ) • (1 : Matrix m m ℂ) - P * A e * P).PosSemidef := by
    intro e
    have h1 := posSemidef_conj (hκ e) hP
    have e1 : P * ((κ : ℂ) • (1 : Matrix m m ℂ) - U * A e * U) * P =
        (κ : ℂ) • P - P * A e * P := by
      calc P * ((κ : ℂ) • (1 : Matrix m m ℂ) - U * A e * U) * P =
          (κ : ℂ) • (P * P) - (P * U) * A e * (U * P) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = (κ : ℂ) • P - P * A e * P := by rw [hPP, hPU, hUP]
    rw [e1] at h1
    have h2 := hP1.smul (Complex.zero_le_real.2 hκ0)
    have := h2.add h1
    rwa [show (κ : ℂ) • ((1 : Matrix m m ℂ) - P) + ((κ : ℂ) • P - P * A e * P) =
      (κ : ℂ) • (1 : Matrix m m ℂ) - P * A e * P by rw [smul_sub]; abel] at this
  have hAPA : ∀ e, ((κ : ℂ) • A e - A e * P * A e).PosSemidef := fun e =>
    posSemidef_smul_sub_mul_mul (hA e) hP hPP hκ0 (hPAP1 e)
  have hAh : ∀ e, (A e)ᴴ = A e := fun e => (hA e).1.eq
  set Z : F → Matrix m m ℂ := fun e => P * A e * U with hZ
  set W : F → Matrix m m ℂ := fun e => P * A e * P with hW
  have hZh : ∀ e, (Z e)ᴴ = U * A e * P := by
    intro e
    simp only [hZ, conjTranspose_mul, hP, hU, hAh, Matrix.mul_assoc]
  have hYY : ∀ e, Y e * Y e = (Z e + (Z e)ᴴ + -W e)ᴴ * (Z e + (Z e)ᴴ + -W e) := by
    intro e
    have hy : Y e = Z e + (Z e)ᴴ + -W e := by
      rw [hYeq e, hZh]
      simp only [hZ, hW]
      abel
    rw [← hy, (hYh e).eq]
  have e1 : ∀ e, (Z e)ᴴ * Z e = U * (A e * P * A e) * U := fun e => by
    rw [hZh]
    simp only [hZ]
    calc U * A e * P * (P * A e * U) = U * A e * (P * P) * A e * U := by
          simp only [Matrix.mul_assoc]
      _ = U * (A e * P * A e) * U := by rw [hPP]; simp only [Matrix.mul_assoc]
  have e2 : ∀ e, (Z e)ᴴᴴ * (Z e)ᴴ = P * (A e * U * A e) * P := fun e => by
    rw [conjTranspose_conjTranspose, hZh]
    simp only [hZ]
    calc P * A e * U * (U * A e * P) = P * A e * (U * U) * A e * P := by
          simp only [Matrix.mul_assoc]
      _ = P * (A e * U * A e) * P := by rw [hUU]; simp only [Matrix.mul_assoc]
  have e3 : ∀ e, (-W e)ᴴ * (-W e) = P * (A e * P * A e) * P := fun e => by
    rw [conjTranspose_neg, neg_mul_neg]
    simp only [hW, conjTranspose_mul, hP, hAh]
    calc _ = P * A e * (P * P) * A e * P := by
          simp only [Matrix.mul_assoc]
      _ = P * (A e * P * A e) * P := by rw [hPP]; simp only [Matrix.mul_assoc]
  set V := ∑ e, Y e * Y e with hVdef
  set V1 := ∑ e, (Z e)ᴴ * Z e with hV1def
  set V2 := ∑ e, (Z e)ᴴᴴ * (Z e)ᴴ with hV2def
  set V3 := ∑ e, (-W e)ᴴ * (-W e) with hV3def
  have hS : ((V1 + V2 + V3) + (V1 + V2 + V3) + (V1 + V2 + V3) - V).PosSemidef := by
    have h := posSemidef_sum univ fun e _ => posSemidef_three_mul_sub (Z e) (Z e)ᴴ (-W e)
    simp only [← hYY] at h
    simp only [sum_sub_distrib, sum_add_distrib] at h
    exact h
  have hconj : ∀ (Q B : Matrix m m ℂ) (e : F), Qᴴ = Q →
      ((κ : ℂ) • A e - A e * B * A e).PosSemidef →
        ((κ : ℂ) • (Q * A e * Q) - Q * (A e * B * A e) * Q).PosSemidef := by
    intro Q B e hQ h
    have := posSemidef_conj h hQ
    rwa [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc] at this
  have hV1 : ((κ : ℂ) • U - V1).PosSemidef := by
    have h := posSemidef_sum univ fun e _ => hconj U P e hU (hAPA e)
    rw [sum_sub_distrib, ← smul_sum, hsU] at h
    simpa only [hV1def, e1] using h
  have hV2 : ((κ : ℂ) • P - V2).PosSemidef := by
    have h := posSemidef_sum univ fun e _ => hconj P U e hP (hAUA e)
    rw [sum_sub_distrib, ← smul_sum, hsP] at h
    simpa only [hV2def, e2] using h
  have hV3 : ((κ : ℂ) • P - V3).PosSemidef := by
    have h := posSemidef_sum univ fun e _ => hconj P P e hP (hAPA e)
    rw [sum_sub_distrib, ← smul_sum, hsP] at h
    simpa only [hV3def, e3] using h
  have hκc : (0 : ℂ) ≤ (κ : ℂ) := Complex.zero_le_real.2 hκ0
  have hT1 := (hV1.add (hU1.smul hκc))
  have hT2 := (hV2.add (hP1.smul hκc))
  have hT3 := (hV3.add (hP1.smul hκc))
  have hV9 : (((9 * κ : ℝ) : ℂ) • (1 : Matrix m m ℂ) - V).PosSemidef := by
    have h := hS.add (((hT1.add hT2).add hT3).add (((hT1.add hT2).add hT3).add
      ((hT1.add hT2).add hT3)))
    have e : ((9 * κ : ℝ) : ℂ) • (1 : Matrix m m ℂ) - V =
        V1 + V2 + V3 + (V1 + V2 + V3) + (V1 + V2 + V3) - V +
          ((κ • U - V1 + κ • (1 - U) + (κ • P - V2 + κ • (1 - P)) +
            (κ • P - V3 + κ • (1 - P))) +
          ((κ • U - V1 + κ • (1 - U) + (κ • P - V2 + κ • (1 - P)) +
            (κ • P - V3 + κ • (1 - P))) +
          (κ • U - V1 + κ • (1 - U) + (κ • P - V2 + κ • (1 - P)) +
            (κ • P - V3 + κ • (1 - P))))) := by
      push_cast
      simp only [smul_sub]
      module
    rw [e]
    exact h
  have hVpsd : V.PosSemidef := posSemidef_sum univ fun e _ => by
    rw [hYY e]
    exact posSemidef_conjTranspose_mul_self _
  have htr12 : (trace V1).re = (trace V2).re := by
    rw [hV1def, hV2def, trace_sum, trace_sum]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    rw [conjTranspose_conjTranspose, trace_mul_comm]
  have htrV : (trace V).re ≤ 9 * κ * (trace P).re := by
    have h1 := re_trace_le_of_posSemidef_sub hS
    have h2 := re_trace_le_of_posSemidef_sub hV2
    have h3 := re_trace_le_of_posSemidef_sub hV3
    simp only [trace_add, Complex.add_re, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      at h1 h2 h3
    linarith
  have hK := khintchine hYh q
  have hpow := re_trace_pow_succ_le hVpsd (by positivity) hV9 q
  have hbound : (trace (V ^ (q + 1))).re ≤ (9 * κ) ^ (q + 1) * (trace P).re := by
    calc (trace (V ^ (q + 1))).re ≤ (9 * κ) ^ q * (trace V).re := hpow
      _ ≤ (9 * κ) ^ q * (9 * κ * (trace P).re) :=
          mul_le_mul_of_nonneg_left htrV (pow_nonneg (by positivity) q)
      _ = (9 * κ) ^ (q + 1) * (trace P).re := by ring
  have hnn : ∀ σ : F → Bool, 0 ≤ (trace (signedSum Y σ ^ (2 * q + 2))).re := fun σ => by
    rw [trace_pow_re (isHermitian_signedSum hYh σ)]
    exact sum_nonneg fun k _ => (show Even (2 * q + 2) from ⟨q + 1, by ring⟩).pow_nonneg _
  have hmarkov : ((univ.filter fun σ : F → Bool =>
      η ^ (2 * q + 2) ≤ (trace (signedSum Y σ ^ (2 * q + 2))).re).card : ℝ) * η ^ (2 * q + 2) ≤
        ∑ σ : F → Bool, (trace (signedSum Y σ ^ (2 * q + 2))).re := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc ∑ _σ ∈ univ.filter (fun σ : F → Bool =>
          η ^ (2 * q + 2) ≤ (trace (signedSum Y σ ^ (2 * q + 2))).re), η ^ (2 * q + 2)
        ≤ ∑ σ ∈ univ.filter (fun σ : F → Bool =>
          η ^ (2 * q + 2) ≤ (trace (signedSum Y σ ^ (2 * q + 2))).re),
            (trace (signedSum Y σ ^ (2 * q + 2))).re := sum_le_sum fun σ hσ => (mem_filter.1 hσ).2
      _ ≤ ∑ σ : F → Bool, (trace (signedSum Y σ ^ (2 * q + 2))).re :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun σ _ _ => hnn σ
  have hc : (0 : ℝ) ≤ (2 * q + 1 : ℝ) ^ (q + 1) * Fintype.card (F → Bool) := by positivity
  calc _ ≤ _ := hmarkov
    _ ≤ _ := hK
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hc

end

end B0173
