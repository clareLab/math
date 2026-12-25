module

public import SelbergOrthogonality.Boundary.Theorem

@[expose] public section

noncomputable section

open Filter Topology Finset PowerSeries
open scoped ComplexConjugate

namespace Selberg.Boundary

open Prescription

theorem constantCoeff_geom (b : ℂ) : constantCoeff (geom b) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_geom, pow_zero]

theorem geom_inv (b : ℂ) : (geom b)⁻¹ = 1 - C b * X :=
  (PowerSeries.inv_eq_iff_mul_eq_one (by rw [constantCoeff_geom]; exact one_ne_zero)).mpr
    (by rw [mul_comm]; exact geom_mul b)

theorem rescale_geom (e b : ℂ) : rescale e (geom b) = geom (e * b) := by
  rw [geom, rescale_mk, geom]
  congr 1
  funext n
  rw [mul_pow]

theorem coeff_geom_mul_lin (g h : ℂ) (l : ℕ) :
    coeff (l + 1) (geom g * (1 - C h * X)) = g ^ (l + 1) - h * g ^ l := by
  rw [mul_sub, mul_one, map_sub, show geom g * (C h * X) = C h * (geom g * X) by ring,
    coeff_C_mul, coeff_succ_mul_X, coeff_geom, coeff_geom]

theorem coeff_one_sub_mul (b : ℂ) (D : PowerSeries ℂ) (m : ℕ) :
    coeff (m + 1) ((1 - C b * X) * D) = coeff (m + 1) D - b * coeff m D := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

theorem coeff_zero_one_sub_mul (b : ℂ) (D : PowerSeries ℂ) :
    coeff 0 ((1 - C b * X) * D) = coeff 0 D := by
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero]

theorem coeff_logSeries_geom (b : ℂ) {n : ℕ} (hn : n ≠ 0) :
    coeff n (logSeries (geom b)) = b ^ n / n := by
  unfold logSeries
  rw [coeff_mk, ite_eq_right hn, geom_inv]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  congr 1
  rcases m with _ | m
  · rw [coeff_zero_one_sub_mul, coeff_derivative, coeff_geom]
    push_cast
    ring
  · rw [coeff_one_sub_mul, coeff_derivative, coeff_derivative, coeff_geom, coeff_geom]
    push_cast
    ring

theorem coeff_lin (a : ℂ) (n : ℕ) :
    coeff n (1 + C a * X) = if n = 0 then 1 else if n = 1 then a else 0 := by
  rw [map_add, coeff_one, coeff_C_mul, coeff_X]
  split_ifs <;> simp_all

theorem eta0_pos {d : ℕ} (hd : 2 ≤ d) : 0 < eta0 d := by
  unfold eta0 tau
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (div_pos one_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)))
    (by norm_num)

theorem exists_P0 {η : ℝ} (hη : 0 < η) :
    ∃ P0 : ℕ, 3 ≤ P0 ∧ ∀ p : ℕ, P0 ≤ p → 2 * Real.sqrt (Real.log p) ≤ (p : ℝ) ^ η := by
  have h := (isLittleO_log_rpow_atTop (by linarith : 0 < 2 * η)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨X0, hX⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  refine ⟨max 3 ⌈X0⌉₊, le_max_left _ _, fun p hp => ?_⟩
  have hpX : X0 ≤ p := (Nat.le_ceil X0).trans (by exact_mod_cast (le_max_right _ _).trans hp)
  obtain ⟨h1, h2⟩ := hX p hpX
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hl := Real.log_nonneg h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_nonneg (Real.rpow_nonneg hp0 _)] at h1
  have hsq : (p : ℝ) ^ (2 * η) = ((p : ℝ) ^ η) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
    ring_nf
  rw [hsq] at h1
  have hr := Real.sq_sqrt hl
  have hr0 := Real.sqrt_nonneg (Real.log p)
  have hq0 := Real.rpow_nonneg hp0 η
  nlinarith

def lalpha (P0 : ℕ) (s : ℝ) (p : ℕ) : ℂ :=
  if P0 ≤ p then ((s * Real.sqrt (Real.log p) : ℝ) : ℂ) else 0

def largeData (P0 : ℕ) (s : ℝ) : LocalData where
  A0 p := geom (-lalpha P0 s p)
  Q ε p c := geom (-(((ε : ℤ) : ℂ) * lalpha P0 s p + c))

theorem two_sqrt_log_le (p : ℕ) : 2 * Real.sqrt (Real.log p) ≤ 1 + Real.log p := by
  have hl := Real.log_natCast_nonneg p
  have hr := Real.sq_sqrt hl
  nlinarith [sq_nonneg (Real.sqrt (Real.log p) - 1)]

theorem lalpha_norm (P0 : ℕ) {s : ℝ} (hs : |s| = 1) (p : ℕ) :
    ‖lalpha P0 s p‖ ≤ Real.sqrt (Real.log p) := by
  unfold lalpha
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hs, one_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp [Real.sqrt_nonneg]

theorem norm_unit_mul (ε : ℤˣ) (b : ℂ) : ‖((ε : ℤ) : ℂ) * b‖ = ‖b‖ := by
  rw [norm_mul, norm_of_sign (unit_cast ε), one_mul]

theorem inverseBound_lin {p : ℕ} {b : ℂ} (hb : ‖b‖ ≤ 1 + Real.log p) :
    InverseBound 1 p (1 - C b * X) := by
  intro l hl
  rw [Real.rpow_one, one_mul]
  have hl1 : (1 : ℝ) ≤ 1 + l := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hlog := Real.log_natCast_nonneg p
  have h : ‖coeff l (1 - C b * X)‖ ≤ ‖b‖ := by
    rw [map_sub, coeff_one, ite_eq_right (by omega), zero_sub, norm_neg, coeff_C_mul, coeff_X]
    split_ifs <;> simp
  calc _ ≤ ‖b‖ := h
    _ ≤ 1 + Real.log p := hb
    _ ≤ (1 + l) * (1 + Real.log p) := le_mul_of_one_le_left (by linarith) hl1

theorem coeffBound_of_pow {d p : ℕ} {B : PowerSeries ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1 + Real.log p) (h2 : ρ ≤ (p : ℝ) ^ eta0 d)
    (hB : ∀ l, 1 ≤ l → ‖coeff l B‖ ≤ ρ ^ l) : CoeffBound d 1 p B := by
  intro l hl
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have e1 : (1 + Real.log p) ^ ((1 : ℝ) * l) = (1 + Real.log p) ^ l := by
    rw [one_mul, Real.rpow_natCast]
  have e2 : (p : ℝ) ^ (eta0 d * l) = ((p : ℝ) ^ eta0 d) ^ l := Real.rpow_mul_natCast hp0 _ _
  have e3 : (1 + (l : ℝ)) ^ (1 : ℝ) = 1 + l := Real.rpow_one _
  rw [e1, e2, e3, one_mul]
  have hq0 : 0 ≤ (p : ℝ) ^ eta0 d := Real.rpow_nonneg hp0 _
  have hm : ρ ^ l ≤ min ((1 + Real.log p) ^ l) (((p : ℝ) ^ eta0 d) ^ l) :=
    le_min (pow_le_pow_left₀ hρ0 h1 l) (pow_le_pow_left₀ hρ0 h2 l)
  have hm0 : 0 ≤ min ((1 + Real.log p) ^ l) (((p : ℝ) ^ eta0 d) ^ l) :=
    le_min (by positivity) (by positivity)
  calc ‖coeff l B‖ ≤ ρ ^ l := hB l hl
    _ ≤ _ := hm
    _ ≤ (1 + l) * min ((1 + Real.log p) ^ l) (((p : ℝ) ^ eta0 d) ^ l) :=
        le_mul_of_one_le_left hm0 (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])

theorem geom_bounds {d p : ℕ} {b : ℂ} {ρ : ℝ} (hb : ‖b‖ ≤ ρ) (h1 : ρ ≤ 1 + Real.log p)
    (h2 : ρ ≤ (p : ℝ) ^ eta0 d) :
    CoeffBound d 1 p (geom b) ∧ CoeffBound d 1 p (logSeries (geom b)) ∧
      InverseBound 1 p (geom b)⁻¹ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hb
  refine ⟨coeffBound_of_pow hρ0 h1 h2 fun l _ => ?_, coeffBound_of_pow hρ0 h1 h2 fun l hl => ?_,
    by rw [geom_inv]; exact inverseBound_lin (hb.trans h1)⟩
  · rw [coeff_geom, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb l
  · rw [coeff_logSeries_geom b (by omega), norm_div, norm_pow, Complex.norm_natCast]
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc ‖b‖ ^ l / l ≤ ‖b‖ ^ l := div_le_self (by positivity) hl1
      _ ≤ ρ ^ l := pow_le_pow_left₀ (norm_nonneg _) hb l

theorem largeData_isLocal {d : ℕ} (_hd : 5 ≤ d) {P0 : ℕ} (hP3 : 3 ≤ P0)
    (hP0 : ∀ p : ℕ, P0 ≤ p → 2 * Real.sqrt (Real.log p) ≤ (p : ℝ) ^ eta0 d) {s : ℝ}
    (hs : |s| = 1) : IsLocalData d (largeData P0 s) 1 P0 := by
  have hρ : ∀ p : ℕ, ∃ ρ : ℝ, ‖lalpha P0 s p‖ ≤ ρ ∧ ρ ≤ 1 + Real.log p ∧
      ρ ≤ (p : ℝ) ^ eta0 d := by
    intro p
    by_cases hp : P0 ≤ p
    · refine ⟨2 * Real.sqrt (Real.log p), ?_, two_sqrt_log_le p, hP0 p hp⟩
      have := lalpha_norm P0 hs p
      linarith [Real.sqrt_nonneg (Real.log p)]
    · refine ⟨0, by simp [lalpha, hp], by linarith [Real.log_natCast_nonneg p],
        Real.rpow_nonneg (Nat.cast_nonneg p) _⟩
  have hsA : ∀ (ε : ℤˣ) p, signed ε ((largeData P0 s).A0 p) =
      geom (((ε : ℤ) : ℂ) * -lalpha P0 s p) := by
    intro ε p
    exact rescale_geom _ _
  have hQb : ∀ (ε : ℤˣ) p c, P0 ≤ p → Admissible p c →
      ‖-(((ε : ℤ) : ℂ) * lalpha P0 s p + c)‖ ≤ 2 * Real.sqrt (Real.log p) := by
    intro ε p c hp hc
    have hl : 1 < Real.log p := one_lt_log (hP3.trans hp)
    have hsq : 1 ≤ Real.sqrt (Real.log p) := by
      rw [Real.le_sqrt' one_pos]
      linarith
    have hc' : ‖c‖ ≤ 1 := hc.trans (by rw [div_le_one (by linarith)]; exact hl.le)
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_unit_mul]
    linarith [lalpha_norm P0 hs p]
  refine ⟨fun p _ => constantCoeff_geom _, fun ε p c _ _ _ => constantCoeff_geom _,
    fun ε p _ _ => ?_, fun ε p _ => ?_, fun ε p c _ hp hc => ?_, fun ε p c _ hp hc => ?_,
    fun ε p c c' _ hp hc hc' l hl => ?_⟩
  · rw [hsA]
    change geom (-(((ε : ℤ) : ℂ) * lalpha P0 s p + 0)) = _
    congr 1
    ring
  · obtain ⟨ρ, h0, h1, h2⟩ := hρ p
    have hA := geom_bounds (b := -lalpha P0 s p) (by rwa [norm_neg]) h1 h2
    have hS := geom_bounds (b := ((ε : ℤ) : ℂ) * -lalpha P0 s p)
      (by rwa [norm_unit_mul, norm_neg]) h1 h2
    rw [hsA]
    exact ⟨hA.1, hS.1, hS.2.1, hA.2.2, hS.2.2⟩
  · exact geom_bounds (hQb ε p c hp hc) (two_sqrt_log_le p) (hP0 p hp)
  · rw [hsA]
    change coeff 1 (geom (((ε : ℤ) : ℂ) * -lalpha P0 s p) *
      (geom (-(((ε : ℤ) : ℂ) * lalpha P0 s p + c)))⁻¹) = c
    rw [geom_inv, coeff_geom_mul_lin _ _ 0]
    ring
  · rw [hsA]
    change ‖coeff l (geom (((ε : ℤ) : ℂ) * -lalpha P0 s p) *
      (geom (-(((ε : ℤ) : ℂ) * lalpha P0 s p + c)))⁻¹) -
      coeff l (geom (((ε : ℤ) : ℂ) * -lalpha P0 s p) *
      (geom (-(((ε : ℤ) : ℂ) * lalpha P0 s p + c')))⁻¹)‖ ≤ _
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [geom_inv, geom_inv, coeff_geom_mul_lin, coeff_geom_mul_lin,
      show ∀ g h h' : ℂ, g ^ (k + 1) - h * g ^ k - (g ^ (k + 1) - h' * g ^ k) = (h' - h) * g ^ k
        from fun g h h' => by ring,
      show -(((ε : ℤ) : ℂ) * lalpha P0 s p + c') - -(((ε : ℤ) : ℂ) * lalpha P0 s p + c) = c - c'
        by ring, norm_mul, norm_pow, norm_unit_mul, norm_neg, Real.rpow_one, one_mul]
    have hlog := Real.log_natCast_nonneg p
    have hg : ‖lalpha P0 s p‖ ≤ 1 + Real.log p :=
      (lalpha_norm P0 hs p).trans (by linarith [two_sqrt_log_le p, Real.sqrt_nonneg (Real.log p)])
    have hgk : ‖lalpha P0 s p‖ ^ k ≤ (1 + Real.log p) ^ (k + 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) hg k).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hgk (norm_nonneg _)

theorem largeData_real (P0 : ℕ) (s : ℝ) : RealData (largeData P0 s) P0 := by
  have hα : ∀ p, conj (lalpha P0 s p) = lalpha P0 s p := by
    intro p
    unfold lalpha
    split_ifs
    · exact Complex.conj_ofReal _
    · exact map_zero _
  have hce : ∀ ε : ℤˣ, conj ((ε : ℤ) : ℂ) = ((ε : ℤ) : ℂ) := fun ε => by
    rcases unit_cast ε with h | h <;> rw [h] <;> simp
  refine ⟨fun p n _ => ?_, fun ε p n _ => ?_, fun ε p c n _ _ _ => ?_⟩
  · change (coeff n (geom (-lalpha P0 s p))).im = 0
    rw [coeff_geom, ← Complex.conj_eq_iff_im, map_pow, map_neg, hα]
  · change (coeff n (rescale (((ε : ℤ) : ℂ)) (geom (-lalpha P0 s p)))).im = 0
    rw [rescale_geom, coeff_geom, ← Complex.conj_eq_iff_im, map_pow, map_mul, map_neg, hα, hce]
  · change coeff n (geom (-(((ε : ℤ) : ℂ) * lalpha P0 s p + conj c))) =
      conj (coeff n (geom (-(((ε : ℤ) : ℂ) * lalpha P0 s p + c))))
    rw [coeff_geom, coeff_geom, map_pow, map_neg, map_add, map_mul, hα, hce]

theorem largeCoeff_eq (P0 L : ℕ) (s : ℝ) (ε : ℕ → ℤˣ) (c : ℕ → ℂ) :
    localCoeff (largeData P0 s) L ε c = eulerCoeff fun p =>
      1 + C (((ε p : ℤ) : ℂ) * lalpha P0 s p + if p < L then 0 else c p) * X := by
  unfold localCoeff
  congr 1
  funext p
  split_ifs
  · change (rescale (((ε p : ℤ) : ℂ)) (geom (-lalpha P0 s p)))⁻¹ = _
    rw [rescale_geom, geom_inv, add_zero, mul_neg, map_neg, neg_mul, sub_neg_eq_add]
  · change (geom (-(((ε p : ℤ) : ℂ) * lalpha P0 s p + c p)))⁻¹ = _
    rw [geom_inv, map_neg, neg_mul, sub_neg_eq_add]

theorem not_polynomialEuler_of_linear {a : Coeff} {p : ℕ} (hp : p.Prime)
    (hlin : ∀ k, a (p ^ k) = coeff k (1 + C (a p) * X)) (ha : a p ≠ 0) : ¬ PolynomialEuler a := by
  intro h
  obtain ⟨n, α, hα⟩ := h p hp
  have heq : 1 + C (a p) * X = unitFactor α := by
    ext k
    rw [← hlin k, hα k]
  have hprod : constantCoeff (∏ j, (1 - C (α j) * X)) = 1 := by
    rw [map_prod]
    simp
  have h1 : (1 + C (a p) * X) * ∏ j, (1 - C (α j) * X) = 1 := by
    rw [heq, unitFactor]
    exact PowerSeries.inv_mul_cancel _ (by rw [hprod]; exact one_ne_zero)
  let Pl : Polynomial ℂ := (1 + Polynomial.C (a p) * Polynomial.X) *
    ∏ j, (1 - Polynomial.C (α j) * Polynomial.X)
  have hcoe : (Pl : PowerSeries ℂ) = ((1 : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [Polynomial.coe_one, ← h1]
    simp only [Pl, Polynomial.coe_mul, coe_prod_linear, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X]
  have hPl : Pl = 1 := Polynomial.coe_injective ℂ hcoe
  have hev : Polynomial.eval (-(a p)⁻¹) Pl = 0 := by
    simp only [Pl, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_neg, mul_inv_cancel₀ ha, add_neg_cancel, zero_mul]
  rw [hPl, Polynomial.eval_one] at hev
  exact one_ne_zero hev

theorem large_pair {e ca cb σ : ℂ} {sa sb r δ : ℝ} (he : e = 1 ∨ e = -1) (hsa : |sa| = 1)
    (hsb : |sb| = 1) (hσ : σ = ((sa * sb : ℝ) : ℂ)) (hr : 0 ≤ r) (hca : ‖ca‖ ≤ δ)
    (hcb : ‖cb‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖(e * ((sa * r : ℝ) : ℂ) + ca) * conj (e * ((sb * r : ℝ) : ℂ) + cb) -
      σ * ((r ^ 2 : ℝ) : ℂ)‖ ≤ 2 * r * δ + δ := by
  have hce : conj e = e := by rcases he with rfl | rfl <;> simp
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hca
  have hen : ‖e‖ = 1 := norm_of_sign he
  rw [map_add, map_mul, hce, Complex.conj_ofReal, hσ]
  have hid : (e * ((sa * r : ℝ) : ℂ) + ca) * (e * ((sb * r : ℝ) : ℂ) + conj cb) -
      ((sa * sb : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) =
      e * (((sa * r : ℝ) : ℂ) * conj cb) + e * (ca * ((sb * r : ℝ) : ℂ)) + ca * conj cb := by
    push_cast
    linear_combination (sa * r * (sb * r) : ℂ) * he2
  rw [hid]
  have ha : ‖((sa * r : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsa, one_mul, abs_of_nonneg hr]
  have hb : ‖((sb * r : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsb, one_mul, abs_of_nonneg hr]
  calc _ ≤ ‖e * (((sa * r : ℝ) : ℂ) * conj cb)‖ + ‖e * (ca * ((sb * r : ℝ) : ℂ))‖ +
        ‖ca * conj cb‖ := norm_add₃_le
    _ ≤ 1 * (r * δ) + 1 * (δ * r) + δ * δ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, hen, ha, hb]
        gcongr
    _ ≤ 2 * r * δ + δ := by nlinarith

theorem primesTo_eq_Ioc (x : ℝ) : primesTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [primesTo, mem_filter, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by omega, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by omega, h2⟩, h3⟩

theorem sumAsymp_of_bound {a b : Coeff} {σ : ℂ} (hσ : ‖σ‖ ≤ 1) {M : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ p, p.Prime → M ≤ p → ‖a p * conj (b p) - σ * Real.log p‖ ≤ 3 * (p : ℝ) ^ (-θ)) :
    SumAsymp a b σ Real.log := by
  set r : ℕ → ℝ := fun n => if n.Prime then ‖(a n * conj (b n) - σ * Real.log n) / n‖ else 0
  have hr0 : ∀ n, 0 ≤ r n := fun n => by
    simp only [r]
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hr : Summable r := by
    refine summable_tail (L := max M 1) hθ hr0 fun n hn => ?_
    simp only [r]
    split_ifs with hp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
      rw [norm_div, Complex.norm_natCast, Real.rpow_sub_one hn0.ne', ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hn0.le
      have := h n hp (le_of_max_le_left hn)
      have h0 : 0 ≤ (n : ℝ) ^ (-θ) := Real.rpow_nonneg hn0.le _
      linarith
    · positivity
  refine ⟨∑' n, r n + (Real.log 4 + 4), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hM := Mertens.sum_log_prime_div_eq_log hx
  rw [← primesTo_eq_Ioc] at hM
  have h1 : ∑ p ∈ primesTo x, (a p * conj (b p) - σ * Real.log p) / p =
      corr a b x - σ * ∑ p ∈ primesTo x, ((Real.log p : ℝ) : ℂ) / p := by
    rw [corr, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  have e1 : corr a b x - σ * ((Real.log x : ℝ) : ℂ) =
      ∑ p ∈ primesTo x, (a p * conj (b p) - σ * Real.log p) / p +
        σ * (((∑ p ∈ primesTo x, Real.log p / p - Real.log x : ℝ)) : ℂ) := by
    rw [h1, Complex.ofReal_sub, Complex.ofReal_sum]
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    have hs : ∑ p ∈ primesTo x, ‖(a p * conj (b p) - σ * Real.log p) / p‖ =
        ∑ p ∈ primesTo x, r p := by
      refine sum_congr rfl fun p hp => ?_
      simp only [r, ite_eq_left (mem_filter.mp hp).2]
    rw [hs]
    exact hr.sum_le_tsum _ fun n _ => hr0 n
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖σ‖ * |∑ p ∈ primesTo x, Real.log p / p - Real.log x| ≤ 1 * (Real.log 4 + 4) :=
          mul_le_mul hσ hM (abs_nonneg _) zero_le_one
      _ = Real.log 4 + 4 := one_mul _

theorem large_of_main {extra : ℕ → Coeff → Prop} (hmain : ∀ d, MainTheorem (extra d)) :
    LargeConstruction extra := by
  intro d hd
  have hd2 : 2 ≤ d := by omega
  obtain ⟨P0, hP3, hP0⟩ := exists_P0 (eta0_pos hd2)
  let S : Fin 2 → LocalData := ![largeData P0 1, largeData P0 (-1)]
  have hS : ∀ i, IsLocalData d (S i) 1 P0 := by
    intro i
    fin_cases i
    · exact largeData_isLocal hd hP3 hP0 (by norm_num)
    · exact largeData_isLocal hd hP3 hP0 (by norm_num)
  obtain ⟨L₁, hL₁⟩ := hmain d d hd 2 S 1 P0 hS
  let L := max L₁ P0
  have hLP : P0 ≤ L := le_max_right _ _
  obtain ⟨ε, c, hc⟩ := hL₁ L (le_max_left _ _)
  let Fp : Coeff := localCoeff (largeData P0 1) L ε (c 0)
  let Fm : Coeff := localCoeff (largeData P0 (-1)) L ε (c 1)
  have hc0 := hc 0
  have hc1 := hc 1
  change (∀ p : ℕ, p.Prime → L ≤ p → ‖c 0 p‖ ≤ _) ∧ BaseConclusion d L Fp ∧
    (RealData (largeData P0 1) P0 → RealCoeff Fp) ∧ extra d Fp at hc0
  change (∀ p : ℕ, p.Prime → L ≤ p → ‖c 1 p‖ ≤ _) ∧ BaseConclusion d L Fm ∧
    (RealData (largeData P0 (-1)) P0 → RealCoeff Fm) ∧ extra d Fm at hc1
  let e : ℕ → ℂ := fun p => ((ε p : ℤ) : ℂ)
  have he : ∀ p, e p = 1 ∨ e p = -1 := fun p => unit_cast (ε p)
  have hθ := thetaMain_pos hd2
  have hcoefS : ∀ (s : ℝ) (cc : ℕ → ℂ), ∀ p, p.Prime →
      localCoeff (largeData P0 s) L ε cc p = e p * lalpha P0 s p + if p < L then 0 else cc p := by
    intro s cc p hp
    rw [largeCoeff_eq, eulerCoeff_prime hp (by rw [coeff_lin, ite_eq_left rfl]), coeff_lin,
      ite_eq_right one_ne_zero, ite_eq_left rfl]
  have hpowS : ∀ (s : ℝ) (cc : ℕ → ℂ), ∀ p, p.Prime → ∀ k,
      localCoeff (largeData P0 s) L ε cc (p ^ k) =
        coeff k (1 + C (localCoeff (largeData P0 s) L ε cc p) * X) := by
    intro s cc p hp k
    rw [hcoefS s cc p hp, largeCoeff_eq, eulerCoeff_prime_pow _ hp
      (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_lin, ite_eq_left rfl])]
  have hlinS : ∀ (s : ℝ) (cc : ℕ → ℂ), LinearEuler (localCoeff (largeData P0 s) L ε cc) := by
    intro s cc
    unfold LinearEuler
    conv_lhs => rw [largeCoeff_eq]
    apply eulerCoeff_congr
    intro p hp
    rw [hcoefS s cc p hp]
  have hbig : ∀ (s : ℝ) (cc : ℕ → ℂ), |s| = 1 → ∀ p, p.Prime → L ≤ p →
      localCoeff (largeData P0 s) L ε cc p = e p * ((s * Real.sqrt (Real.log p) : ℝ) : ℂ) + cc p := by
    intro s cc _ p hp hLp
    rw [hcoefS s cc p hp, ite_eq_right (by omega)]
    simp only [lalpha, ite_eq_left (hLP.trans hLp)]
  have hδ : ∀ (i : Fin 2), ∀ p, p.Prime → L ≤ p → ‖c i p‖ ≤ 1 / Real.log p := by
    intro i p hp hLp
    exact small_le_inv_log hd2 (by omega) ((hc i).1 p hp hLp)
  have hlow : ∀ (s : ℝ) (cc : ℕ → ℂ), |s| = 1 → ∀ p, p.Prime → L ≤ p →
      ‖cc p‖ ≤ 1 / Real.log p →
      Real.sqrt (Real.log p) - 1 / Real.log p ≤ ‖localCoeff (largeData P0 s) L ε cc p‖ := by
    intro s cc hs p hp hLp hcc
    rw [hbig s cc hs p hp hLp]
    have h1 : ‖e p * ((s * Real.sqrt (Real.log p) : ℝ) : ℂ)‖ = Real.sqrt (Real.log p) := by
      rw [norm_mul, norm_of_sign (he p), one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        hs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 := norm_sub_norm_le (e p * ((s * Real.sqrt (Real.log p) : ℝ) : ℂ)) (-cc p)
    rw [sub_neg_eq_add, norm_neg, h1] at h2
    linarith
  have hsqrt_gt : ∀ p : ℕ, 3 ≤ p → 1 < Real.sqrt (Real.log p) ∧ 1 / Real.log p < 1 := by
    intro p hp
    have hl := one_lt_log hp
    exact ⟨by rw [Real.lt_sqrt zero_le_one]; linarith, by rw [div_lt_one (by linarith)]; exact hl⟩
  have hunb : ∀ (s : ℝ) (i : Fin 2), |s| = 1 →
      ¬ ∃ C : ℝ, ∀ p : ℕ, p.Prime → ‖localCoeff (largeData P0 s) L ε (c i) p‖ ≤ C := by
    rintro s i hs ⟨C0, hC0⟩
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (max L ⌈Real.exp ((|C0| + 2) ^ 2)⌉₊)
    have hLp : L ≤ p := (le_max_left _ _).trans hp1
    have hexp : Real.exp ((|C0| + 2) ^ 2) ≤ p :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp1)
    have hlog : (|C0| + 2) ^ 2 ≤ Real.log p := by
      rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos ((|C0| + 2) ^ 2)])]
      exact hexp
    have hsq : |C0| + 2 ≤ Real.sqrt (Real.log p) := by
      rw [Real.le_sqrt (by positivity) (by linarith [sq_nonneg (|C0| + 2)])]
      exact hlog
    have hl := hlow s (c i) hs p hp hLp (hδ i p hp hLp)
    have h3 := (hsqrt_gt p (by omega)).2
    have := hC0 p hp
    linarith [le_abs_self C0]
  have hpair : ∀ (sa sb : ℝ) (ia ib : Fin 2), |sa| = 1 → |sb| = 1 → ∀ σ : ℂ,
      σ = ((sa * sb : ℝ) : ℂ) → ∀ p, p.Prime → L ≤ p →
      ‖localCoeff (largeData P0 sa) L ε (c ia) p * conj (localCoeff (largeData P0 sb) L ε (c ib) p)
        - σ * Real.log p‖ ≤ 3 * (p : ℝ) ^ (-thetaMain d) := by
    intro sa sb ia ib hsa hsb σ hσ p hp hLp
    rw [hbig sa _ hsa p hp hLp, hbig sb _ hsb p hp hLp]
    have hl0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hdb := delta_bounds hd2 (show 3 ≤ p by omega)
    have hk := large_pair (he p) hsa hsb hσ (Real.sqrt_nonneg (Real.log p)) ((hc ia).1 p hp hLp)
      ((hc ib).1 p hp hLp) hdb.1
    rw [Real.sq_sqrt hl0] at hk
    have hr : Real.sqrt (Real.log p) ≤ Real.log p := by
      have hl := one_lt_log (show 3 ≤ p by omega)
      rw [Real.sqrt_le_left hl0]
      nlinarith
    have hδ0 : 0 ≤ (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ) :=
      (norm_nonneg _).trans ((hc ia).1 p hp hLp)
    have hrδ : Real.sqrt (Real.log p) * ((p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ)) ≤
        (p : ℝ) ^ (-thetaMain d) := by
      calc _ ≤ Real.log p * ((p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hr hδ0
        _ = (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ) * Real.log p := by ring
        _ ≤ _ := hdb.2.1
    linarith [hdb.2.2]
  have hp1 : |(1 : ℝ)| = 1 := by norm_num
  have hm1 : |(-1 : ℝ)| = 1 := by norm_num
  obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes L
  have hq3 : 3 ≤ q := by omega
  refine ⟨Fp, Fm, ?_, hc0.2.1.1, hc1.2.1.1, ?_, hc0.2.2.1 (largeData_real P0 1),
    hc1.2.2.1 (largeData_real P0 (-1)), hlinS 1 (c 0), hlinS (-1) (c 1),
    sumAsymp_of_bound (by norm_num) hθ (hpair 1 1 0 0 hp1 hp1 1 (by push_cast; ring)),
    sumAsymp_of_bound (by norm_num) hθ (hpair (-1) (-1) 1 1 hm1 hm1 1 (by push_cast; ring)),
    sumAsymp_of_bound (by norm_num) hθ (hpair 1 (-1) 0 1 hp1 hm1 (-1) (by push_cast; ring)),
    ?_, ?_, hunb 1 0 hp1, hunb (-1) 1 hm1, hc0.2.2.2, hc1.2.2.2⟩
  · intro hpm
    have h1 := hbig 1 (c 0) hp1 q hq hq1
    have h2 := hbig (-1) (c 1) hm1 q hq hq1
    have heq : Fp q = Fm q := by rw [hpm]
    change localCoeff (largeData P0 1) L ε (c 0) q = localCoeff (largeData P0 (-1)) L ε (c 1) q
      at heq
    rw [h1, h2] at heq
    have hdiff : e q * ((2 * Real.sqrt (Real.log q) : ℝ) : ℂ) = c 1 q - c 0 q := by
      push_cast at heq ⊢
      linear_combination heq
    have hn := congrArg norm hdiff
    rw [norm_mul, norm_of_sign (he q), one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at hn
    have h3 := norm_sub_le (c 1 q) (c 0 q)
    have hc0q := hδ 0 q hq hq1
    have hc1q := hδ 1 q hq hq1
    have hg := hsqrt_gt q hq3
    linarith
  · refine ⟨baseArch d L, baseArch_degree d L, fun i => ?_⟩
    fin_cases i
    · exact hc0.2.1.2.2.1
    · exact hc1.2.1.2.2.1
  · refine not_polynomialEuler_of_linear hq (hpowS 1 (c 0) q hq) fun h0 => ?_
    have hl := hlow 1 (c 0) hp1 q hq hq1 (hδ 0 q hq hq1)
    have hg := hsqrt_gt q hq3
    rw [h0, norm_zero] at hl
    linarith
  · refine not_polynomialEuler_of_linear hq (hpowS (-1) (c 1) q hq) fun h0 => ?_
    have hl := hlow (-1) (c 1) hm1 q hq hq1 (hδ 1 q hq hq1)
    have hg := hsqrt_gt q hq3
    rw [h0, norm_zero] at hl
    linarith

end Selberg.Boundary
