-- Changed for B0111: ported to Lean v4.36.0 and Mathlib fc4f59e5.
module

public import SelbergOrthogonality.Prescription.Polar
public import SelbergOrthogonality.Prescription.TwistRoots
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped ComplexConjugate PowerSeries

namespace Selberg.Prescription

theorem rescale_coe (e : ℂ) (P : ℂ[X]) :
    PowerSeries.rescale e (P : ℂ⟦X⟧) = ((P.comp (C e * X) : ℂ[X]) : ℂ⟦X⟧) := by
  have h : (PowerSeries.rescale e).comp (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) =
      (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.compRingHom (C e * X)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, Polynomial.coe_compRingHom_apply, C_comp]
      ext n
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with h <;> simp [h]
    · simp [PowerSeries.rescale_X]
  exact RingHom.congr_fun h P

theorem constantCoeff_coe_unit {P : ℂ[X]} (hP : UnitPoly P) :
    PowerSeries.constantCoeff (P : ℂ⟦X⟧) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hP.coeff_zero]

theorem coeff_one_mul_inv {f g : ℂ⟦X⟧} (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.coeff 1 (f * g⁻¹) = PowerSeries.coeff 1 f - PowerSeries.coeff 1 g := by
  have hgi : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by rw [hg]; exact one_ne_zero)
  have h0 : PowerSeries.constantCoeff g⁻¹ = 1 := by
    have := congrArg PowerSeries.constantCoeff hgi
    rwa [map_mul, hg, one_mul, map_one] at this
  have hA : antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h1 := congrArg (PowerSeries.coeff 1) hgi
  rw [PowerSeries.coeff_mul, hA, sum_pair (by decide)] at h1
  rw [PowerSeries.coeff_mul, hA, sum_pair (by decide)]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, hg, h0, PowerSeries.coeff_one,
    one_ne_zero, ite_false] at h1 ⊢
  linear_combination h1

theorem unit_cast (ε : ℤˣ) : ((ε : ℤ) : ℂ) = 1 ∨ ((ε : ℤ) : ℂ) = -1 := by
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

theorem norm_of_sign {e : ℂ} (he : e = 1 ∨ e = -1) : ‖e‖ = 1 := by
  rcases he with rfl | rfl <;> simp

theorem sign_pow {e : ℂ} (he : e = 1 ∨ e = -1) (d : ℕ) : e ^ d = 1 ∨ e ^ d = -1 := by
  rcases he with rfl | rfl
  · left; simp
  · rcases neg_one_pow_eq_or ℂ d with h | h <;> simp [h]

def localPoly (d : ℕ) (z e w : ℂ) : ℂ[X] :=
  if 3 / 4 ≤ ‖z‖ then polarPoly d w else twistPoly d (e ^ d) w

def Fits (d : ℕ) (z w : ℂ) : Prop :=
  (3 / 4 ≤ ‖z‖ → 1 / 2 ≤ ‖w‖ ∧ ‖w‖ < d) ∧ (‖z‖ < 3 / 4 → ‖w‖ < 1)

theorem localPoly_factor {d : ℕ} (hd : 3 ≤ d) {z e w : ℂ} (he : e = 1 ∨ e = -1)
    (h : Fits d z w) :
    ∃ α : Fin d → ℂ, Function.Injective α ∧ (∀ j, ‖α j‖ = 1) ∧
      localPoly d z e w = ∏ j, (1 - C (α j) * X) := by
  unfold localPoly
  split_ifs with hz
  · obtain ⟨h1, h2⟩ := h.1 hz
    have hw : w ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
    obtain ⟨α, hinj, hn, -, hf⟩ := polarPoly_factor (by omega) hw h2
    exact ⟨α, hinj, hn, hf⟩
  · have hw := h.2 (lt_of_not_ge hz)
    obtain ⟨α, hf, -, hn, hinj, -⟩ := twistPoly_roots hd (sign_pow he d)
    exact ⟨fun j => α j w, hinj w hw, fun j => hn j w, hf w hw⟩

theorem localPoly_data {d : ℕ} (hd : 3 ≤ d) {z e w : ℂ} (he : e = 1 ∨ e = -1)
    (h : Fits d z w) :
    UnitPoly (localPoly d z e w) ∧ (localPoly d z e w).natDegree = d ∧
      (localPoly d z e w).coeff 1 = -w := by
  obtain ⟨α, hinj, hn, hf⟩ := localPoly_factor hd he h
  obtain ⟨h1, h2, -, -, h5⟩ := prodLinear_data α hinj hn rfl
  simp only [Fintype.card_fin] at h1
  refine ⟨by rw [hf]; exact ⟨h2, h5⟩, by rw [hf]; exact h1, ?_⟩
  unfold localPoly
  split_ifs with hz
  · obtain ⟨h1, h2⟩ := h.1 hz
    have hw : w ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
    exact (polarPoly_data (by omega) hw h2).2.2.1
  · exact twistPoly_coeff_one hd _ _

theorem twistPoly_coeff_sub {d : ℕ} (hd : 3 ≤ d) (ε w w' : ℂ) (k : ℕ) :
    (twistPoly d ε w).coeff k - (twistPoly d ε w').coeff k =
      -(if k = 1 then w - w' else 0) - (if k = d - 1 then ε * (conj w - conj w') else 0) := by
  rw [twistPoly_coeff hd, twistPoly_coeff hd]
  split_ifs <;> ring

theorem one_le_polarLip {d : ℕ} (hd : 1 ≤ d) : 1 ≤ polarLip d := by
  unfold polarLip
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (1 : ℝ) ≤ (2 * (d + 1)) ^ d := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ d * (2 * (d + 1)) ^ d := by nlinarith
  linarith

theorem localPoly_lipschitz {d : ℕ} (hd : 3 ≤ d) {z e w w' : ℂ} (he : e = 1 ∨ e = -1)
    (h : Fits d z w) (h' : Fits d z w') (k : ℕ) :
    ‖(localPoly d z e w).coeff k - (localPoly d z e w').coeff k‖ ≤ polarLip d * ‖w - w'‖ := by
  unfold localPoly
  split_ifs with hz
  · obtain ⟨h1, h2⟩ := h.1 hz
    obtain ⟨h1', h2'⟩ := h'.1 hz
    exact polarPoly_lipschitz (by omega) h1 h2 h1' h2' k
  · have hL := one_le_polarLip (d := d) (by omega)
    have hn : ‖e ^ d‖ = 1 := norm_of_sign (sign_pow he d)
    have hb : ‖(twistPoly d (e ^ d) w).coeff k - (twistPoly d (e ^ d) w').coeff k‖ ≤
        ‖w - w'‖ := by
      rw [twistPoly_coeff_sub hd]
      by_cases h1 : k = 1
      · rw [ite_eq_left h1, ite_eq_right (by omega), sub_zero, norm_neg]
      · rw [ite_eq_right h1, neg_zero, zero_sub, norm_neg]
        split_ifs
        · rw [norm_mul, hn, one_mul, ← map_sub, Complex.norm_conj]
        · rw [norm_zero]; exact norm_nonneg _
    exact hb.trans (le_mul_of_one_le_left (norm_nonneg _) hL)

theorem localPoly_sign {d : ℕ} (hd : 1 ≤ d) (z : ℂ) {e : ℂ} (he : e = 1 ∨ e = -1) :
    (localPoly d z 1 z).comp (C e * X) = localPoly d z e (e * z) := by
  unfold localPoly
  split_ifs
  · exact polarPoly_sign z he
  · rw [twistPoly_sign hd _ _ he, one_pow, one_mul]

theorem localPoly_conj {d : ℕ} (hd : 3 ≤ d) {z e w : ℂ} (he : e = 1 ∨ e = -1)
    (h : Fits d z w) :
    (localPoly d z e w).map (starRingEnd ℂ) = localPoly d z e (conj w) := by
  unfold localPoly
  split_ifs with hz
  · exact polarPoly_conj (by omega) (h.1 hz).2
  · have hc : conj (e ^ d) = e ^ d := by
      rcases sign_pow he d with h | h <;> rw [h] <;> simp
    rw [twistPoly_conj, hc]

theorem fits_perturb {d : ℕ} {z e c : ℂ} {r : ℝ} (he : ‖e‖ = 1) (hc : ‖c‖ ≤ r)
    (hr : r ≤ 1 / 4) (hz : 3 / 4 ≤ ‖z‖ → ‖z‖ + r < d) : Fits d z (e * z + c) := by
  have h1 : ‖e * z‖ = ‖z‖ := by rw [norm_mul, he, one_mul]
  have hup : ‖e * z + c‖ ≤ ‖z‖ + r := (norm_add_le _ _).trans (by rw [h1]; linarith)
  have hlow : ‖z‖ - r ≤ ‖e * z + c‖ := by
    have := norm_sub_norm_le (e * z) (-c)
    rw [norm_neg, sub_neg_eq_add, h1] at this
    linarith
  constructor
  · intro hz'
    exact ⟨by linarith, lt_of_le_of_lt hup (hz hz')⟩
  · intro hz'
    linarith

theorem log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_three

theorem one_lt_log {p : ℕ} (hp : 3 ≤ p) : 1 < Real.log p :=
  lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hp))

theorem four_lt_log {p : ℕ} (hp : 81 ≤ p) : 4 < Real.log p := by
  have h : Real.log 81 = 4 * Real.log 3 := by
    rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h1 := log_three_gt_one
  have h2 : Real.log 81 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  linarith

def presPoint (t : ℕ → ℂ) (w : ℂ) (p : ℕ) : ℂ :=
  if p = 2 then w else t p * ((1 - 1 / Real.log p : ℝ) : ℂ)

theorem presPoint_bound {d : ℕ} (hd : 2 ≤ d) {t : ℕ → ℂ} (w : ℂ) {p : ℕ} (hp : 3 ≤ p)
    (ht : ‖t p‖ ≤ d) : ‖presPoint t w p‖ + 1 / Real.log p < d := by
  have hlog := one_lt_log hp
  have hpos : 0 < Real.log p := by linarith
  have hq : 0 < 1 - 1 / Real.log p := by rw [sub_pos, div_lt_one hpos]; exact hlog
  rw [presPoint, ite_eq_right (by omega), norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hi : 0 < 1 / Real.log p := by positivity
  have h1 := mul_le_mul_of_nonneg_right ht hq.le
  have h2 : 0 < ((d : ℝ) - 1) * (1 / Real.log p) := mul_pos (by linarith) hi
  nlinarith

def PointsOK (d : ℕ) (z : ℕ → ℂ) : Prop :=
  ∀ p, p.Prime → 3 / 4 ≤ ‖z p‖ → ‖z p‖ < d ∧ (81 ≤ p → ‖z p‖ + 1 / Real.log p < d)

theorem presPoint_ok {d : ℕ} (hd : 2 ≤ d) {t : ℕ → ℂ} (ht : ∀ p, p.Prime → ‖t p‖ ≤ d)
    {w : ℂ} (hw : ‖w‖ < 1) : PointsOK d (presPoint t w) := by
  intro p hp _
  by_cases h2 : p = 2
  · have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [presPoint, ite_eq_left h2]
    exact ⟨by linarith, fun h => by omega⟩
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hb := presPoint_bound hd w h3 (ht p hp)
    have hi : 0 < 1 / Real.log p := by have := one_lt_log h3; positivity
    exact ⟨by linarith, fun _ => hb⟩

theorem point_fits {d : ℕ} {z : ℕ → ℂ} (hz : PointsOK d z) {p : ℕ} (hp : p.Prime) {e : ℂ}
    (he : ‖e‖ = 1) : Fits d (z p) (e * z p) := by
  have := fits_perturb (c := 0) (r := 0) he (by simp) (by norm_num)
    (fun h => by simpa using (hz p hp h).1)
  simpa using this

theorem point_fits_adm {d : ℕ} {z : ℕ → ℂ} (hz : PointsOK d z) {p : ℕ} (hp : p.Prime)
    (hL : 81 ≤ p) {e : ℂ} (he : ‖e‖ = 1) {c : ℂ} (hc : Admissible p c) :
    Fits d (z p) (e * z p + c) := by
  have h4 := four_lt_log hL
  have hr : 1 / Real.log p ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4.le
  exact fits_perturb he hc hr (fun h => (hz p hp h).2 hL)

def pointData (d : ℕ) (z : ℕ → ℂ) : LocalData where
  A0 p := (localPoly d (z p) 1 (z p) : ℂ⟦X⟧)
  Q ε p c := (localPoly d (z p) ((ε : ℤ) : ℂ) (((ε : ℤ) : ℂ) * z p + c) : ℂ⟦X⟧)

def presC (d : ℕ) : ℝ := 2 ^ (3 * d + 3) * (polarLip d + 1) + 2 ^ d + d + 1

theorem presC_ge {d : ℕ} :
    1 ≤ presC d ∧ (2 : ℝ) ^ d ≤ presC d ∧ (d : ℝ) ≤ presC d ∧
      (2 : ℝ) ^ (3 * d + 3) * (polarLip d + 1) ≤ presC d := by
  have h0 : 0 ≤ polarLip d := by unfold polarLip; positivity
  have h1 : (0 : ℝ) ≤ 2 ^ (3 * d + 3) * (polarLip d + 1) := by positivity
  have h2 : (0 : ℝ) ≤ 2 ^ d := by positivity
  have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold presC
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem eta0_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ eta0 d := by
  unfold eta0 tau
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 ≤ (d : ℝ) - 1 := by linarith
  apply div_nonneg _ (by norm_num)
  apply div_nonneg zero_le_one
  exact mul_nonneg (by positivity) h2

theorem one_le_growth {d : ℕ} (hd : 1 ≤ d) {C₀ : ℝ} (hC : 0 ≤ C₀) {p : ℕ} (hp : 1 ≤ p)
    (l : ℕ) :
    1 ≤ (1 + (l : ℝ)) ^ C₀ * min ((1 + Real.log p) ^ (C₀ * l)) ((p : ℝ) ^ (eta0 d * l)) := by
  have hl : (1 : ℝ) ≤ 1 + l := by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : (1 : ℝ) ≤ 1 + Real.log p := by have := Real.log_nonneg hp'; linarith
  have h1 := Real.one_le_rpow hl hC
  have h2 := Real.one_le_rpow hlog (mul_nonneg hC (Nat.cast_nonneg l))
  have h3 := Real.one_le_rpow hp' (mul_nonneg (eta0_nonneg hd) (Nat.cast_nonneg l))
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ _ := mul_le_mul h1 (le_min h2 h3) zero_le_one (by linarith)

theorem coeffBound_of_le {d : ℕ} (hd : 1 ≤ d) {C₀ B : ℝ} (hB : B ≤ C₀) (hC : 0 ≤ C₀) {p : ℕ}
    (hp : 1 ≤ p) {f : ℂ⟦X⟧} (hf : ∀ l, ‖PowerSeries.coeff l f‖ ≤ B) : CoeffBound d C₀ p f := by
  intro l _
  have hg := one_le_growth hd hC hp l
  calc ‖PowerSeries.coeff l f‖ ≤ C₀ * 1 := by rw [mul_one]; exact (hf l).trans hB
    _ ≤ C₀ * ((1 + (l : ℝ)) ^ C₀ *
        min ((1 + Real.log p) ^ (C₀ * l)) ((p : ℝ) ^ (eta0 d * l))) :=
      mul_le_mul_of_nonneg_left hg hC
    _ = C₀ * (1 + (l : ℝ)) ^ C₀ *
        min ((1 + Real.log p) ^ (C₀ * l)) ((p : ℝ) ^ (eta0 d * l)) := by ring

theorem coeffBound_unit {d : ℕ} (hd : 1 ≤ d) {p : ℕ} (hp : 1 ≤ p) {U : ℂ[X]} (hU : UnitPoly U)
    (hdeg : U.natDegree = d) : CoeffBound d (presC d) p (U : ℂ⟦X⟧) := by
  obtain ⟨h1, h2, -, -⟩ := presC_ge (d := d)
  apply coeffBound_of_le hd h2 (by linarith) hp
  intro l
  rw [Polynomial.coeff_coe, ← hdeg]
  exact hU.coeff_le_two_pow l

theorem coeffBound_log_unit {d : ℕ} (hd : 1 ≤ d) {p : ℕ} (hp : 1 ≤ p) {U : ℂ[X]}
    (hU : UnitPoly U) (hdeg : U.natDegree = d) :
    CoeffBound d (presC d) p (logSeries (U : ℂ⟦X⟧)) := by
  obtain ⟨h1, -, h3, -⟩ := presC_ge (d := d)
  rw [logSeries_eq_logOf (constantCoeff_coe_unit hU)]
  apply coeffBound_of_le hd h3 (by linarith) hp
  intro l
  have := hU.logOf_bound l
  rwa [hdeg] at this

theorem inverseBound_unit {d : ℕ} (hd : 1 ≤ d) {p : ℕ} (hp : 1 ≤ p) {U : ℂ[X]}
    (hU : UnitPoly U) (hdeg : U.natDegree = d) :
    InverseBound (presC d) p ((U : ℂ⟦X⟧)⁻¹) := by
  obtain ⟨h1, -, h3, -⟩ := presC_ge (d := d)
  intro l _
  have hi := hU.inverse_bound l
  rw [hdeg] at hi
  have hm : (d.multichoose l : ℝ) ≤ (1 + (l : ℝ)) ^ d := by
    rw [Nat.multichoose_eq]
    have e : d + l - 1 = l + (d - 1) := by omega
    rw [e, Nat.choose_symm_add]
    have h := Nat.choose_add_le_add_one_pow l (d - 1)
    calc ((l + (d - 1)).choose (d - 1) : ℝ) ≤ (((l + 1) ^ (d - 1) : ℕ) : ℝ) := by
          exact_mod_cast h
      _ ≤ (((l + 1) ^ d : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      _ = (1 + (l : ℝ)) ^ d := by push_cast; ring
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : (1 : ℝ) ≤ 1 + Real.log p := by have := Real.log_nonneg hp'; linarith
  have hl : (1 : ℝ) ≤ 1 + l := by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith
  have hb : (1 : ℝ) ≤ (1 + l) * (1 + Real.log p) := by nlinarith
  have hp1 : (1 + (l : ℝ)) ^ d ≤ ((1 + l) * (1 + Real.log p)) ^ presC d := by
    calc (1 + (l : ℝ)) ^ d ≤ ((1 + l) * (1 + Real.log p)) ^ d :=
          pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hlog) d
      _ = ((1 + l) * (1 + Real.log p)) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb h3
  calc ‖PowerSeries.coeff l ((U : ℂ⟦X⟧)⁻¹)‖ ≤ (d.multichoose l : ℝ) := hi
    _ ≤ (1 + l) ^ d := hm
    _ ≤ 1 * ((1 + l) * (1 + Real.log p)) ^ presC d := by rw [one_mul]; exact hp1
    _ ≤ presC d * ((1 + l) * (1 + Real.log p)) ^ presC d :=
      mul_le_mul_of_nonneg_right h1 (by positivity)

theorem lipschitz_of_unitPoly {d : ℕ} {A Q Q' : ℂ[X]} (hA : UnitPoly A) (hAd : A.natDegree = d)
    (hQ : UnitPoly Q) (hQd : Q.natDegree = d) (hQ' : UnitPoly Q') (hQd' : Q'.natDegree = d)
    {K : ℝ} (hK : ∀ j, ‖Q'.coeff j - Q.coeff j‖ ≤ K) {l : ℕ} (hl : 1 ≤ l) :
    ‖PowerSeries.coeff l ((A : ℂ⟦X⟧) * (Q : ℂ⟦X⟧)⁻¹) -
        PowerSeries.coeff l ((A : ℂ⟦X⟧) * (Q' : ℂ⟦X⟧)⁻¹)‖ ≤
      ((2 : ℝ) ^ (3 * d + 3)) ^ l * K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hdiff := norm_inv_sub_le hQ hQ' hK
  rw [← map_sub, ← mul_sub, PowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g := fun _ => (2 : ℝ) ^ d * (K * 2 ^ (2 * d + 1 + l))) fun x hx => ?_).trans ?_)
  · have hx' := mem_antidiagonal.mp hx
    rw [norm_mul, Polynomial.coeff_coe, map_sub]
    have hA2 := hA.coeff_le_two_pow x.1
    rw [hAd] at hA2
    apply mul_le_mul hA2 _ (norm_nonneg _) (by positivity)
    refine (hdiff x.2).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rw [hQd, hQd', Nat.multichoose_eq]
    calc (((d + d + 1 + x.2 - 1).choose x.2 : ℕ) : ℝ) ≤ ((2 ^ (d + d + 1 + x.2 - 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ (2 * d + 1 + l) := by
          push_cast
          exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    have h1 : (l : ℝ) + 1 ≤ 2 ^ l := by exact_mod_cast @Nat.lt_two_pow_self l
    have h2 : (2 : ℝ) ^ l * (2 ^ d * 2 ^ (2 * d + 1 + l)) ≤ ((2 : ℝ) ^ (3 * d + 3)) ^ l := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have h3 : (0 : ℝ) ≤ 2 ^ d * 2 ^ (2 * d + 1 + l) := by positivity
    push_cast
    calc ((l : ℝ) + 1) * (2 ^ d * (K * 2 ^ (2 * d + 1 + l))) =
          (((l : ℝ) + 1) * (2 ^ d * 2 ^ (2 * d + 1 + l))) * K := by ring
      _ ≤ ((2 : ℝ) ^ l * (2 ^ d * 2 ^ (2 * d + 1 + l))) * K := by gcongr
      _ ≤ ((2 : ℝ) ^ (3 * d + 3)) ^ l * K := by gcongr

theorem lip_const {d : ℕ} {p : ℕ} (hp : 1 ≤ p) {l : ℕ} (hl : 1 ≤ l) :
    ((2 : ℝ) ^ (3 * d + 3)) ^ l * polarLip d ≤ (presC d * (1 + Real.log p) ^ presC d) ^ l := by
  obtain ⟨h1, -, -, hC⟩ := presC_ge (d := d)
  have hy : 0 ≤ polarLip d := by unfold polarLip; positivity
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : (1 : ℝ) ≤ 1 + Real.log p := by have := Real.log_nonneg hp'; linarith
  have hr : 1 ≤ (1 + Real.log p) ^ presC d := Real.one_le_rpow hlog (by linarith)
  calc ((2 : ℝ) ^ (3 * d + 3)) ^ l * polarLip d ≤
        ((2 : ℝ) ^ (3 * d + 3)) ^ l * (polarLip d + 1) ^ l := by
        gcongr
        calc polarLip d ≤ polarLip d + 1 := by linarith
          _ ≤ (polarLip d + 1) ^ l := le_self_pow₀ (by linarith) (by omega)
    _ = (2 ^ (3 * d + 3) * (polarLip d + 1)) ^ l := by rw [mul_pow]
    _ ≤ (presC d * (1 + Real.log p) ^ presC d) ^ l := by
        refine pow_le_pow_left₀ (by positivity) ?_ l
        calc (2 : ℝ) ^ (3 * d + 3) * (polarLip d + 1) ≤ presC d := hC
          _ = presC d * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hr (by linarith)

theorem pointData_isLocal {d : ℕ} (hd : 5 ≤ d) {z : ℕ → ℂ} (hz : PointsOK d z) :
    IsLocalData d (pointData d z) (presC d) 81 := by
  have hd3 : 3 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hsA : ∀ (ε : ℤˣ) p, signed ε ((pointData d z).A0 p) =
      (localPoly d (z p) ((ε : ℤ) : ℂ) (((ε : ℤ) : ℂ) * z p) : ℂ⟦X⟧) := by
    intro ε p
    simp only [pointData, signed]
    rw [rescale_coe, localPoly_sign hd1 _ (unit_cast ε)]
  have fS : ∀ p, p.Prime → ∀ e : ℂ, ‖e‖ = 1 → Fits d (z p) (e * z p) :=
    fun p hp e he => point_fits hz hp he
  have fA : ∀ p, p.Prime → Fits d (z p) (z p) := by
    intro p hp
    simpa using fS p hp 1 (by simp)
  have fQ : ∀ p, p.Prime → 81 ≤ p → ∀ e : ℂ, ‖e‖ = 1 → ∀ c, Admissible p c →
      Fits d (z p) (e * z p + c) :=
    fun p hp hL e he c hc => point_fits_adm hz hp hL he hc
  have hu : ∀ ε : ℤˣ, ‖((ε : ℤ) : ℂ)‖ = 1 := fun ε => norm_of_sign (unit_cast ε)
  have hp1 : ∀ p : ℕ, p.Prime → 1 ≤ p := fun p hp => hp.one_lt.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact constantCoeff_coe_unit (localPoly_data hd3 (Or.inl rfl) (fA p hp)).1
  · intro ε p c hp hL hc
    exact constantCoeff_coe_unit (localPoly_data hd3 (unit_cast ε) (fQ p hp hL _ (hu ε) c hc)).1
  · intro ε p hp hL
    rw [hsA]
    simp [pointData]
  · intro ε p hp
    rw [hsA]
    obtain ⟨hU, hdeg, -⟩ := localPoly_data hd3 (Or.inl rfl) (fA p hp)
    obtain ⟨hV, hdegV, -⟩ := localPoly_data hd3 (unit_cast ε) (fS p hp _ (hu ε))
    exact ⟨coeffBound_unit hd1 (hp1 p hp) hU hdeg, coeffBound_unit hd1 (hp1 p hp) hV hdegV,
      coeffBound_log_unit hd1 (hp1 p hp) hV hdegV, inverseBound_unit hd1 (hp1 p hp) hU hdeg,
      inverseBound_unit hd1 (hp1 p hp) hV hdegV⟩
  · intro ε p c hp hL hc
    obtain ⟨hV, hdegV, -⟩ := localPoly_data hd3 (unit_cast ε) (fQ p hp hL _ (hu ε) c hc)
    exact ⟨coeffBound_unit hd1 (hp1 p hp) hV hdegV, coeffBound_log_unit hd1 (hp1 p hp) hV hdegV,
      inverseBound_unit hd1 (hp1 p hp) hV hdegV⟩
  · intro ε p c hp hL hc
    rw [hsA]
    obtain ⟨hU, -, hU1⟩ := localPoly_data hd3 (unit_cast ε) (fS p hp _ (hu ε))
    obtain ⟨hV, -, hV1⟩ := localPoly_data hd3 (unit_cast ε) (fQ p hp hL _ (hu ε) c hc)
    change PowerSeries.coeff 1 ((localPoly d (z p) ((ε : ℤ) : ℂ)
      (((ε : ℤ) : ℂ) * z p) : ℂ⟦X⟧) * ((localPoly d (z p) ((ε : ℤ) : ℂ)
      (((ε : ℤ) : ℂ) * z p + c) : ℂ⟦X⟧))⁻¹) = c
    rw [coeff_one_mul_inv (constantCoeff_coe_unit hU) (constantCoeff_coe_unit hV),
      Polynomial.coeff_coe, Polynomial.coeff_coe, hU1, hV1]
    ring
  · intro ε p c c' hp hL hc hc' l hl
    rw [hsA]
    have hf := fQ p hp hL _ (hu ε) c hc
    have hf' := fQ p hp hL _ (hu ε) c' hc'
    obtain ⟨hU, hdU, -⟩ := localPoly_data hd3 (unit_cast ε) (fS p hp _ (hu ε))
    obtain ⟨hV, hdV, -⟩ := localPoly_data hd3 (unit_cast ε) hf
    obtain ⟨hV', hdV', -⟩ := localPoly_data hd3 (unit_cast ε) hf'
    have hK : ∀ j, ‖(localPoly d (z p) ((ε : ℤ) : ℂ)
        (((ε : ℤ) : ℂ) * z p + c')).coeff j -
        (localPoly d (z p) ((ε : ℤ) : ℂ)
        (((ε : ℤ) : ℂ) * z p + c)).coeff j‖ ≤ polarLip d * ‖c - c'‖ := by
      intro j
      have := localPoly_lipschitz hd3 (unit_cast ε) hf' hf j
      rw [add_sub_add_left_eq_sub, norm_sub_rev c' c] at this
      exact this
    have h := lipschitz_of_unitPoly hU hdU hV hdV hV' hdV' hK (by omega : 1 ≤ l)
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lip_const (hp1 p hp) (by omega)) (norm_nonneg _)

theorem conj_presPoint {t : ℕ → ℂ} {p : ℕ} (ht : (t p).im = 0) {w : ℂ} (hw : w.im = 0) :
    conj (presPoint t w p) = presPoint t w p := by
  unfold presPoint
  split_ifs
  · exact Complex.conj_eq_iff_im.mpr hw
  · rw [map_mul, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr ht]

theorem im_coeff_of_conj {d : ℕ} (hd : 3 ≤ d) {z e w : ℂ} (he : e = 1 ∨ e = -1)
    (h : Fits d z w) (hw : conj w = w) (n : ℕ) : ((localPoly d z e w).coeff n).im = 0 := by
  have h1 := congrArg (fun P : ℂ[X] => P.coeff n) (localPoly_conj hd he h)
  simp only [Polynomial.coeff_map, hw] at h1
  exact Complex.conj_eq_iff_im.mp h1

theorem pointData_real {d : ℕ} (hd : 5 ≤ d) {z : ℕ → ℂ} (hzo : PointsOK d z)
    (hz : ∀ p, p.Prime → conj (z p) = z p) : RealData (pointData d z) 81 := by
  have hd3 : 3 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hce : ∀ ε : ℤˣ, conj ((ε : ℤ) : ℂ) = ((ε : ℤ) : ℂ) := fun ε => by
    rcases unit_cast ε with h | h <;> rw [h] <;> simp
  have hu : ∀ ε : ℤˣ, ‖((ε : ℤ) : ℂ)‖ = 1 := fun ε => norm_of_sign (unit_cast ε)
  have fS : ∀ p, p.Prime → ∀ e : ℂ, ‖e‖ = 1 → Fits d (z p) (e * z p) :=
    fun p hp e he => point_fits hzo hp he
  refine ⟨?_, ?_, ?_⟩
  · intro p n hp
    simp only [pointData, Polynomial.coeff_coe]
    have hf : Fits d (z p) (z p) := by simpa using fS p hp 1 (by simp)
    exact im_coeff_of_conj hd3 (Or.inl rfl) hf (hz p hp) n
  · intro ε p n hp
    simp only [pointData, signed]
    rw [rescale_coe, localPoly_sign hd1 _ (unit_cast ε), Polynomial.coeff_coe]
    exact im_coeff_of_conj hd3 (unit_cast ε) (fS p hp _ (hu ε))
      (by rw [map_mul, hce, hz p hp]) n
  · intro ε p c n hp hL hc
    simp only [pointData, Polynomial.coeff_coe]
    have hf := point_fits_adm hzo hp hL (hu ε) hc
    have h1 := congrArg (fun P : ℂ[X] => P.coeff n) (localPoly_conj hd3 (unit_cast ε) hf)
    simp only [Polynomial.coeff_map] at h1
    rw [map_add, map_mul, hce, hz p hp] at h1
    exact h1.symm

end Selberg.Prescription
