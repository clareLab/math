module

public import SelbergOrthogonality.TrivialTwist
public import SelbergOrthogonality.TwistContinuation
public import SelbergOrthogonality.Recovery.Bridge
public import SelbergDefinitions.Statement.Main

@[expose] public section

noncomputable section

open Filter Real MeasureTheory Set Finset
open scoped ComplexConjugate Topology

namespace Selberg.FixedPoint

def majK (t : ℝ) : ℝ := if t ≤ 1 then (1 : ℝ) else t ^ (-2 : ℝ)

theorem majK_int : IntegrableOn majK (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
  refine ⟨(integrableOn_const (C := (1:ℝ)) (by simp [Real.volume_Ioc])).congr_fun ?_
    measurableSet_Ioc, (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
      zero_lt_one).congr_fun ?_ measurableSet_Ioi⟩
  · exact fun t ht => by simp [majK, ht.2]
  · exact fun t ht => by simp [majK, not_le.mpr (mem_Ioi.mp ht)]

theorem strip_integrand_bound {f g : ℝ → ℂ} {k b C : ℝ}
    (hk : 0 < k) (h : ∀ t : ℝ, 0 < t → ‖f (1/t)‖ = t ^ k * ‖g t‖) (hb : 0 < b) (hc : 0 ≤ C)
    (hC : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * exp (-b * t))
    (hCg : ∀ t : ℝ, 1 ≤ t → ‖g t‖ ≤ C * exp (-b * t))
    (z : ℂ) (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) ^ (z-1) • f t‖ ≤ (C * exp ((k+1+|z.re|)^2 / b)) * majK t := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  have h₀ := abs_nonneg z.re
  have hl := (abs_le.mp (le_refl |z.re|)).1
  have hr := (abs_le.mp (le_refl |z.re|)).2
  by_cases hle : t ≤ 1
  · let u := 1/t
    have hu : 0 < u := one_div_pos.mpr ht
    have hu1 : 1 ≤ u := (one_le_div ht).mpr hle
    have he := h u hu
    rw [show 1/u = t by simp [u]] at he
    have hrp : t ^ (z.re - 1) = u ^ (1 - z.re) := by
      rw [show t = u⁻¹ by simp [u], inv_rpow hu.le, ← rpow_neg hu.le, neg_sub]
    rw [majK, ite_eq_left hle, mul_one, he, hrp, ← mul_assoc, ← rpow_add hu]
    calc
      _ ≤ u ^ (k + 1 + |z.re|) * (C * exp (-b * u)) :=
        mul_le_mul (rpow_le_rpow_of_exponent_le hu1 (by linarith)) (hCg u hu1)
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (rpow_exp_bound hu (by positivity) hb) hc
  · have h1 := (not_le.mp hle).le
    rw [majK, ite_eq_right hle]
    calc
      _ ≤ t ^ (k + 1 + |z.re| + (-2 : ℝ)) * (C * exp (-b * t)) :=
        mul_le_mul (rpow_le_rpow_of_exponent_le h1 (by linarith)) (hC t h1)
          (norm_nonneg _) (by positivity)
      _ = (C * (t ^ (k + 1 + |z.re|) * exp (-b * t))) * t ^ (-2 : ℝ) := by
        rw [rpow_add ht]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_exp_bound ht (by positivity) hb) hc) (by positivity)

theorem mellin_strips_of_pair {f g : ℝ → ℂ} {k : ℝ}
    (hk : 0 < k) (h : ∀ t : ℝ, 0 < t → ‖f (1/t)‖ = t ^ k * ‖g t‖) (hd : ExpDecay f)
    (hdg : ExpDecay g) : BoundedStrips (mellin f) := by
  obtain ⟨b₁, C₁, hb₁, hc₁, hC₁⟩ := hd
  obtain ⟨b₂, C₂, hb₂, hc₂, hC₂⟩ := hdg
  set b := min b₁ b₂
  set C := C₁ + C₂
  have hb : 0 < b := lt_min hb₁ hb₂
  have hc : 0 ≤ C := add_nonneg hc₁ hc₂
  have hC : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * exp (-b * t) := fun t ht =>
    (hC₁ t ht).trans (mul_le_mul (by linarith) (exp_le_exp.mpr (by
      nlinarith [min_le_left b₁ b₂])) (exp_pos _).le hc)
  have hCg : ∀ t : ℝ, 1 ≤ t → ‖g t‖ ≤ C * exp (-b * t) := fun t ht =>
    (hC₂ t ht).trans (mul_le_mul (by linarith) (exp_le_exp.mpr (by
      nlinarith [min_le_right b₁ b₂])) (exp_pos _).le hc)
  intro σ₁ σ₂
  set R := |σ₁| + |σ₂|
  refine ⟨(C * exp ((k + 1 + R) ^ 2 / b)) * ∫ t in Ioi (0 : ℝ), majK t, fun z h1 h2 => ?_⟩
  have hzR : |z.re| ≤ R := by
    rw [abs_le]
    constructor
    · have := neg_abs_le σ₁
      have := abs_nonneg σ₂
      linarith
    · have := le_abs_self σ₂
      have := abs_nonneg σ₁
      linarith
  have hE : exp ((k + 1 + |z.re|) ^ 2 / b) ≤ exp ((k + 1 + R) ^ 2 / b) := by
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hb.le
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc ‖mellin f z‖ ≤ ∫ t in Ioi (0:ℝ), (C * exp ((k + 1 + R) ^ 2 / b)) * majK t := by
        refine norm_integral_le_of_norm_le (majK_int.integrable.const_mul _)
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
        refine (strip_integrand_bound hk h hb hc hC hCg z t ht).trans ?_
        have hm0 : 0 ≤ majK t := by
          unfold majK
          split
          · norm_num
          · exact (rpow_pos_of_pos (mem_Ioi.mp ht) _).le
        apply mul_le_mul_of_nonneg_right _ hm0
        exact mul_le_mul_of_nonneg_left hE hc
    _ = _ := integral_const_mul _ _

theorem twistTheta_strips {f : ℝ → ℂ} {k : ℝ} (hk : 0 < k) {w : ℂ}
    (hw : ‖w‖ = 1) (hd : ExpDecay (fun t : ℝ => f (t^k))) (hs : TwistThetaSymmetry f w) :
    BoundedStrips (mellin f) := by
  let F (t : ℝ) := f (t ^ k)
  have hsym : ∀ t : ℝ, 0 < t → ‖F (1/t)‖ = t ^ k * ‖F t‖ := by
    intro t ht
    have hp := rpow_pos_of_pos ht k
    have h := hs (t ^ k)⁻¹ (inv_pos.mpr hp)
    change ‖f ((1/t) ^ k)‖ = t ^ k * ‖f (t ^ k)‖
    rw [one_div, inv_rpow ht.le, h, inv_inv, norm_mul, norm_mul, Complex.norm_conj, hw, one_mul,
      Complex.norm_real]
    rw [Real.norm_of_nonneg hp.le]
  have hm (s : ℂ) : mellin f s = (k : ℂ) * mellin F ((k : ℂ) * s) := by
    have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    change mellin f s = (k : ℂ) * mellin (fun t => f (t ^ k)) ((k : ℂ) * s)
    rw [mellin_comp_rpow, abs_of_pos hk, Complex.real_smul, Complex.ofReal_inv,
      mul_comm (k : ℂ) s, mul_div_cancel_right₀ _ hk', ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  have hB := mellin_strips_of_pair hk hsym hd hd
  intro σ₁ σ₂
  obtain ⟨C, hC⟩ := hB (k * σ₁) (k * σ₂)
  refine ⟨k * C, fun s h1 h2 => ?_⟩
  have hre : ((k : ℂ) * s).re = k * s.re := by simp
  rw [hm s, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply hC
  · rw [hre]; exact mul_le_mul_of_nonneg_left h1 hk.le
  · rw [hre]; exact mul_le_mul_of_nonneg_left h2 hk.le

theorem twistConductorScale_one (d : ℕ) : twistConductorScale d 1 = 1 := by
  simp [twistConductorScale]

theorem baseArch_factor (d L : ℕ) (s : ℂ) :
    (baseArch d L).factor s =
      (twistArchimedean d L (twistE d PrimChar.one) Nat.one_pos (baseArch d L).hr).factor s := by
  unfold Archimedean.factor
  congr 1
  · simp only [baseArch, twistArchimedean, twistConductorScale_one, one_mul]
  · change ∏ j : Fin (d % 2 + d / 2), _ = ∏ j : Fin (d / 2 + d % 2), _
    rw [Fin.prod_univ_add, Fin.prod_univ_add, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [baseArch, twistArchimedean, Fin.append_right, twistArchWeight, twistArchShift,
        Fin.val_castAdd, j.is_lt, dite_true, ite_true]
      congr 2
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [baseArch, twistArchimedean, Fin.append_left, twistArchWeight, twistArchShift,
        Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right _ _), dite_false, ite_false]

theorem baseArch_degree (d L : ℕ) : (baseArch d L).degree = d := by
  change 2 * (∑ j : Fin (d % 2 + d / 2),
    (Fin.append (fun _ : Fin (d % 2) => (1 / 2 : ℝ)) fun _ : Fin (d / 2) => 1) j) = d
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) + ((d % 2 : ℕ) : ℝ) = d := by
    exact_mod_cast (show 2 * (d / 2) + d % 2 = d by omega)
  linarith

theorem continuation_congr {a : Coeff} {A A' : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (hf : ∀ s, A.factor s = A'.factor s) (hr : A.root = A'.root) :
    Continuation a A' m g := by
  refine ⟨h.entire, h.order, h.series, fun s h1 h2 => ?_⟩
  rw [← hf, ← hf, ← hr]
  exact h.equation s h1 h2

theorem base_of_tests {a : Coeff} (ha : Ramanujan a) {d : ℕ} (hd : 2 ≤ d) (L : ℕ)
    (htest : ∀ y > 0, ∀ phase : ℂ, phase = 1 ∨ phase = Complex.I →
      (∑' n : ℕ, a n * twistThetaTest (twistGammaProfile d L (twistE d PrimChar.one)) 1 y
        (twistRoot d L PrimChar.one) phase n).re = 0) :
    (∃ g, Continuation a (baseArch d L) 0 g) ∧
      ∃ Λ, TwistCompletion d L PrimChar.one a Λ ∧ FiniteOrder Λ ∧ BoundedStrips Λ := by
  set e := twistE d PrimChar.one with he
  have hw : ‖twistRoot d L PrimChar.one‖ = 1 := (baseArch d L).hr
  have hk : 0 < (d:ℝ) / 2 := div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  obtain ⟨hP, b, C, hb, hC, hg⟩ := twistGammaProfile_decay hd L e
  obtain ⟨hF, hdec, hsum⟩ := twistTheta_data ha hP one_pos hk hb hC hg
  have hsym := twistTheta_symmetry_of_tests hsum htest
  obtain ⟨hdiff, hgrowth, heq⟩ := twistTheta_mellin hk hw hF hdec hsym
  have hstrip := twistTheta_strips hk hw hdec hsym
  have hser : ∀ s : ℂ, 1 < s.re → HasSum (fun n => LSeries.term a s n *
      ((((1 : ℝ) : ℝ) : ℂ) ^ s * twistGamma d L e s))
      (mellin (twistTheta a (twistGammaProfile d L e) 1) s) :=
    fun s hs => twistTheta_hasSum_mellin ha hd L e one_pos hs
  have hser' : ∀ s : ℂ, 1 < s.re → HasSum (fun n => LSeries.term a s n *
      ((twistGammaConstant d L e : ℂ) *
        (twistArchimedean d L e Nat.one_pos (baseArch d L).hr).factor s))
      (mellin (twistTheta a (twistGammaProfile d L e) 1) s) := by
    intro s hs
    have h1 := hser s hs
    rw [← twistConductorScale_one d, twistGamma_factor d L e Nat.one_pos (baseArch d L).hr s]
      at h1
    rwa [twistConductorScale_one d] at h1
  have hc := twistFinitePart_continuation (twistGammaConstant_pos d L e) hdiff hgrowth hser' heq
  refine ⟨⟨_, continuation_congr hc (fun s => (baseArch_factor d L s).symm) rfl⟩,
    mellin (twistTheta a (twistGammaProfile d L e) 1),
    ⟨hdiff, fun s hs => ?_, heq⟩, hgrowth.finiteOrder, hstrip⟩
  · have h1 := (hser s hs).tsum_eq
    rw [tsum_mul_right] at h1
    rw [← h1, twist_trivial, twistGammaFactor_eq, ← he]
    change _ = ((1 : ℕ) : ℂ) ^ ((d : ℂ) * s / 2) * _ * LSeries a s
    rw [Nat.cast_one, Complex.one_cpow, one_mul, Complex.ofReal_one, Complex.one_cpow, one_mul,
      LSeries, mul_comm]

end Selberg.FixedPoint
