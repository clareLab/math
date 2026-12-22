module

public import B0049.OneDim.Sector

@[expose] public section

namespace B0049

open MeasureTheory Real Set Filter Topology

theorem tail_pos (y : ℝ) : 0 < tail y := by
  rw [tail, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ phi_nonneg)
    integrable_phi.integrableOn]
  have : Function.support phi = univ := by
    ext t
    simp [(phi_pos t).ne']
  rw [this, univ_inter]
  simp

noncomputable def truncMean (l : ℝ) : ℝ := l + phi l / tail (-l)

theorem continuous_truncMean : Continuous truncMean :=
  continuous_id.add (continuous_phi.div (continuous_tail.comp continuous_neg)
    fun _ ↦ (tail_pos _).ne')

theorem integral_Ioi_shift_phi (l : ℝ) : ∫ s in Ioi 0, phi (s - l) = tail (-l) := by
  have h := setIntegral_Ioi_comp_add phi 0 (-l)
  rw [zero_add] at h
  simp only [← sub_eq_add_neg] at h
  rw [h, tail]

theorem integral_Ioi_mul_shift_phi (l : ℝ) :
    ∫ s in Ioi 0, s * phi (s - l) = tail (-l) * truncMean l := by
  have h := setIntegral_Ioi_comp_add (fun u ↦ (u + l) * phi u) 0 (-l)
  rw [zero_add] at h
  simp only [← sub_eq_add_neg] at h
  have e : (fun s ↦ (s - l + l) * phi (s - l)) = fun s ↦ s * phi (s - l) := by
    ext s
    ring_nf
  rw [e] at h
  rw [h]
  have i0 : IntegrableOn phi (Ioi (-l)) := integrable_phi.integrableOn
  have i1 : IntegrableOn (fun u ↦ u * phi u) (Ioi (-l)) :=
    ((integrable_pow_mul_phi 1).congr (ae_of_all _ fun u ↦ by simp)).integrableOn
  have hi : ∫ u in Ioi (-l), (u + l) * phi u = (∫ u in Ioi (-l), u * phi u) + l * tail (-l) := by
    rw [tail, ← integral_const_mul, ← integral_add i1 (i0.const_mul l)]
    congr 1
    ext u
    ring
  rw [hi, integral_Ioi_mul_phi, phi_neg, truncMean]
  have := (tail_pos (-l)).ne'
  field_simp
  ring

theorem integral_Ioi_sq_shift_phi (l : ℝ) :
    ∫ s in Ioi 0, s ^ 2 * phi (s - l) = tail (-l) * (1 + l * truncMean l) := by
  have h := setIntegral_Ioi_comp_add (fun u ↦ (u + l) ^ 2 * phi u) 0 (-l)
  rw [zero_add] at h
  simp only [← sub_eq_add_neg] at h
  have e : (fun s ↦ (s - l + l) ^ 2 * phi (s - l)) = fun s ↦ s ^ 2 * phi (s - l) := by
    ext s
    ring_nf
  rw [e] at h
  rw [h]
  have i0 : IntegrableOn phi (Ioi (-l)) := integrable_phi.integrableOn
  have i1 : IntegrableOn (fun u ↦ u * phi u) (Ioi (-l)) :=
    ((integrable_pow_mul_phi 1).congr (ae_of_all _ fun u ↦ by simp)).integrableOn
  have i2 : IntegrableOn (fun u ↦ u ^ 2 * phi u) (Ioi (-l)) :=
    (integrable_pow_mul_phi 2).integrableOn
  have hi : ∫ u in Ioi (-l), (u + l) ^ 2 * phi u =
      (∫ u in Ioi (-l), u ^ 2 * phi u) + 2 * l * (∫ u in Ioi (-l), u * phi u) +
        l ^ 2 * ∫ u in Ioi (-l), phi u := by
    have i3 : IntegrableOn (fun u ↦ u ^ 2 * phi u + 2 * l * (u * phi u)) (Ioi (-l)) :=
      i2.add (i1.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i2 (i1.const_mul _),
      ← integral_add i3 (i0.const_mul _)]
    congr 1
    ext u
    ring
  rw [hi, integral_Ioi_sq_mul_phi, integral_Ioi_mul_phi, ← tail, phi_neg, truncMean]
  have := (tail_pos (-l)).ne'
  field_simp
  ring

theorem truncMean_zero : truncMean 0 = 1 / √(π / 2) := by
  rw [truncMean, neg_zero, tail_zero, phi]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, mul_one, zero_add]
  rw [sqrt_two_pi_eq]
  have := sqrt_pi_div_two_pos
  field_simp

end B0049
