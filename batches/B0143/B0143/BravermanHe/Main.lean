module

public import B0082.Certificate.GirthBound
public import B0143.BravermanHe.Certificate

@[expose] public section

universe u

namespace B0143.BravermanHe

open B0073 B0073.BravermanHe

open scoped ENNReal NNReal

theorem certificateRate_le (K : Type u) [Field K] [CharZero K] :
    certificateNetwork.linearCertificateRate K ≤ 372 / 415 := by
  unfold B0082.Network.linearCertificateRate
  refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun hC => ?_
  have h := B0082.certificate_girth_bound.{u} certificateNetwork K k n hC 6
    certificate_cycle_length_ge_six
  have hsum : ∑ e, certificateNetwork.cap e = 744 := by
    calc ∑ e, certificateNetwork.cap e = ∑ _e : certificateNetwork.E, 1 := rfl
      _ = 744 := by rw [Finset.sum_const, Finset.card_univ, card_certificate_edges, smul_eq_mul]
  rw [card_certificate_sessions, hsum] at h
  have h2 : k * 415 ≤ 372 * n := by omega
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (k : ℝ≥0∞) / n = (((k : ℝ≥0) / n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div hn']
    simp
  have e2 : (372 / 415 : ℝ≥0∞) = (((372 : ℝ≥0) / 415 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  rw [e1, e2, ENNReal.coe_le_coe, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h2

theorem braverman_he_certificate_rate : Statements.BravermanHeCertificateRate.{u} :=
  ⟨certificate_certifiesRate, fun K _ _ => certificateRate_le K⟩

end B0143.BravermanHe
