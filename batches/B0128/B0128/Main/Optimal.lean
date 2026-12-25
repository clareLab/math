module

public import B0128.Cayley.Main
public import B0128.Cut.Gap
public import B0082.Main.Family
public import Mathlib.Algebra.CharP.CharAndCard
public import B0128.Main.Rates

@[expose] public section

universe u

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

open scoped ENNReal

theorem certificateFieldSize_eq_pow (p : ℕ) :
    certificateFieldSize p = p ^ (2 * Nat.clog p 5) := by
  rw [certificateFieldSize, ← pow_mul, mul_comm]
theorem exists_logarithmic_gap_network :
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, 4 * certificateFieldSize p ^ 16 ≤ n →
    ∃ (N : Network) (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = certificateFieldSize p ∧ N.CertifiesRate F 1 1 ∧
      N.IsSimple ∧ N.underlyingGraph.Connected ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      (∀ v, N.degree v ≤ certificateFieldSize p) ∧
      Fintype.card N.V ≤ n ∧
      N.fractionalFlowRate ≤ ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
        Real.log (certificateFieldSize p) / Real.log n) ∧
      ∀ (K : Type u) [Field K] [CharZero K], N.linearCertificateRate K ≤
        ENNReal.ofReal (8 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
          Real.log (certificateFieldSize p) / Real.log n) := by
  intro p hp n hn
  have := Fact.mk hp
  obtain ⟨K, _, _, _, hK, hfam⟩ := exists_component_family hp
  have hqK : certificateFieldSize p = Fintype.card K := by rw [certificateFieldSize_eq_pow, hK]
  rw [hqK] at hn ⊢
  set Q := Fintype.card K with hQdef
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2Q : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQr
  have hQ4 : 1 < Q ^ 4 := by
    have : 2 ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hQ2 4
    omega
  have hM4 : (Q ^ 4) ^ 4 ≤ n / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc (Q ^ 4) ^ 4 * 4 = 4 * Q ^ 16 := by ring
      _ ≤ n := hn
  set m := Nat.log (Q ^ 4) (n / 4) with hmdef
  have hm4 : 4 ≤ m := Nat.le_log_of_pow_le hQ4 hM4
  have hn40 : n / 4 ≠ 0 := by
    have : 1 ≤ (Q ^ 4) ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hpow : (Q ^ 4) ^ m ≤ n / 4 := Nat.pow_log_le_self (Q ^ 4) hn40
  have hlt : n / 4 < (Q ^ 4) ^ (m + 1) := Nat.lt_pow_succ_log_self hQ4 (n / 4)
  obtain ⟨N, hsimple, hconn, hcap, hleaf, hdeg, hS, hE, hV, hcyc, hcert⟩ := hfam m (by omega)
  have hVn : Fintype.card N.V ≤ n := by
    calc Fintype.card N.V ≤ 4 * Q ^ (4 * m) := hV
      _ = 4 * (Q ^ 4) ^ m := by rw [pow_mul]
      _ ≤ 4 * (n / 4) := Nat.mul_le_mul_left 4 hpow
      _ ≤ n := Nat.mul_div_le n 4
  have hr := N.rates_le hconn (g := m) (by omega) hcyc hE hcap hS
  set lam : ℕ := Q * Q + 1 with hlam
  have hlogQ : 0 < Real.log Q := hlog2.trans_le hlog2Q
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hlogn : Real.log n ≤ 8 * ((m : ℝ) - 1) * Real.log Q := by
    have hnT : n ≤ 4 * (Q ^ 4) ^ (m + 1) := by omega
    have h1 : Real.log n ≤ Real.log (4 * (Q : ℝ) ^ (4 * (m + 1))) := by
      apply Real.log_le_log hnpos
      have : ((n : ℕ) : ℝ) ≤ ((4 * (Q ^ 4) ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hnT
      rw [← pow_mul] at this
      push_cast at this
      exact this
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have hm4r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    push_cast at h1
    nlinarith [mul_nonneg (sub_nonneg.2 hm4r) hlogQ.le]
  have hlogn0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hR : (lam : ℝ) / ((m : ℝ) - 1) ≤
      8 * ((Q : ℝ) ^ 2 + 1) * Real.log Q / Real.log n := by
    have hl : (lam : ℝ) = (Q : ℝ) ^ 2 + 1 := by
      rw [hlam]
      push_cast
      ring
    rw [hl, div_le_div_iff₀ hm1 hlogn0]
    have hpos : (0 : ℝ) < (Q : ℝ) ^ 2 + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlogn hpos.le]
  exact ⟨N, K, inferInstance, inferInstance, rfl, hcert, hsimple, hconn, hcap, hleaf,
    fun v => (hdeg v).trans_eq hqK, hVn,
    hr.1.trans (ENNReal.ofReal_le_ofReal hR),
    fun K' _ _ => (hr.2 K').trans (ENNReal.ofReal_le_ofReal hR)⟩

theorem certificate_rate_logarithmic_bounds : Statements.CertificateRateLogarithmicBounds.{u} :=
  ⟨certificate_rate_bounds, exists_logarithmic_gap_network⟩

end B0128
