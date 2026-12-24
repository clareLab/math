module

public import B0082.Certificate.GirthBound
public import B0082.Main.Family
public import B0082.Routing.Bound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

universe u

namespace B0082

open B0073 B0073.Network

open scoped ENNReal

namespace Network

variable (N : Network)

theorem rates_le (hconn : N.underlyingGraph.Connected) {g : ℕ} (hg : 2 ≤ g)
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → N.E ⊕ N.S) (v : Fin (m + 1) → N.V),
      IsCycle N.augmentedEnds c v → g ≤ m + 1)
    {lam : ℕ} (hE : Fintype.card N.E ≤ lam * Fintype.card N.S) (hcap : ∀ e, N.cap e = 1)
    (hS : 0 < Fintype.card N.S) :
    N.fractionalFlowRate ≤ ENNReal.ofReal ((lam : ℝ) / (g - 1)) ∧
      ∀ (K : Type u) [Field K] [CharZero K],
        N.linearCertificateRate K ≤ ENNReal.ofReal ((lam : ℝ) / (g - 1)) := by
  have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hSr : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have hcapsum : ∑ e, (N.cap e : ℝ) = Fintype.card N.E := by
    simp [hcap]
  have hEr : (Fintype.card N.E : ℝ) ≤ lam * Fintype.card N.S := by exact_mod_cast hE
  constructor
  · refine (N.fractionalFlowRate_le hconn hg1 hS fun i => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have := N.girth_le_dist_add_one hconn hcyc i
      have : (g : ℝ) ≤ N.underlyingGraph.dist (N.src i) (N.snk i) + 1 := by exact_mod_cast this
      linarith
    · rw [hcapsum, div_le_div_iff₀ (mul_pos hg1 hSr) hg1]
      nlinarith
  · intro K _ _
    refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun hc => ?_
    have hb := certificate_girth_bound.{u} N K k n hc g hcyc
    have hb' : ((g : ℝ) - 1) * (k * Fintype.card N.S) ≤ n * Fintype.card N.E := by
      have : (((g - 1) * (k * Fintype.card N.S) : ℕ) : ℝ) ≤ ((n * ∑ e, N.cap e : ℕ) : ℝ) := by
        exact_mod_cast hb
      push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
      rw [hcapsum] at this
      exact this
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hkn : (k : ℝ) / n ≤ lam / (g - 1) := by
      rw [div_le_div_iff₀ hnr hg1]
      have h1 : ((g : ℝ) - 1) * k * Fintype.card N.S ≤ n * lam * Fintype.card N.S := by
        nlinarith
      have h2 := le_of_mul_le_mul_right h1 hSr
      linarith
    calc (k : ℝ≥0∞) / n = ENNReal.ofReal ((k : ℝ) / n) := by
          rw [ENNReal.ofReal_div_of_pos hnr, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((lam : ℝ) / (g - 1)) := ENNReal.ofReal_le_ofReal hkn

end Network

theorem log_estimate {q m V : ℕ} (hq : 1 ≤ q) (hm : 3 ≤ m) (hV1 : m ≤ V)
    (hV2 : V ≤ 4 * q ^ (4 * m)) {lam : ℝ} (hlam : 0 ≤ lam) :
    lam / ((m : ℝ) - 1) ≤ 2 * lam * (3 + 4 * Real.log q) / Real.log V := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hVpos : (1 : ℝ) < V := by
    have : (3 : ℝ) ≤ V := by exact_mod_cast hm.trans hV1
    linarith
  have hlogV : 0 < Real.log V := Real.log_pos hVpos
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hbound : Real.log V ≤ 3 + 4 * m * Real.log q := by
    have h1 : Real.log V ≤ Real.log (4 * (q : ℝ) ^ (4 * m)) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hV2)
    have h2 := log_four_mul_pow_le hq0 (4 * m)
    push_cast at h2
    linarith
  rw [div_le_div_iff₀ hm1 hlogV]
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [mul_nonneg hlam hlogq,
    mul_nonneg (mul_nonneg hlam hlogq) (by linarith : (0 : ℝ) ≤ m - 3)]

theorem logarithmic_certificate_separation : Statements.LogarithmicCertificateSeparation.{u} := by
  intro p hp
  obtain ⟨F, _, _, _, -, hfam⟩ := exists_component_family hp
  set lam := Fintype.card F * Fintype.card F + 1
  refine ⟨2 * lam * (3 + 4 * Real.log (Fintype.card F)), ?_⟩
  suffices key : ∀ j : ℕ, ∃ N' : Network,
      N'.IsSimple ∧ N'.underlyingGraph.Connected ∧ (∀ e, N'.cap e = 1) ∧
      N'.HasLeafTerminals ∧ (∀ v, N'.degree v ≤ (p ^ Nat.clog p 5) ^ 2) ∧
      j + 3 ≤ Fintype.card N'.V ∧
      (∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F p), N'.CertifiesRate F 1 1) ∧
      N'.fractionalFlowRate ≤ ENNReal.ofReal (2 * lam * (3 + 4 * Real.log (Fintype.card F)) /
        Real.log (Fintype.card N'.V)) ∧
      ∀ (K : Type u) [Field K] [CharZero K], N'.linearCertificateRate K ≤
        ENNReal.ofReal (2 * lam * (3 + 4 * Real.log (Fintype.card F)) /
          Real.log (Fintype.card N'.V)) by
    choose N hN using key
    exact ⟨N, hN⟩
  intro j
  obtain ⟨N', hsimple, hconn, hcap, hleaf, hdeg, hSQ, hEQ, hVle, hcyc, hcert⟩ :=
    hfam (j + 3) (by omega)
  obtain ⟨i⟩ : Nonempty N'.S := Fintype.card_pos_iff.1 hSQ
  have hVge : j + 3 ≤ Fintype.card N'.V := N'.girth_le_card hconn hcyc i
  have hrates := N'.rates_le hconn (g := j + 3) (by omega) hcyc hEQ hcap hSQ
  have hlog := log_estimate (q := Fintype.card F) (m := j + 3) Fintype.card_pos (by omega) hVge
    hVle (lam := (lam : ℝ)) (by positivity)
  refine ⟨N', hsimple, hconn, hcap, hleaf, hdeg, hVge,
    ⟨F, inferInstance, inferInstance, inferInstance, hcert⟩, ?_, fun K _ _ => ?_⟩
  · exact hrates.1.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hlog))
  · exact (hrates.2 K).trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hlog))

end B0082
