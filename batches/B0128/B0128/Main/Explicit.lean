module

public import B0082.Main.Family
public import B0082.Main.Separation
public import B0082.Network.Cycle
public import B0128.Distortion.FiniteFieldCertificate
public import B0128.Distortion.Explicit
public import Mathlib.Tactic.NormNum.NatLog

@[expose] public section

universe u

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

open Real

theorem certificateFieldSize_eq (p : ℕ) :
    certificateFieldSize p = p ^ (2 * Nat.clog p 5) := by
  rw [certificateFieldSize, ← pow_mul, mul_comm]

theorem logarithmic_certificate_gap_explicit :
    Statements.LogarithmicCertificateSeparationExplicit.{u} := by
  intro p _ j
  have hp : p.Prime := Fact.out
  have hqF0 := certificateFieldSize_eq p
  set c := Nat.clog p 5 with hcdef
  set h := p ^ c with hhdef
  have hp1 : 1 < p := hp.one_lt
  have hh5 : 5 ≤ h := Nat.le_pow_clog hp1 5
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hhdef, hc, pow_zero] at hh5
    omega
  have hh : 0 < h := by omega
  let : Fintype (GaloisField p (2 * c)) := Fintype.ofFinite _
  set F := GaloisField p (2 * c)
  have hcardp : Fintype.card F = p ^ (2 * c) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * c) (by omega)]
  have hqF : certificateFieldSize p = Fintype.card F := by rw [hqF0, hcardp]
  have hcard : Fintype.card F = h * h := by
    rw [hcardp, hhdef, ← pow_add]
    ring_nf
  have hfrobF : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h := fun a b =>
    add_pow_char_pow (x := a) (y := b) (p := p) (n := c)
  have hfrob : ∀ a b : MvPolynomial (Fin 2) F, (a + b) ^ h = a ^ h + b ^ h := fun a b =>
    add_pow_char_pow (x := a) (y := b) (p := p) (n := c)
  have hfrobQ : ∀ k (a b : MvPolynomial (Fin 2) F), (a + b) ^ Fintype.card F ^ k =
      a ^ Fintype.card F ^ k + b ^ Fintype.card F ^ k := fun k a b => by
    rw [hcard, hhdef, ← pow_add, ← pow_mul]
    exact add_pow_char_pow (x := a) (y := b) (p := p) (n := (c + c) * k)
  have hinv : ∀ a : F, (a ^ h) ^ h = a := fun a => by
    rw [← pow_mul, ← hcard, FiniteField.pow_card]
  have hq : h * h = Fintype.card F := hcard.symm
  have hd : 2 * (2 * h) < Fintype.card F - 1 := by
    rw [hcard]
    have : 5 * h ≤ h * h := Nat.mul_le_mul_right h hh5
    omega
  set lam := Fintype.card F * Fintype.card F + 1 with hlam
  have hconst : 2 * ((certificateFieldSize p : ℝ) ^ 2 + 1) *
      (3 + 4 * Real.log (certificateFieldSize p)) =
        2 * (lam : ℝ) * (3 + 4 * Real.log (Fintype.card F)) := by
    rw [hqF, hlam]
    push_cast
    ring
  rw [hconst]
  have : Fact (1 < j + 3) := ⟨by omega⟩
  have := Fintype.ofFinite (CongruenceElement F (j + 3))
  have hcert := tannerNetwork_certifiesRate (m := j + 3) ⟨hh, hq, hfrobF, hfrob, hfrobQ, hinv⟩ hd
  have hE := card_tannerEdge_le (m := j + 3) hfrobF hh hinv
  have hV : Nonempty (tannerNetwork F (j + 3) h).V := ⟨Sum.inl (QuotientGroup.mk 1)⟩
  obtain ⟨Q, hQ, hS, hconn, hEQ, hSQ⟩ :=
    (tannerNetwork F (j + 3) h).exists_component_card_le hcert one_pos lam hE
      tannerNetwork_exists_incident hV
  set N' := (tannerNetwork F (j + 3) h).restrict Q hQ hS
  have hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → N'.E ⊕ N'.S) (v : Fin (m + 1) → N'.V),
      IsCycle N'.augmentedEnds c v → j + 3 ≤ m + 1 := by
    intro m' c' v' hc'
    have := Network.isCycle_restrict hc'
    rw [tannerNetwork_augmentedEnds] at this
    exact cycle_length_ge hfrobF hh _ _ this
  obtain ⟨i⟩ : Nonempty N'.S := Fintype.card_pos_iff.1 hSQ
  have hVge : j + 3 ≤ Fintype.card N'.V := N'.girth_le_card hconn hcyc i
  have hVle : Fintype.card N'.V ≤ 4 * Fintype.card F ^ (4 * (j + 3)) :=
    ((tannerNetwork F (j + 3) h).card_restrict_V_le).trans card_tannerVertex_le
  have hrates := B0082.Network.rates_le N' hconn (g := j + 3) (by omega) hcyc hEQ (fun _ => rfl)
    hSQ
  have hlog := log_estimate (q := Fintype.card F) (m := j + 3) Fintype.card_pos (by omega) hVge
    hVle (lam := (lam : ℝ)) (by positivity)
  refine ⟨N', Network.restrict_isSimple (tannerNetwork_isSimple hfrobF hh), hconn,
    fun _ => rfl, Network.restrict_hasLeafTerminals tannerNetwork_hasLeafTerminals,
    fun v => ?_, hVge, Network.certifiesRate_restrict hcert, ?_, fun K _ _ => ?_⟩
  · rw [Network.degree_restrict, hqF]
    exact tannerNetwork_degree_le hfrobF hh v.1
  · exact hrates.1.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hlog))
  · exact (hrates.2 K).trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hlog))

theorem distortion_lower_bound_explicit : Statements.DistortionLowerBoundExplicit.{u} := by
  intro p hp M hM
  obtain ⟨K, _, _, _, hK, hfam⟩ := exists_component_family hp
  have hqK : certificateFieldSize p = Fintype.card K := by rw [certificateFieldSize_eq, hK]
  rw [hqK] at hM ⊢
  set Q := Fintype.card K with hQdef
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := 2⁻¹) (by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hlog2Q : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQr
  have hlogQ : (1 : ℝ) / 2 ≤ Real.log Q := hlog2.trans hlog2Q
  set lam : ℝ := (Q : ℝ) ^ 2 + 1 with hlam
  have hlam0 : 0 < lam := by
    rw [hlam]
    positivity
  have hc0 : 0 < 1 / (6 * π * lam * Real.log Q) := by
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) pi_pos) hlam0) (by linarith)
  have hQ4 : 1 < Q ^ 4 := by
    have : 2 ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hQ2 4
    omega
  have hM4 : (Q ^ 4) ^ 3 ≤ M / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc (Q ^ 4) ^ 3 * 4 = 4 * Q ^ 12 := by ring
      _ ≤ M := hM
  set m := Nat.log (Q ^ 4) (M / 4) with hmdef
  have hm3 : 3 ≤ m := Nat.le_log_of_pow_le hQ4 hM4
  have hM40 : M / 4 ≠ 0 := by
    have : 1 ≤ (Q ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hpow : (Q ^ 4) ^ m ≤ M / 4 := Nat.pow_log_le_self (Q ^ 4) hM40
  have hlt : M / 4 < (Q ^ 4) ^ (m + 1) := Nat.lt_pow_succ_log_self hQ4 (M / 4)
  obtain ⟨N, hsimple, hconn, hcap, hleaf, -, hS, hE, hV, hcyc, hcert⟩ := hfam m hm3
  have hVM : Fintype.card N.V ≤ M := by
    calc Fintype.card N.V ≤ 4 * Q ^ (4 * m) := hV
      _ = 4 * (Q ^ 4) ^ m := by rw [pow_mul]
      _ ≤ 4 * (M / 4) := Nat.mul_le_mul_left 4 hpow
      _ ≤ M := Nat.mul_div_le M 4
  let ι : N.V → Fin M := fun v => Fin.castLE hVM (Fintype.equivFin N.V v)
  have hι : Function.Injective ι := fun a b h =>
    (Fintype.equivFin N.V).injective (Fin.castLE_injective hVM h)
  have : Nonempty N.S := Fintype.card_pos_iff.1 hS
  have hloop := hsimple.1
  have hterm : ∀ i, N.src i ≠ N.snk i := fun i => hleaf.2.2.1 i i
  have hcone : ∀ d ∈ strassenMetricCone.{u} (Fin M),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) :=
    fun d hd => Network.sum_le_sum_of_mem_strassenMetricCone_of_finite hcert hcap hloop hterm hι hd
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm0' : (m : ℝ) ≠ 0 := hm0.ne'
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  obtain ⟨X, hX, hXc, x, hcat, hdim, hball, hpieces, hinj, hbound⟩ :=
    distortion_of_network_ball.{u} N ι hι (ℓ := 2 * π / m) (m := m) (r := m - 1)
      (div_pos (by positivity) hm0)
      (by
        rw [div_lt_iff₀ hm0]
        nlinarith [pi_pos])
      hconn (fun v c hc => N.girth_le_length_of_isCycle hcyc c hc)
      (le_of_eq (by rw [div_mul_cancel₀ _ hm0']))
      (fun i q => by
        have := N.girth_le_walk_length_add_one hcyc i q
        omega)
      (by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, div_mul_eq_mul_div,
          le_div_iff₀ hm0]
        nlinarith [pi_pos])
      hloop hterm hcone
  have hE' : Fintype.card N.E ≤ (Q ^ 2 + 1) * Fintype.card N.S := by
    rw [sq]
    exact hE
  refine ⟨N, K, inferInstance, inferInstance, rfl, hcert, hsimple, hconn, hcap, hleaf, hVM, hE',
    hcyc, X, hX, hXc, x, hball, hcat, hdim, hpieces, hinj, fun d hd L hL => ?_⟩
  have hb := hbound d hd L hL
  have hSr : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have hEr : (Fintype.card N.E : ℝ) ≤ lam * Fintype.card N.S := by
    have h : ((Fintype.card N.E : ℕ) : ℝ) ≤ ((Q * Q + 1) * Fintype.card N.S : ℕ) := by
      exact_mod_cast hE
    push_cast at h
    rw [hlam, sq]
    exact h
  have hLℓ : 0 ≤ L * (2 * π / m) := by
    by_contra hneg
    push Not at hneg
    have : L * (2 * π / m) * Fintype.card N.E ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
    linarith
  have h6 : 2 * (Fintype.card N.S : ℝ) ≤ (L * (2 * π / m) * lam) * Fintype.card N.S := by
    have := hb.trans (mul_le_mul_of_nonneg_left hEr hLℓ)
    linarith
  have h7 : (2 : ℝ) ≤ L * (2 * π / m) * lam := le_of_mul_le_mul_right h6 hSr
  have h8 : (m : ℝ) ≤ π * lam * L := by
    rw [show L * (2 * π / m) * lam = (2 * π * lam * L) / m by ring, le_div_iff₀ hm0] at h7
    linarith
  set T := (Q ^ 4) ^ (m + 1) with hT
  have hMT : M ≤ 4 * T := by omega
  have hMpos : (0 : ℝ) < M := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  have hQpos : (0 : ℝ) < Q := by linarith
  have hlogM : Real.log M ≤ 6 * m * Real.log Q := by
    have h1 : Real.log M ≤ Real.log (4 * (Q : ℝ) ^ (4 * (m + 1))) := by
      apply Real.log_le_log hMpos
      have : ((M : ℕ) : ℝ) ≤ ((4 * T : ℕ) : ℝ) := by exact_mod_cast hMT
      rw [hT, ← pow_mul] at this
      push_cast at this
      exact this
    rw [Real.log_mul (by norm_num) (pow_pos hQpos _).ne', Real.log_pow] at h1
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    push_cast at h1
    nlinarith [mul_nonneg (sub_nonneg.2 hm3r) (by linarith : (0 : ℝ) ≤ Real.log Q)]
  have hlogQ0 : 0 < Real.log Q := by linarith
  calc Real.log M / (6 * π * lam * Real.log Q)
      = 1 / (6 * π * lam * Real.log Q) * Real.log M := by ring
    _ ≤ 1 / (6 * π * lam * Real.log Q) * (6 * m * Real.log Q) :=
        mul_le_mul_of_nonneg_left hlogM hc0.le
    _ = m / (π * lam) := by
        have hπ0 := pi_pos.ne'
        have hl0 := hlam0.ne'
        have hq0 := hlogQ0.ne'
        field_simp
    _ ≤ L := by
        rw [div_le_iff₀ (mul_pos pi_pos hlam0)]
        linarith

end B0128
