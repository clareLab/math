module

public import SelbergOrthogonality.Artin.ArtinGamma

@[expose] public section

noncomputable section

open Complex Filter Set Topology

namespace Selberg.Artin

open Reflection PowerRH

def bcst : WeilBlock → ℝ
  | .one _ _ => Bd
  | .two k _ => Real.log k + Bd

lemma re_digamma_up {w : ℂ} (hw : 1 / 8 ≤ w.re) : (Complex.digamma w).re ≤ Real.log ‖w‖ + Bd := by
  have h := Selberg.digamma_re_sub_log_le (x0 := 1 / 8) (by norm_num) hw
  have := (abs_le.1 h).2
  unfold Bd
  linarith

lemma bF_up (f : Bool) {b : WeilBlock} (hb : Adm b) {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 1) :
    (logDeriv (bF f b) s).re ≤ (b.dim : ℝ) / 2 * Real.log (2 + |s.im|) + bcst b := by
  cases b with
  | one t e =>
    obtain rfl : t = 0 := hb
    rw [bF_one, gR_logDeriv (Nat.cast_nonneg _) (by linarith)]
    set c : ℝ := ((xor e f).toNat : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hc1 : c ≤ 1 := by
      have : (xor e f).toNat ≤ 1 := Bool.toNat_le _
      simp only [c]
      exact_mod_cast this
    have hw : 1 / 8 ≤ ((s + c) / 2).re := by simp; linarith
    have hd := re_digamma_up hw
    have hn0 : 0 < ‖(s + c) / 2‖ := lt_of_lt_of_le (by norm_num) (hw.trans (Complex.re_le_norm _))
    have hn : ‖(s + c) / 2‖ ≤ 2 + |s.im| := by
      have := Complex.norm_le_abs_re_add_abs_im ((s + c) / 2)
      have hre : |((s + c) / 2).re| ≤ 1 := by
        rw [abs_le]; constructor <;> simp <;> linarith
      have him : |((s + c) / 2).im| ≤ |s.im| := by
        simp only [div_ofNat_im, add_im, ofReal_im, add_zero, abs_div, abs_two]
        linarith [abs_nonneg s.im]
      linarith
    have hl := Real.log_le_log hn0 hn
    have hπ : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hre : (-((Real.log Real.pi : ℝ) : ℂ) / 2 + Complex.digamma ((s + c) / 2) / 2).re =
        -Real.log Real.pi / 2 + (Complex.digamma ((s + c) / 2)).re / 2 := by simp
    rw [hre]
    simp only [WeilBlock.dim, Nat.cast_one, bcst]
    linarith [Bd_nonneg]
  | two k t =>
    obtain ⟨rfl, hk⟩ := hb
    rw [bF_two]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [gC_logDeriv (c := ((k : ℝ) - 1) / 2) (by linarith) (by linarith)]
    set c : ℝ := ((k : ℝ) - 1) / 2
    have hw : 1 / 8 ≤ (s + c).re := by simp [c]; linarith
    have hd := re_digamma_up hw
    have hn0 : 0 < ‖s + c‖ := lt_of_lt_of_le (by norm_num) (hw.trans (Complex.re_le_norm _))
    have hn : ‖s + c‖ ≤ k * (2 + |s.im|) := by
      have := Complex.norm_le_abs_re_add_abs_im (s + c)
      have hc0 : 0 ≤ c := by simp only [c]; linarith
      have hre : |(s + c).re| ≤ 1 + c := by
        rw [abs_le]; constructor <;> simp <;> linarith
      have him : (s + c).im = s.im := by simp
      rw [him] at this
      have : 1 + c ≤ k := by simp only [c]; linarith
      nlinarith [abs_nonneg s.im]
    have hl := Real.log_le_log hn0 hn
    rw [Real.log_mul (by positivity) (by positivity)] at hl
    have h2π : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    have hre : (-((Real.log (2 * Real.pi) : ℝ) : ℂ) + Complex.digamma (s + c)).re =
        -Real.log (2 * Real.pi) + (Complex.digamma (s + c)).re := by simp
    rw [hre]
    simp only [WeilBlock.dim, Nat.cast_ofNat, bcst]
    linarith

lemma lprod_up (f : Bool) {A : List WeilBlock} (hA : ∀ b ∈ A, Adm b) {s : ℂ} (h1 : 1 / 4 ≤ s.re)
    (h2 : s.re ≤ 1) :
    (logDeriv (lprod f A) s).re ≤
      ((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (2 + |s.im|) + (A.map bcst).sum := by
  have hs0 : 0 < s.re := by linarith
  induction A with
  | nil =>
    rw [lprod_nil]
    simp [logDeriv_apply]
  | cons b A ih =>
    have hb := hA b (List.mem_cons.2 (Or.inl rfl))
    have hA' : ∀ c ∈ A, Adm c := fun c hc => hA c (List.mem_cons.2 (Or.inr hc))
    have e1 := bF_diff f hb hs0
    have e2 := lprod_diff f hA' hs0
    rw [lprod_cons, logDeriv_mul s e1.2 e2.2 e1.1 e2.1, Complex.add_re]
    have := bF_up f hb h1 h2
    have := ih hA'
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith

lemma archG_up {ι : Type*} (X : Chars ι) (par : ι → Bool) {A : List WeilBlock}
    (hA : ∀ b ∈ A, Adm b) (i : ι) {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 1) :
    (logDeriv (archG X par A i) s).re ≤ ((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (X.q i) +
      ((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (2 + |s.im|) + (A.map bcst).sum := by
  have hs0 : 0 < s.re := by linarith
  have hq := q_ne X i
  have hqp : ((X.q i : ℝ) : ℂ) ^ (((A.map WeilBlock.dim).sum : ℂ) * s / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl hq)
  have e2 := lprod_diff (par i) hA hs0
  have hQ := qpow_hasDerivAt X i s ((A.map WeilBlock.dim).sum : ℂ)
  rw [archG_eq, logDeriv_mul s hqp e2.2 hQ.differentiableAt e2.1, Complex.add_re, logDeriv_apply,
    hQ.deriv]
  have e : (((X.q i : ℝ) : ℂ) ^ (((A.map WeilBlock.dim).sum : ℂ) * s / 2) *
      Complex.log (X.q i : ℝ) * (((A.map WeilBlock.dim).sum : ℂ) / 2) /
        ((X.q i : ℝ) : ℂ) ^ (((A.map WeilBlock.dim).sum : ℂ) * s / 2)).re =
      ((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (X.q i) := by
    rw [mul_assoc, mul_div_cancel_left₀ _ hqp, ← Complex.ofReal_log (by linarith [X.q_ge i])]
    simp only [mul_re, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im, natCast_re, natCast_im]
    ring
  rw [e]
  have := lprod_up (par i) hA h1 h2
  linarith

lemma archG_low' {ι : Type*} (X : Chars ι) (par : ι → Bool) {A : List WeilBlock}
    (hA : ∀ b ∈ A, Adm b) {k : ℕ} (hk : WeilBlock.two k 0 ∈ A) {L : ℝ} (hL : 1 ≤ L)
    (hLk : L ≤ k) (i : ι) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    ((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (2 + |s.im|) -
      (Real.log 2 + C0 * (A.map WeilBlock.dim).sum) ≤ (logDeriv (archG X par A i) s).re := by
  have h := archG_low X par A hA hk hL hLk i hs
  have hq : 0 ≤ Real.log (X.q i) := Real.log_nonneg (by linarith [X.q_ge i])
  have hD : (0 : ℝ) ≤ ((A.map WeilBlock.dim).sum : ℝ) := Nat.cast_nonneg _
  have hl : Real.log (2 + |s.im|) - Real.log 2 ≤ Real.log (L + |s.im|) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
  have := mul_nonneg (div_nonneg hD (by norm_num : (0 : ℝ) ≤ 2)) hq
  linarith

lemma Jf_low' {q : ℕ} (hq : q ≠ 0) {s : ℂ} (h1 : 1 / 4 ≤ s.re) :
    Real.log (2 + |s.im|) - (Real.log 16 + Real.log (2 * Real.pi) + Bd) ≤ (logDeriv (Jf q) s).re := by
  rw [Jf_logDeriv hq (by linarith)]
  simp only [add_re, ofReal_re, neg_re]
  have hd := re_digamma_low (w := s) (by linarith)
  have hn := log_norm_low (a := 1 / 4) (by norm_num) h1
  have h3 : Real.log (2 + |s.im|) - Real.log 16 ≤ Real.log ((1 / 4 + |s.im|) / 2) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
  have hN : 0 ≤ Real.log (Nf q) := by
    unfold Nf
    have h3 : (1 : ℝ) ≤ 3 ^ (1 + aexp q) := one_le_pow₀ (by norm_num)
    have hc : (1 : ℝ) ≤ (qc q : ℝ) := by exact_mod_cast qc_pos hq
    exact Real.log_nonneg (by nlinarith)
  linarith

def CartU (d L : ℕ) : ℝ :=
  ((archTwists d L).map bcst).sum + Real.log 16 + Real.log (2 * Real.pi) + Bd

lemma artG_up (d L : ℕ) (i : PrimChar) {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 1) :
    (logDeriv (artG d L i) s).re ≤ (d : ℝ) / 2 * Real.log (charsP.q i) +
      ((d : ℝ) - 2) / 2 * Real.log (2 + |s.im|) + CartU d L := by
  have hs : 0 < s.re := by linarith
  have ha := archG_diff charsP par (archTwists d L) (adm_archTwists d L) i hs
  have hj := Jf_diff i.pos.ne' hs
  have e : artG d L i = archG charsP par (archTwists d L) i / Jf i.q := by funext z; rfl
  rw [e, logDeriv_div s ha.2 hj.2 ha.1 hj.1, sub_re]
  have hu := archG_up charsP par (adm_archTwists d L) i h1 h2
  rw [dim_archTwists] at hu
  have hJ := Jf_low' i.pos.ne' h1
  unfold CartU
  linarith

lemma artG_low' {d : ℕ} (hd : 2 ≤ d) {L : ℕ} (hL : 1 ≤ L) (i : PrimChar) {s : ℂ}
    (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 3 / 4) :
    ((d : ℝ) - 2) / 2 * Real.log (2 + |s.im|) - (Real.log 2 + Cart d) ≤
      (logDeriv (artG d L i) s).re := by
  have h := artG_low hd hL i h1 h2
  have hq : 0 ≤ Real.log (charsP.q i) := Real.log_nonneg (by linarith [charsP.q_ge i])
  have hd' : (0 : ℝ) ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hl : Real.log (2 + |s.im|) - Real.log 2 ≤ Real.log (L + |s.im|) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    rw [← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
  have := mul_nonneg hd' hq
  linarith

end Selberg.Artin
