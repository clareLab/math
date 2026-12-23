module

public import SelbergOrthogonality.Reflection.Strip
public import SelbergOrthogonality.Reflection.Line
public import SelbergOrthogonality.Reflection.Sol
public import SelbergDefinitions.Statement.Langlands
public import SelbergOrthogonality.Recovery.Trigamma

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.PowerRH

open Reflection

def Adm : WeilBlock → Prop
  | .one t _ => t = 0
  | .two k t => t = 0 ∧ 1 ≤ k

def bF (f : Bool) (b : WeilBlock) (s : ℂ) : ℂ := (b.twistBy 0 f).lFactor s

def lprod (f : Bool) (A : List WeilBlock) (s : ℂ) : ℂ := (A.map fun b => bF f b s).prod

def archG {ι : Type*} (X : Chars ι) (par : ι → Bool) (A : List WeilBlock) (i : ι) (s : ℂ) : ℂ :=
  ((X.q i : ℝ) : ℂ) ^ (((A.map WeilBlock.dim).sum : ℂ) * s / 2) * lprod (par i) A s

def Bd : ℝ := ∑' n : ℕ, ((1 / 8 + (n : ℝ)) ^ 2)⁻¹

def C0 : ℝ := Real.log 32 + Real.log (2 * Real.pi) + Bd

lemma Bd_nonneg : 0 ≤ Bd := tsum_nonneg fun n => by positivity

lemma C0_nonneg : 0 ≤ C0 := by
  have h1 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  unfold C0
  linarith [Bd_nonneg]

lemma re_digamma_low {w : ℂ} (hw : 1 / 8 ≤ w.re) : Real.log ‖w‖ - Bd ≤ (Complex.digamma w).re := by
  have h := Selberg.digamma_re_sub_log_le (x0 := 1 / 8) (by norm_num) hw
  have := (abs_le.1 h).1
  unfold Bd
  linarith

lemma log_norm_low {w : ℂ} {a : ℝ} (ha : 0 < a) (hw : a ≤ w.re) :
    Real.log ((a + |w.im|) / 2) ≤ Real.log ‖w‖ := by
  refine Real.log_le_log (by positivity) ?_
  have h1 := Complex.re_le_norm w
  have h2 := Complex.abs_im_le_norm w
  linarith

lemma gam_ne {w : ℂ} (hw : 0 < w.re) : ∀ m : ℕ, w ≠ -m := fun m h => by
  have : (0 : ℝ) < (-(m : ℂ)).re := h ▸ hw
  simp only [neg_re, natCast_re] at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

lemma gR_eq (c : ℝ) : (fun s : ℂ => Gammaℝ (s + c)) =
    (fun s : ℂ => (Real.pi : ℂ) ^ (-(s + c) / 2)) * (Complex.Gamma ∘ fun s : ℂ => (s + c) / 2) := by
  funext s
  simp only [Gammaℝ_def, Pi.mul_apply, Function.comp_apply]

lemma gC_eq (c : ℝ) : (fun s : ℂ => Gammaℂ (s + c)) =
    (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(s + c))) * (Complex.Gamma ∘ fun s : ℂ => s + c) := by
  funext s
  simp only [Gammaℂ_def, Pi.mul_apply, Function.comp_apply]

lemma pi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

lemma two_pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero pi_ne

lemma gR_diff {c : ℝ} (hc : 0 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun s : ℂ => Gammaℝ (s + c)) s ∧ Gammaℝ (s + c) ≠ 0 := by
  have hw : 0 < ((s + c) / 2).re := by simp; linarith
  refine ⟨?_, Gammaℝ_ne_zero_of_re_pos (by simp; linarith)⟩
  rw [gR_eq]
  have hf : DifferentiableAt ℂ (fun s : ℂ => -(s + c) / 2) s := by fun_prop
  have hg : DifferentiableAt ℂ (fun s : ℂ => (s + c) / 2) s := by fun_prop
  exact (hf.const_cpow (Or.inl pi_ne)).mul ((Complex.differentiableAt_Gamma _ (gam_ne hw)).comp s hg)

lemma gC_diff {c : ℝ} (hc : 0 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun s : ℂ => Gammaℂ (s + c)) s ∧ Gammaℂ (s + c) ≠ 0 := by
  have hw : 0 < (s + c).re := by simp; linarith
  refine ⟨?_, ?_⟩
  · rw [gC_eq]
    have hf : DifferentiableAt ℂ (fun s : ℂ => -(s + c)) s := by fun_prop
    have hg : DifferentiableAt ℂ (fun s : ℂ => s + c) s := by fun_prop
    exact ((hf.const_cpow (Or.inl two_pi_ne)).const_mul 2).mul
      ((Complex.differentiableAt_Gamma _ (gam_ne hw)).comp s hg)
  · rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (Or.inl two_pi_ne)))
      (Complex.Gamma_ne_zero_of_re_pos hw)

lemma gR_logDeriv {c : ℝ} (hc : 0 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun s : ℂ => Gammaℝ (s + c)) s =
      -((Real.log Real.pi : ℝ) : ℂ) / 2 + Complex.digamma ((s + c) / 2) / 2 := by
  have hw : 0 < ((s + c) / 2).re := by simp; linarith
  have hf : HasDerivAt (fun s : ℂ => -(s + c) / 2) (-1 / 2) s :=
    (((hasDerivAt_id s).add_const (c : ℂ)).neg).div_const 2
  have hA : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-(s + c) / 2))
      ((Real.pi : ℂ) ^ (-(s + c) / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) s :=
    hf.const_cpow (Or.inl pi_ne)
  have hAne : (Real.pi : ℂ) ^ (-(s + c) / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl pi_ne)
  have hg : HasDerivAt (fun s : ℂ => (s + c) / 2) (1 / 2) s :=
    ((hasDerivAt_id s).add_const (c : ℂ)).div_const 2
  have hG := Complex.differentiableAt_Gamma _ (gam_ne hw)
  rw [gR_eq, logDeriv_mul (f := fun s : ℂ => (Real.pi : ℂ) ^ (-(s + c) / 2))
    (g := Complex.Gamma ∘ fun s : ℂ => (s + c) / 2) s hAne (Complex.Gamma_ne_zero_of_re_pos hw)
    hA.differentiableAt (hG.comp s hg.differentiableAt),
    logDeriv_comp (f := Complex.Gamma) (g := fun s : ℂ => (s + c) / 2) hG hg.differentiableAt,
    ← Complex.digamma_def,
    logDeriv_apply, hA.deriv, hg.deriv, ← Complex.ofReal_log Real.pi_pos.le]
  field_simp

lemma gC_logDeriv {c : ℝ} (hc : 0 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun s : ℂ => Gammaℂ (s + c)) s =
      -((Real.log (2 * Real.pi) : ℝ) : ℂ) + Complex.digamma (s + c) := by
  have hw : 0 < (s + c).re := by simp; linarith
  have hf : HasDerivAt (fun s : ℂ => -(s + c)) (-1) s := ((hasDerivAt_id s).add_const (c : ℂ)).neg
  have hA : HasDerivAt (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(s + c)))
      (2 * ((2 * (Real.pi : ℂ)) ^ (-(s + c)) * Complex.log (2 * (Real.pi : ℂ)) * (-1))) s :=
    (hf.const_cpow (Or.inl two_pi_ne)).const_mul 2
  have hp : (2 * (Real.pi : ℂ)) ^ (-(s + c)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_pi_ne)
  have hAne : 2 * (2 * (Real.pi : ℂ)) ^ (-(s + c)) ≠ 0 := mul_ne_zero two_ne_zero hp
  have hg : HasDerivAt (fun s : ℂ => s + c) 1 s := (hasDerivAt_id s).add_const (c : ℂ)
  have hG := Complex.differentiableAt_Gamma _ (gam_ne hw)
  have hl : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]
    norm_cast
  rw [gC_eq, logDeriv_mul (f := fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(s + c)))
    (g := Complex.Gamma ∘ fun s : ℂ => s + c) s hAne (Complex.Gamma_ne_zero_of_re_pos hw)
    hA.differentiableAt (hG.comp s hg.differentiableAt),
    logDeriv_comp (f := Complex.Gamma) (g := fun s : ℂ => s + c) hG hg.differentiableAt,
    ← Complex.digamma_def,
    logDeriv_apply, hA.deriv, hg.deriv, hl]
  field_simp

lemma gR_low {c : ℝ} (hc : 0 ≤ c) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    1 / 2 * Real.log (2 + |s.im|) - C0 ≤ (logDeriv (fun s : ℂ => Gammaℝ (s + c)) s).re := by
  rw [gR_logDeriv hc (by linarith)]
  have hw : 1 / 8 ≤ ((s + c) / 2).re := by simp; linarith
  have h1 := re_digamma_low hw
  have h2 := log_norm_low (a := 1 / 8) (by norm_num) hw
  have him : ((s + c) / 2).im = s.im / 2 := by simp
  rw [him] at h2
  have h3 : Real.log (2 + |s.im|) - Real.log 32 ≤ Real.log ((1 / 8 + |s.im / 2|) / 2) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    rw [abs_div, abs_two]
    linarith [abs_nonneg s.im]
  have hre : (-((Real.log Real.pi : ℝ) : ℂ) / 2 + Complex.digamma ((s + c) / 2) / 2).re =
      -Real.log Real.pi / 2 + (Complex.digamma ((s + c) / 2)).re / 2 := by simp
  rw [hre]
  have hπ : Real.log Real.pi ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log Real.pi_pos (by linarith [Real.pi_pos])
  have hπ0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  unfold C0
  linarith [Bd_nonneg]

lemma gC_low' {c L : ℝ} (hc : (L - 1) / 2 ≤ c) (hc0 : 0 ≤ c) (hL : 1 ≤ L) {s : ℂ}
    (hs : 1 / 4 ≤ s.re) :
    Real.log ((L + |s.im|) / 16) - Real.log (2 * Real.pi) - Bd ≤
      (logDeriv (fun s : ℂ => Gammaℂ (s + c)) s).re := by
  rw [gC_logDeriv hc0 (by linarith)]
  have hw : L / 4 ≤ (s + c).re := by simp; linarith
  have h1 := re_digamma_low (w := s + c) (by linarith)
  have h2 := log_norm_low (a := L / 4) (by linarith) hw
  have him : (s + c).im = s.im := by simp
  rw [him] at h2
  have h3 : Real.log ((L + |s.im|) / 16) ≤ Real.log ((L / 4 + |s.im|) / 2) :=
    Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
  have hre : (-((Real.log (2 * Real.pi) : ℝ) : ℂ) + Complex.digamma (s + c)).re =
      -Real.log (2 * Real.pi) + (Complex.digamma (s + c)).re := by simp
  rw [hre]
  linarith

lemma gC_low {c : ℝ} (hc : 0 ≤ c) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    Real.log (2 + |s.im|) - C0 ≤ (logDeriv (fun s : ℂ => Gammaℂ (s + c)) s).re := by
  have h := gC_low' (L := 1) (by linarith) hc le_rfl hs
  have h3 : Real.log (2 + |s.im|) - Real.log 32 ≤ Real.log ((1 + |s.im|) / 16) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg s.im])
  unfold C0
  linarith

lemma gC_big {c L : ℝ} (hc : (L - 1) / 2 ≤ c) (hL : 1 ≤ L) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    Real.log (L + |s.im|) - C0 ≤ (logDeriv (fun s : ℂ => Gammaℂ (s + c)) s).re := by
  have h := gC_low' hc (by linarith) hL hs
  have h3 : Real.log ((L + |s.im|) / 16) = Real.log (L + |s.im|) - Real.log 16 :=
    Real.log_div (by positivity) (by norm_num)
  have h4 : Real.log 16 ≤ Real.log 32 := Real.log_le_log (by norm_num) (by norm_num)
  unfold C0
  linarith

lemma bF_one (f e : Bool) :
    bF f (.one 0 e) = fun s : ℂ => Gammaℝ (s + (((xor e f).toNat : ℝ) : ℂ)) := by
  funext s
  simp [bF, WeilBlock.twistBy, WeilBlock.lFactor]

lemma bF_two (f : Bool) (k : ℕ) :
    bF f (.two k 0) = fun s : ℂ => Gammaℂ (s + ((((k : ℝ) - 1) / 2 : ℝ) : ℂ)) := by
  funext s
  simp [bF, WeilBlock.twistBy, WeilBlock.lFactor]

lemma bF_diff (f : Bool) {b : WeilBlock} (hb : Adm b) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (bF f b) s ∧ bF f b s ≠ 0 := by
  cases b with
  | one t e =>
    obtain rfl : t = 0 := hb
    rw [bF_one]
    exact gR_diff (Nat.cast_nonneg _) hs
  | two k t =>
    obtain ⟨rfl, hk⟩ := hb
    rw [bF_two]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact gC_diff (by linarith) hs

lemma bF_low (f : Bool) {b : WeilBlock} (hb : Adm b) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    (b.dim : ℝ) / 2 * Real.log (2 + |s.im|) - C0 ≤ (logDeriv (bF f b) s).re := by
  cases b with
  | one t e =>
    obtain rfl : t = 0 := hb
    rw [bF_one]
    have := gR_low (c := ((xor e f).toNat : ℝ)) (Nat.cast_nonneg _) hs
    simp only [WeilBlock.dim, Nat.cast_one]
    linarith
  | two k t =>
    obtain ⟨rfl, hk⟩ := hb
    rw [bF_two]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := gC_low (c := ((k : ℝ) - 1) / 2) (by linarith) hs
    simp only [WeilBlock.dim, Nat.cast_ofNat]
    linarith

lemma bF_big (f : Bool) {k : ℕ} {L : ℝ} (hL : 1 ≤ L) (hk : L ≤ k) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    Real.log (L + |s.im|) - C0 ≤ (logDeriv (bF f (.two k 0)) s).re := by
  rw [bF_two]
  exact gC_big (by linarith) hL hs

lemma bF_conj (f : Bool) {b : WeilBlock} (hb : Adm b) (s : ℂ) : conj (bF f b (conj s)) = bF f b s := by
  cases b with
  | one t e =>
    obtain rfl : t = 0 := hb
    rw [bF_one]
    simp only
    rw [show conj s + (((xor e f).toNat : ℝ) : ℂ) = conj (s + (((xor e f).toNat : ℝ) : ℂ)) by simp,
      Gammaℝ_conj, Complex.conj_conj]
  | two k t =>
    obtain ⟨rfl, -⟩ := hb
    rw [bF_two]
    simp only
    rw [show conj s + ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) = conj (s + ((((k : ℝ) - 1) / 2 : ℝ) : ℂ)) by
      rw [map_add, Complex.conj_ofReal], Gammaℂ_conj, Complex.conj_conj]

lemma lprod_nil (f : Bool) : lprod f [] = fun _ => 1 := by
  funext s
  simp [lprod]

lemma lprod_cons (f : Bool) (b : WeilBlock) (A : List WeilBlock) :
    lprod f (b :: A) = bF f b * lprod f A := by
  funext s
  simp [lprod]

lemma lprod_perm (f : Bool) {A B : List WeilBlock} (h : A.Perm B) : lprod f A = lprod f B := by
  funext s
  exact (h.map _).prod_eq

lemma lprod_diff (f : Bool) {A : List WeilBlock} (hA : ∀ b ∈ A, Adm b) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (lprod f A) s ∧ lprod f A s ≠ 0 := by
  induction A with
  | nil =>
    rw [lprod_nil]
    exact ⟨differentiableAt_const _, one_ne_zero⟩
  | cons b A ih =>
    have h1 := bF_diff f (hA b (List.mem_cons.2 (Or.inl rfl))) hs
    have h2 := ih (fun c hc => hA c (List.mem_cons.2 (Or.inr hc)))
    rw [lprod_cons]
    exact ⟨h1.1.mul h2.1, mul_ne_zero h1.2 h2.2⟩

lemma lprod_low (f : Bool) {A : List WeilBlock} (hA : ∀ b ∈ A, Adm b) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    ((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (2 + |s.im|) - C0 * A.length ≤
      (logDeriv (lprod f A) s).re := by
  have hs0 : 0 < s.re := by linarith
  induction A with
  | nil =>
    rw [lprod_nil]
    simp [logDeriv_apply]
  | cons b A ih =>
    have hb := hA b (List.mem_cons.2 (Or.inl rfl))
    have hA' : ∀ c ∈ A, Adm c := fun c hc => hA c (List.mem_cons.2 (Or.inr hc))
    have h1 := bF_diff f hb hs0
    have h2 := lprod_diff f hA' hs0
    rw [lprod_cons, logDeriv_mul s h1.2 h2.2 h1.1 h2.1, Complex.add_re]
    have := bF_low f hb hs
    have := ih hA'
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

lemma lprod_big (f : Bool) {A : List WeilBlock} (hA : ∀ b ∈ A, Adm b) {k : ℕ}
    (hk : WeilBlock.two k 0 ∈ A) {L : ℝ} (hL : 1 ≤ L) (hLk : L ≤ k) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    (((A.map WeilBlock.dim).sum : ℝ) / 2 - 1) * Real.log (2 + |s.im|) + Real.log (L + |s.im|) -
      C0 * A.length ≤ (logDeriv (lprod f A) s).re := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hk
  have hp : (l₁ ++ WeilBlock.two k 0 :: l₂).Perm (WeilBlock.two k 0 :: (l₁ ++ l₂)) := List.perm_middle
  have hA' : ∀ b ∈ l₁ ++ l₂, Adm b := fun b hb =>
    hA b (hp.symm.subset (List.mem_cons.2 (Or.inr hb)))
  rw [lprod_perm f hp, (hp.map WeilBlock.dim).sum_eq, hp.length_eq]
  have hs0 : 0 < s.re := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast hL.trans hLk
  have h1 := bF_diff f (b := WeilBlock.two k 0) ⟨rfl, hk1⟩ hs0
  have h2 := lprod_diff f hA' hs0
  rw [lprod_cons, logDeriv_mul s h1.2 h2.2 h1.1 h2.1, Complex.add_re]
  have := bF_big f hL hLk hs
  have := lprod_low f hA' hs
  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
    WeilBlock.dim, Nat.cast_ofNat]
  linarith

lemma length_le_dim (A : List WeilBlock) : A.length ≤ (A.map WeilBlock.dim).sum := by
  induction A with
  | nil => simp
  | cons b A ih =>
    have : 1 ≤ b.dim := by cases b <;> simp [WeilBlock.dim]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

lemma qpow_conj {q : ℝ} (hq : 0 < q) (n : ℕ) (s : ℂ) :
    conj ((q : ℂ) ^ ((n : ℂ) * conj s / 2)) = (q : ℂ) ^ ((n : ℂ) * s / 2) := by
  have harg : (q : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hq.le]
    exact Real.pi_ne_zero.symm
  have h := Complex.cpow_conj (q : ℂ) ((n : ℂ) * s / 2) harg
  rw [Complex.conj_ofReal] at h
  have e : conj ((n : ℂ) * s / 2) = (n : ℂ) * conj s / 2 := by
    rw [map_div₀, map_mul, map_natCast, map_ofNat]
  rw [e] at h
  rw [h, Complex.conj_conj]

lemma lprod_conj (f : Bool) {A : List WeilBlock} (hA : ∀ b ∈ A, Adm b) (s : ℂ) :
    conj (lprod f A (conj s)) = lprod f A s := by
  induction A with
  | nil => simp [lprod]
  | cons b A ih =>
    rw [lprod_cons, Pi.mul_apply, Pi.mul_apply, map_mul,
      bF_conj f (hA b (List.mem_cons.2 (Or.inl rfl))),
      ih (fun c hc => hA c (List.mem_cons.2 (Or.inr hc)))]

section

variable {ι : Type*} (X : Chars ι) (par : ι → Bool) (A : List WeilBlock)

lemma q_ne (i : ι) : ((X.q i : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < X.q i := by linarith [X.q_ge i]
  exact_mod_cast this.ne'

lemma qpow_hasDerivAt (i : ι) (s D : ℂ) :
    HasDerivAt (fun s : ℂ => ((X.q i : ℝ) : ℂ) ^ (D * s / 2))
      (((X.q i : ℝ) : ℂ) ^ (D * s / 2) * Complex.log (X.q i : ℝ) * (D / 2)) s := by
  have hf : HasDerivAt (fun s : ℂ => D * s / 2) (D * 1 / 2) s :=
    ((hasDerivAt_id s).const_mul D).div_const 2
  rw [mul_one] at hf
  exact hf.const_cpow (Or.inl (q_ne X i))

lemma archG_eq (i : ι) : archG X par A i =
    (fun s : ℂ => ((X.q i : ℝ) : ℂ) ^ (((A.map WeilBlock.dim).sum : ℂ) * s / 2)) *
      lprod (par i) A := rfl

lemma archG_diff (hA : ∀ b ∈ A, Adm b) (i : ι) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (archG X par A i) s ∧ archG X par A i s ≠ 0 := by
  have h2 := lprod_diff (par i) hA hs
  rw [archG_eq]
  exact ⟨(qpow_hasDerivAt X i s _).differentiableAt.mul h2.1,
    mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (q_ne X i))) h2.2⟩

lemma archG_low (hA : ∀ b ∈ A, Adm b) {k : ℕ} (hk : WeilBlock.two k 0 ∈ A) {L : ℝ} (hL : 1 ≤ L)
    (hLk : L ≤ k) (i : ι) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    ((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (X.q i) + Real.log (L + |s.im|) +
      (((A.map WeilBlock.dim).sum : ℝ) / 2 - 1) * Real.log (2 + |s.im|) -
        C0 * (A.map WeilBlock.dim).sum ≤ (logDeriv (archG X par A i) s).re := by
  have hs0 : 0 < s.re := by linarith
  have hq := q_ne X i
  have hqp : ((X.q i : ℝ) : ℂ) ^ (((A.map WeilBlock.dim).sum : ℂ) * s / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl hq)
  have h2 := lprod_diff (par i) hA hs0
  have hQ := qpow_hasDerivAt X i s ((A.map WeilBlock.dim).sum : ℂ)
  rw [archG_eq, logDeriv_mul s hqp h2.2 hQ.differentiableAt h2.1, Complex.add_re, logDeriv_apply,
    hQ.deriv]
  have e : (((X.q i : ℝ) : ℂ) ^ (((A.map WeilBlock.dim).sum : ℂ) * s / 2) *
      Complex.log (X.q i : ℝ) * (((A.map WeilBlock.dim).sum : ℂ) / 2) /
        ((X.q i : ℝ) : ℂ) ^ (((A.map WeilBlock.dim).sum : ℂ) * s / 2)).re =
      ((A.map WeilBlock.dim).sum : ℝ) / 2 * Real.log (X.q i) := by
    rw [mul_assoc, mul_div_cancel_left₀ _ hqp, ← Complex.ofReal_log (by linarith [X.q_ge i])]
    simp only [mul_re, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im, natCast_re, natCast_im]
    ring
  rw [e]
  have h3 := lprod_big (par i) hA hk hL hLk hs
  have hlen : (A.length : ℝ) ≤ (A.map WeilBlock.dim).sum := by exact_mod_cast length_le_dim A
  have h4 := mul_le_mul_of_nonneg_left hlen C0_nonneg
  linarith

lemma archG_bar (hqb : ∀ i, X.q (X.bar i) = X.q i) (hpar : ∀ i, par (X.bar i) = par i) (i : ι) :
    archG X par A (X.bar i) = archG X par A i := by
  funext s
  simp only [archG, hqb, hpar]

lemma archG_conj (hA : ∀ b ∈ A, Adm b) (i : ι) (s : ℂ) :
    conj (archG X par A i (conj s)) = archG X par A i s := by
  unfold archG
  rw [map_mul, qpow_conj (by linarith [X.q_ge i]) _ s, lprod_conj _ hA s]

end

lemma ratio_le {G : ℂ → ℂ} {θ K t : ℝ} (hθ : 0 < θ)
    (hd : ∀ x, |x| ≤ θ → DifferentiableAt ℂ G (1 / 2 + pt x t))
    (hne : ∀ x, |x| ≤ θ → G (1 / 2 + pt x t) ≠ 0)
    (hK : ∀ x, |x| ≤ θ → K ≤ (logDeriv G (1 / 2 + pt x t)).re) :
    ‖G (1 / 2 + pt (-θ) t)‖ ≤ Real.exp (-(2 * θ * K)) * ‖G (1 / 2 + pt θ t)‖ := by
  have habs : ∀ v ∈ Icc (-θ) θ, |v| ≤ θ := fun v hv => abs_le.2 ⟨hv.1, hv.2⟩
  have hpath : ∀ v : ℝ, HasDerivAt (fun v : ℝ => 1 / 2 + pt v t) 1 v := by
    intro v
    have : (fun v : ℝ => 1 / 2 + pt v t) = fun v : ℝ => (v : ℂ) + (1 / 2 + t * I) := by
      funext v
      simp only [pt]
      ring
    rw [this]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).add_const (1 / 2 + (t : ℂ) * I)
  have hG := fun v (hv : v ∈ Icc (-θ) θ) => (hd v (habs v hv)).hasDerivAt.comp v (hpath v)
  have hmono : MonotoneOn (fun v => Real.log ‖G (1 / 2 + pt v t)‖ - K * v) (Icc (-θ) θ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun v => (deriv G (1 / 2 + pt v t) / G (1 / 2 + pt v t)).re - K)
    · intro v hv
      refine ContinuousAt.continuousWithinAt
        (ContinuousAt.sub ?_ (continuousAt_const.mul continuousAt_id))
      exact ((hG v hv).continuousAt.norm).log (norm_ne_zero_iff.mpr (hne v (habs v hv)))
    · intro v hv
      rw [interior_Icc] at hv
      have hv' := Ioo_subset_Icc_self hv
      have := (hasDerivAt_log_norm (hG v hv') (hne v (habs v hv'))).sub
        ((hasDerivAt_id v).const_mul K)
      simp only [mul_one, Function.comp_apply] at this
      exact this.hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have := hK v (habs v (Ioo_subset_Icc_self hv))
      rw [logDeriv_apply] at this
      linarith
  have hm := hmono (a := -θ) (b := θ) ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
  simp only at hm
  have hp1 := norm_pos_iff.mpr (hne θ (by rw [abs_of_pos hθ]))
  have hp2 := norm_pos_iff.mpr (hne (-θ) (by rw [abs_neg, abs_of_pos hθ]))
  have : Real.log ‖G (1 / 2 + pt (-θ) t)‖ ≤ Real.log ‖G (1 / 2 + pt θ t)‖ - 2 * θ * K := by
    linarith
  calc ‖G (1 / 2 + pt (-θ) t)‖ = Real.exp (Real.log ‖G (1 / 2 + pt (-θ) t)‖) :=
        (Real.exp_log hp2).symm
    _ ≤ Real.exp (Real.log ‖G (1 / 2 + pt θ t)‖ - 2 * θ * K) := Real.exp_le_exp.mpr this
    _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hp1]
        exact mul_comm _ _

end Selberg.PowerRH
