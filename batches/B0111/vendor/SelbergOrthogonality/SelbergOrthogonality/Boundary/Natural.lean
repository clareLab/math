module

public import SelbergOrthogonality.Boundary.LocalSeries
public import SelbergOrthogonality.Boundary.NaturalCore
public import SelbergDefinitions.Statement.Main
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section

open Filter Topology Complex Finset

namespace Selberg.Boundary

theorem summable_growth_34 (K : ℕ) :
    Summable fun e : ℕ => ((e : ℝ) + 1) ^ K * (3 / 4 : ℝ) ^ e := by
  have h := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) K (r := 3 / 4) (by norm_num))
  refine (h.mul_left (4 / 3)).congr fun e => ?_
  push_cast
  rw [pow_succ]
  ring

def Ep (c : ℕ → ℕ → ℂ) (p : ℕ) (s : ℂ) : ℂ := localValue (c p) ((p : ℂ) ^ (-s))

theorem differentiableOn_Ep {K : ℕ} {c : ℕ → ℕ → ℂ} {p : ℕ} (hc : CoeffGrowth K (c p))
    (hp : 2 ≤ p) : DifferentiableOn ℂ (Ep c p) {s | 1 / 2 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF : ∀ e : ℕ, DifferentiableOn ℂ (fun s : ℂ => c p e * ((p : ℂ) ^ (-s)) ^ e)
      {s | 1 / 2 < s.re} := fun e x _ =>
    ((hasDerivAt_cpow_pow (by omega) e x).differentiableAt.const_mul (c p e)).differentiableWithinAt
  have hb : ∀ (e : ℕ) (w : ℂ), w ∈ {s : ℂ | 1 / 2 < s.re} →
      ‖c p e * ((p : ℂ) ^ (-w)) ^ e‖ ≤ ((e : ℝ) + 1) ^ K * (3 / 4) ^ e := fun e w hw => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hc.2 e)
      (pow_le_pow_left₀ (norm_nonneg _) (cpow_neg_norm_le_three_quarter hp hw) e)
      (by positivity) (by positivity)
  exact differentiableOn_tsum_of_summable_norm (summable_growth_34 K) hF hU hb

section Split

variable {K P0 : ℕ} {c : ℕ → ℕ → ℂ}

def gterm (c : ℕ → ℕ → ℂ) (P0 : ℕ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  if P0 ≤ (p : ℕ) then Complex.log (Ep c p s) else 0

def Gt (c : ℕ → ℕ → ℂ) (P0 : ℕ) (s : ℂ) : ℂ := ∑' p : Nat.Primes, gterm c P0 p s

def Dlg (c : ℕ → ℕ → ℂ) (P0 : ℕ) (s : ℂ) : ℂ := cexp (Gt c P0 s)

def smallPrimes (P0 : ℕ) : Finset Nat.Primes := (range P0).subtype Nat.Prime

theorem mem_smallPrimes {P0 : ℕ} {p : Nat.Primes} : p ∈ smallPrimes P0 ↔ (p : ℕ) < P0 := by
  unfold smallPrimes
  exact Finset.mem_subtype.trans mem_range

def Dsm (c : ℕ → ℕ → ℂ) (P0 : ℕ) (s : ℂ) : ℂ := ∏ p ∈ smallPrimes P0, Ep c p s

structure SplitHyp (K P0 : ℕ) (c : ℕ → ℕ → ℂ) : Prop where
  growth : ∀ p : ℕ, p.Prime → CoeffGrowth K (c p)
  two_le : 2 ≤ P0
  small : 1 / (P0 : ℝ) ≤ smallRad K

theorem SplitHyp.w_small (H : SplitHyp K P0 c) {p : ℕ} (hp : P0 ≤ p) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ smallRad K := by
  refine (norm_cpow_neg_le_inv (by have := H.two_le; omega) hs).trans (le_trans ?_ H.small)
  have h0 : (0 : ℝ) < P0 := by exact_mod_cast (by have := H.two_le; omega : 0 < P0)
  exact one_div_le_one_div_of_le h0 (by exact_mod_cast hp)

theorem SplitHyp.Ep_near (H : SplitHyp K P0 c) (p : Nat.Primes) (hp : P0 ≤ (p : ℕ)) {s : ℂ}
    (hs : 1 ≤ s.re) : ‖Ep c p s - 1‖ ≤ 1 / 2 :=
  localValue_near_one (H.growth p p.prop) (H.w_small hp hs)

theorem SplitHyp.Ep_ne_zero (H : SplitHyp K P0 c) (p : Nat.Primes) (hp : P0 ≤ (p : ℕ)) {s : ℂ}
    (hs : 1 ≤ s.re) : Ep c p s ≠ 0 := by
  intro h
  have := H.Ep_near p hp hs
  rw [h, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem SplitHyp.Ep_slit (H : SplitHyp K P0 c) (p : Nat.Primes) (hp : P0 ≤ (p : ℕ)) {s : ℂ}
    (hs : 1 ≤ s.re) : Ep c p s ∈ slitPlane := by
  have h := H.Ep_near p hp hs
  have hre : |(Ep c p s - 1).re| ≤ 1 / 2 := (abs_re_le_norm _).trans h
  rw [sub_re, one_re] at hre
  exact Or.inl (by linarith [(abs_le.mp hre).1])

theorem SplitHyp.gterm_bound (H : SplitHyp K P0 c) (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖gterm c P0 p s‖ ≤ (3 / 2 * (2 ^ K + tailConst K)) * ((p : ℕ) : ℝ) ^ (-s.re) := by
  unfold gterm
  split_ifs with hp
  · have hn := H.Ep_near p hp hs
    have hlog := norm_log_one_add_half_le_self (z := Ep c p s - 1) hn
    rw [add_sub_cancel] at hlog
    have hw : ‖(((p : ℕ) : ℂ)) ^ (-s)‖ ≤ 1 / 2 :=
      (H.w_small hp hs).trans (smallRad_le K)
    have h1 := localValue_sub_one_le (H.growth p p.prop) hw
    rw [norm_natCast_cpow_of_pos p.prop.pos, neg_re] at h1
    unfold Ep
    calc ‖Complex.log (localValue (c p) (((p : ℕ) : ℂ) ^ (-s)))‖ ≤
          3 / 2 * ‖localValue (c p) (((p : ℕ) : ℂ) ^ (-s)) - 1‖ := hlog
      _ ≤ 3 / 2 * ((2 ^ K + tailConst K) * ((p : ℕ) : ℝ) ^ (-s.re)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = _ := by ring
  · rw [norm_zero]
    have := tailConst_nonneg K
    positivity

theorem SplitHyp.hasDerivAt_gterm (H : SplitHyp K P0 c) (p : Nat.Primes) {s : ℂ}
    (hs : 1 < s.re) :
    HasDerivAt (gterm c P0 p) (if P0 ≤ (p : ℕ) then
      -(Real.log p : ℂ) * localDeriv (c p) (((p : ℕ) : ℂ) ^ (-s)) / Ep c p s else 0) s := by
  unfold gterm
  split_ifs with hp
  · exact (hasDerivAt_localValue (H.growth p p.prop) p.prop.two_le hs).clog
      (H.Ep_slit p hp hs.le)
  · exact hasDerivAt_const s 0

def dterm (c : ℕ → ℕ → ℂ) (P0 : ℕ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  if P0 ≤ (p : ℕ) then -(Real.log p : ℂ) * localDeriv (c p) (((p : ℕ) : ℂ) ^ (-s)) / Ep c p s
  else 0

theorem SplitHyp.hasSum_gterm (H : SplitHyp K P0 c) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => gterm c P0 p s) (Gt c P0 s) := by
  exact (Summable.of_norm_bounded (summable_primes_rpow hs (3 / 2 * (2 ^ K + tailConst K)))
    fun p => H.gterm_bound p hs.le).hasSum

theorem SplitHyp.hasDerivAt_Gt (H : SplitHyp K P0 c) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (Gt c P0) (∑' p, dterm c P0 p s) s := by
  set σ₀ := (1 + s.re) / 2
  have hσ₀ : 1 < σ₀ := by simp only [σ₀]; linarith
  set U : Set ℂ := {w | σ₀ < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := by simp only [U, Set.mem_ofPred_eq, σ₀]; linarith
  have hF : ∀ p : Nat.Primes, DifferentiableOn ℂ (gterm c P0 p) U := fun p w hw =>
    (H.hasDerivAt_gterm p (hσ₀.trans hw)).differentiableAt.differentiableWithinAt
  have hb : ∀ (p : Nat.Primes) (w : ℂ), w ∈ U →
      ‖gterm c P0 p w‖ ≤ (3 / 2 * (2 ^ K + tailConst K)) * ((p : ℕ) : ℝ) ^ (-σ₀) := by
    intro p w hw
    refine (H.gterm_bound p (hσ₀.trans hw).le).trans ?_
    have := tailConst_nonneg K
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le)
      (by simp only [U, Set.mem_ofPred_eq] at hw; linarith)
  have hdiff := differentiableOn_tsum_of_summable_norm (summable_primes_rpow hσ₀ _) hF hU hb
  have hsum := hasSum_deriv_of_summable_norm (summable_primes_rpow hσ₀ _) hF hU hb hsU
  have hd : ∀ p, deriv (gterm c P0 p) s = dterm c P0 p s := fun p =>
    (H.hasDerivAt_gterm p hs).deriv
  simp only [hd] at hsum
  have hda := (hdiff s hsU).differentiableAt (hU.mem_nhds hsU)
  have : Gt c P0 = fun w => ∑' p, gterm c P0 p w := rfl
  rw [this, hsum.tsum_eq]
  exact hda.hasDerivAt

theorem SplitHyp.neg_logDeriv_Dlg (H : SplitHyp K P0 c) {s : ℂ} (hs : 1 < s.re) :
    -deriv (Dlg c P0) s / Dlg c P0 s = ∑' p : Nat.Primes, (if P0 ≤ (p : ℕ) then
      (Real.log p : ℂ) * (localDeriv (c p) (((p : ℕ) : ℂ) ^ (-s)) / Ep c p s) else 0) := by
  have hD : HasDerivAt (Dlg c P0) (cexp (Gt c P0 s) * ∑' p, dterm c P0 p s) s :=
    (H.hasDerivAt_Gt hs).cexp
  rw [hD.deriv, show Dlg c P0 s = cexp (Gt c P0 s) from rfl, neg_div,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), ← tsum_neg]
  refine tsum_congr fun p => ?_
  unfold dterm
  split_ifs
  · ring
  · simp

def logZ : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))

theorem SplitHyp.re_lower (H : SplitHyp K P0 c) {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, if n.Prime then c n 1 * Real.log n * (n : ℂ) ^ (-s) else 0).re -
        ((2 ^ K * (P0 : ℝ) ^ 2 + logConst K) * logZ) ≤
      (-deriv (Dlg c P0) s / Dlg c P0 s).re := by
  rw [H.neg_logDeriv_Dlg hs]
  set t : Nat.Primes → ℂ := fun p => c p 1 * Real.log p * ((p : ℕ) : ℂ) ^ (-s)
  set x : Nat.Primes → ℂ := fun p => if P0 ≤ (p : ℕ) then
      (Real.log p : ℂ) * (localDeriv (c p) (((p : ℕ) : ℂ) ^ (-s)) / Ep c p s) else 0
  have hT : (∑' n : ℕ, if n.Prime then c n 1 * Real.log n * (n : ℂ) ^ (-s) else 0) =
      ∑' p, t p := by
    have h := tsum_subtype {n : ℕ | n.Prime} (fun n => c n 1 * Real.log n * (n : ℂ) ^ (-s))
    simp only [Set.indicator_apply, Set.mem_ofPred_eq] at h
    exact h.symm
  have hlogp : ∀ p : Nat.Primes, 0 ≤ Real.log (p : ℕ) := fun p => Real.log_natCast_nonneg _
  have hK := tailConst_nonneg K
  have hLC : 0 ≤ logConst K := by unfold logConst; positivity
  have ht : Summable t := by
    refine Summable.of_norm_bounded (summable_primes_log_rpow hs (2 ^ K)) fun p => ?_
    simp only [t]
    rw [norm_mul, norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re, Complex.norm_real,
      Real.norm_of_nonneg (hlogp p)]
    have := norm_c_one_le (H.growth p p.prop)
    calc ‖c p 1‖ * Real.log (p : ℕ) * ((p : ℕ) : ℝ) ^ (-s.re) ≤
          2 ^ K * Real.log (p : ℕ) * ((p : ℕ) : ℝ) ^ (-s.re) := by gcongr
      _ = _ := by ring
  have hbound : ∀ p : Nat.Primes, ‖x p - t p‖ ≤
      (2 ^ K * (P0 : ℝ) ^ 2 + logConst K) * (Real.log (p : ℕ) * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    have hw2 : ‖(((p : ℕ) : ℂ)) ^ (-s)‖ ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
      rw [norm_natCast_cpow_of_pos p.prop.pos, neg_re, ← Real.rpow_natCast,
        ← Real.rpow_mul hp0.le]
      exact Real.rpow_le_rpow_of_exponent_le hp1.le (by push_cast; linarith)
    have hq : 0 ≤ Real.log (p : ℕ) * ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
      mul_nonneg (hlogp p) (by positivity)
    simp only [x, t]
    split_ifs with hp
    · have hl := logDeriv_local (H.growth p p.prop) (H.w_small hp hs.le)
      rw [show (Real.log (p : ℕ) : ℂ) * (localDeriv (c p) (((p : ℕ) : ℂ) ^ (-s)) / Ep c p s) -
          c p 1 * Real.log (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s) = (Real.log (p : ℕ) : ℂ) *
          (localDeriv (c p) (((p : ℕ) : ℂ) ^ (-s)) / localValue (c p) (((p : ℕ) : ℂ) ^ (-s)) -
            c p 1 * ((p : ℕ) : ℂ) ^ (-s)) by unfold Ep; ring]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlogp p)]
      calc Real.log (p : ℕ) * ‖localDeriv (c p) (((p : ℕ) : ℂ) ^ (-s)) /
            localValue (c p) (((p : ℕ) : ℂ) ^ (-s)) - c p 1 * ((p : ℕ) : ℂ) ^ (-s)‖ ≤
            Real.log (p : ℕ) * (logConst K * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hw2 hLC)) (hlogp p)
        _ ≤ _ := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ K * (P0 : ℝ) ^ 2) hq]
    · push Not at hp
      rw [zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hlogp p)]
      have hc1 := norm_c_one_le (H.growth p p.prop)
      have hw1 : ‖(((p : ℕ) : ℂ)) ^ (-s)‖ ≤ 1 :=
        (norm_cpow_neg_le_inv p.prop.one_lt.le hs.le).trans (by
          rw [div_le_one hp0]; exact hp1.le)
      have hP : 1 ≤ (P0 : ℝ) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hp0.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
          one_mul]
        have : ((p : ℕ) : ℝ) ≤ P0 := by exact_mod_cast hp.le
        nlinarith
      calc ‖c p 1‖ * Real.log (p : ℕ) * ‖(((p : ℕ) : ℂ)) ^ (-s)‖ ≤ 2 ^ K * Real.log (p : ℕ) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hc1 (hlogp p)) hw1 (norm_nonneg _)
              (by positivity)
        _ ≤ 2 ^ K * Real.log (p : ℕ) * ((P0 : ℝ) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hP (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg hLC hq]
  have hxt : Summable fun p => x p - t p :=
    Summable.of_norm_bounded (summable_primes_log_rpow one_lt_two _) hbound
  have hx : Summable x := (hxt.add ht).congr fun p => by ring
  have hdiff : ‖∑' p, x p - ∑' p, t p‖ ≤ (2 ^ K * (P0 : ℝ) ^ 2 + logConst K) * logZ := by
    rw [← hx.tsum_sub ht, logZ, ← tsum_mul_left]
    exact tsum_of_norm_bounded ((summable_primes_log_rpow one_lt_two _).hasSum) hbound
  rw [hT]
  have hre := (abs_re_le_norm (∑' p, x p - ∑' p, t p)).trans hdiff
  rw [sub_re] at hre
  linarith [(abs_le.mp hre).1]

theorem SplitHyp.hasProd_split (H : SplitHyp K P0 c) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => Ep c p s) (Dsm c P0 s * Dlg c P0 s) := by
  have hlg : HasProd (fun p : Nat.Primes => if P0 ≤ (p : ℕ) then Ep c p s else 1) (Dlg c P0 s) := by
    refine hasProd_of_hasSum_log (fun p => ?_) ?_
    · split_ifs with hp
      · exact H.Ep_ne_zero p hp hs.le
      · exact one_ne_zero
    · refine (H.hasSum_gterm hs).congr_fun fun p => ?_
      unfold gterm
      split_ifs <;> simp
  have hsm : HasProd (fun p : Nat.Primes => if P0 ≤ (p : ℕ) then 1 else Ep c p s)
      (Dsm c P0 s) := by
    have h : HasProd (fun p : Nat.Primes => if P0 ≤ (p : ℕ) then 1 else Ep c p s)
        (∏ p ∈ smallPrimes P0, if P0 ≤ (p : ℕ) then 1 else Ep c p s) :=
      hasProd_prod_of_ne_finset_one (fun p hp => by
        rw [mem_smallPrimes, not_lt] at hp
        rw [ite_eq_left hp])
    convert h using 1
    unfold Dsm
    refine prod_congr rfl fun p hp => ?_
    rw [mem_smallPrimes] at hp
    rw [ite_eq_right (not_le.mpr hp)]
  convert hsm.mul hlg using 1
  funext p
  split_ifs <;> simp

theorem SplitHyp.differentiableOn_Dsm (H : SplitHyp K P0 c) :
    DifferentiableOn ℂ (Dsm c P0) {s | 1 / 2 < s.re} := by
  have h := DifferentiableOn.fun_finsetProd (u := smallPrimes P0)
    (f := fun p : Nat.Primes => Ep c p) (s := {s : ℂ | 1 / 2 < s.re})
    (fun p _ => differentiableOn_Ep (H.growth p p.prop) p.prop.two_le)
  exact h

theorem SplitHyp.Dsm_ne_zero_somewhere (H : SplitHyp K P0 c) :
    ∃ s₁ : ℂ, 1 / 2 < s₁.re ∧ Dsm c P0 s₁ ≠ 0 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (smallRad_pos K) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨((N + 1 : ℕ) : ℂ), by simp; linarith, ?_⟩
  unfold Dsm
  rw [prod_ne_zero_iff]
  intro p _
  have hw : ‖(((p : ℕ) : ℂ)) ^ (-(((N + 1 : ℕ) : ℂ)))‖ ≤ smallRad K := by
    rw [norm_natCast_cpow_of_pos p.prop.pos, neg_re, natCast_re, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    have h2 : (2 : ℝ) ^ N ≤ ((p : ℕ) : ℝ) ^ (N + 1) :=
      calc (2 : ℝ) ^ N ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
        _ ≤ ((p : ℕ) : ℝ) ^ (N + 1) := pow_le_pow_left₀ (by norm_num) hp2 _
    calc (((p : ℕ) : ℝ) ^ (N + 1))⁻¹ ≤ ((2 : ℝ) ^ N)⁻¹ := inv_anti₀ (by positivity) h2
      _ = (1 / 2) ^ N := by rw [one_div_pow, one_div]
      _ ≤ smallRad K := hN.le
  have hn := localValue_near_one (H.growth p p.prop) hw
  intro h
  unfold Ep at h
  rw [h, zero_sub, norm_neg, norm_one] at hn
  norm_num at hn

theorem SplitHyp.Dsm_line (H : SplitHyp K P0 c) (z : ℂ) (hz : z.re = 1) :
    AnalyticAt ℂ (Dsm c P0) z ∧ ¬ ∀ᶠ s in 𝓝 z, Dsm c P0 s = 0 := by
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have han := H.differentiableOn_Dsm.analyticOnNhd hU
  have hzU : z ∈ {s : ℂ | 1 / 2 < s.re} := by simp only [Set.mem_ofPred_eq, hz]; norm_num
  refine ⟨han z hzU, fun h0 => ?_⟩
  obtain ⟨s₁, hs₁, hne⟩ := H.Dsm_ne_zero_somewhere
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected hzU h0
  exact hne (heq hs₁)

end Split

theorem naturalBoundary_of_euler {P : ℕ → PowerSeries ℂ} {K : ℕ}
    (hg : ∀ p : ℕ, p.Prime → CoeffGrowth K (fun e => PowerSeries.coeff e (P p)))
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (eulerCoeff P) s)
    {S : Set ℝ} (hS : Dense S)
    (hlim : ∀ h ∈ S, Tendsto (fun σ : ℝ => (∑' n : ℕ, if n.Prime then
      PowerSeries.coeff 1 (P n) * Real.log n * (n : ℂ) ^ (-((σ : ℂ) + h * I)) else 0).re)
      (𝓝[>] 1) atTop) :
    NaturalBoundary (eulerCoeff P) := by
  set c : ℕ → ℕ → ℂ := fun p e => PowerSeries.coeff e (P p)
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℕ, 2 ≤ P0 ∧ 1 / (P0 : ℝ) ≤ smallRad K := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / smallRad K)
    refine ⟨n + 2, by omega, ?_⟩
    have hs := smallRad_pos K
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hs] at hn
    push_cast
    nlinarith
  have H : SplitHyp K P0 c := ⟨hg, hP0.1, hP0.2⟩
  intro s₀ hs₀ r hr ⟨f, hmero, hf⟩
  refine not_meromorphic_of_logDeriv (D := LSeries (eulerCoeff P)) (Dsm := Dsm c P0)
    (Dlg := Dlg c P0) hS (fun s hs => ?_) H.Dsm_line (fun s _ => Complex.exp_ne_zero _)
    (fun h hh => ?_) s₀ hs₀ ⟨r, hr, f, hmero s₀ (Metric.mem_ball_self hr), hf⟩
  · have h1 := eulerProduct_hasProd_lseries (fun p hp => by
      have := (hg p hp).1
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using this) (hsum s hs)
    exact h1.unique (H.hasProd_split hs)
  · have hT := hlim h hh
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _
      (-((2 ^ K * (P0 : ℝ) ^ 2 + logConst K) * logZ)) hT)
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hre : 1 < ((σ : ℂ) + h * I).re := by simpa using hσ
    have := H.re_lower hre
    linarith

end Selberg.Boundary
