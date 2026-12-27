module

public import B0141.Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter
open scoped Classical
noncomputable section

section
variable {f : ℕ → ℝ} {a L : ℝ}

def slack : ℝ := 1/1000000

theorem log_step_le_scaled (reg : HasWeightedPNT f)
    (low : ∀ᶠ n : ℕ in atTop, a * Real.log (↑(n+1:ℕ)) ≤ mertens f n) :
    ∀ᶠ n : ℕ in atTop, (n+1).Prime →
      a*(Real.log (mertens f (n+1))-Real.log (mertens f n)) ≤ scaled f (n+1) := by
  filter_upwards [low] with n ctr pr
  let p := n+1
  have pos := zero_lt_one.trans_le (reg.one p)
  have old := zero_lt_one.trans_le (reg.one n)
  have step := Real.log_le_sub_one_of_pos (div_pos pos old)
  rw [Real.log_div pos.ne' old.ne', le_sub_iff_add_le, le_div_iff₀ old] at step
  have bd : scaled f p * Real.log p = mertens f p-mertens f n := by
    rw [mertens_succ f pr, scaled]
    ring
  have nn := sub_nonneg.mpr (Real.log_le_log old (reg.mono (Nat.le_succ n)))
  have lg := Real.log_pos (by exact_mod_cast pr.one_lt : (1:ℝ) < p)
  apply le_of_mul_le_mul_right _ lg
  linarith only [step, bd, mul_le_mul_of_nonneg_right ctr nn]

theorem sum_scaled_ge (reg : HasWeightedPNT f)
    (low : ∀ᶠ n : ℕ in atTop, a * Real.log (↑(n+1:ℕ)) ≤ mertens f n) :
    ∀ᶠ w : ℕ in atTop, ∀ X ≥ w,
      a*(Real.log (mertens f X)-Real.log (mertens f w)) ≤
        ∑ p ∈ primesIoc w X, scaled f p := by
  obtain ⟨m, tail⟩ := eventually_atTop.mp (log_step_le_scaled reg low)
  filter_upwards [eventually_ge_atTop m] with w hLarge X le
  induction X, le using Nat.le_induction with
  | base => simp [primesIoc]
  | succ i le ih =>
    by_cases prime : (i+1).Prime
    · have eq : primesIoc w (i+1) = insert (i+1) (primesIoc w i) := by
        ext p
        simp only [mem_primesIoc, mem_insert]
        grind
      rw [eq, sum_insert (by rw [mem_primesIoc];omega)]
      linarith only [ih, tail i (hLarge.trans le) prime]
    have eq : primesLE (i+1) = primesLE i := by rw [primesLE_succ, ite_eq_right prime]
    unfold primesIoc mertens at *
    rw [eq]
    exact ih

theorem numeric_upper {u v : ℝ} (pu : 0 < u) (pv : 0 < v)
    (h : u ≤ 1.00001*L) (l : 0.49999*L ≤ v) :
    (1+slack)*(Real.log u-Real.log v) ≤ 0.6933 := by
  have near : u/v ≤ 2*1.00004 := (div_le_iff₀ pv).mpr (by linarith)
  have ratio := Real.log_le_log (div_pos pu pv) near
  rw [Real.log_div pu.ne' pv.ne', Real.log_mul (by norm_num) (by norm_num)] at ratio
  unfold slack
  linarith only [ratio, Real.log_two_lt_d9,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.00004)]

theorem numeric_lower {u v : ℝ} (pu : 0 < u) (pv : 0 < v)
    (h : 0.99999*L ≤ u) (l : v ≤ 0.81876*L) :
    0.1993 ≤ (1-slack)*(Real.log u-Real.log v) := by
  have near : v/u ≤ (1-0.1994/64)^64 :=
    le_trans ((div_le_iff₀ pu).mpr (by linarith : v ≤ 0.8188*u)) (by norm_num)
  have ratio := Real.log_le_log (div_pos pv pu) near
  rw [Real.log_div pv.ne' pu.ne', Real.log_pow] at ratio
  push_cast at ratio
  unfold slack
  linarith only [ratio, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1-0.1994/64)]

end

variable {b X N K z w : ℕ} {L C : ℝ} {a : ℕ → ℝ}

def IsBreak (w : ℕ) (L : ℝ) :=
  Real.log w ≤ breakRatio*L ∧ breakRatio*L ≤ Real.log (↑(w+1:ℕ))

def weightedPrimeSumIoc (a : ℕ → ℝ) (L : ℝ) (z X : ℕ) :=
  ∑ p ∈ primesIoc z X, largePrimeWeight L p * scaled a p

theorem weightedPrimeSumIoc_eq (a : ℕ → ℝ) (br : IsBreak w L) (lo : z ≤ w) (hi : w ≤ X) :
    weightedPrimeSumIoc a L z X = (mertens a X-mertens a z)/2 +
      9/80*L*(∑ p ∈ primesIoc z X, scaled a p) +
      2/5*((mertens a X-mertens a w)-breakRatio*L*(∑ p ∈ primesIoc w X, scaled a p)) := by
  have step (p) (hp : p ∈ primesIoc z X) :
      max 0 (Real.log p - breakRatio*L)*scaled a p =
      if w < p then Real.log p*scaled a p-breakRatio*L*scaled a p else 0 := by
    have pr := (mem_primesIoc.mp hp).1.pos
    split
    · rename_i h
      have l := br.2.trans (Real.log_le_log (by positivity)
        (Nat.cast_le (α:=ℝ) |>.mpr (show w+1 ≤ p from h)))
      rw [max_eq_right (sub_nonneg.mpr l), sub_mul]
    rename_i h
    have li := (Real.log_le_log (by positivity : 0 < (p:ℝ))
      (Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_gt h))).trans br.1
    rw [max_eq_left (sub_nonpos.mpr li), zero_mul]
  have area := sum_congr (s₁:=primesIoc z X) rfl step
  have eq : (primesIoc z X).filter (w < ·) = primesIoc w X := by
    ext x
    simp only [mem_filter, mem_primesIoc]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, lo.trans_lt h.2.1, h.2.2⟩, h.2.1⟩⟩
  rw [← sum_filter, eq, sum_sub_distrib, sum_log_scaled _ hi, ← mul_sum] at area
  have expand (p : ℕ) : largePrimeWeight L p * scaled a p =
      (Real.log p*scaled a p)/2 + 9/80*L*scaled a p +
        2/5*(max 0 (Real.log p-breakRatio*L)*scaled a p) := by unfold largePrimeWeight;ring
  unfold weightedPrimeSumIoc
  simp_rw [expand, sum_add_distrib, ← sum_div, ← mul_sum, sum_log_scaled a (lo.trans hi), area]

structure MertensIntervalBounds (a : ℕ → ℝ) (L : ℝ) (z w X : ℕ) : Prop where
  zLow : 0.49999*L ≤ mertens a z
  zHigh : mertens a z ≤ 0.50001*L
  wLow : 0.81874*L ≤ mertens a w
  wHigh : mertens a w ≤ 0.81876*L
  xLow : 0.99999*L ≤ mertens a X
  xHigh : mertens a X ≤ 1.00001*L
  sum_zX_le : (∑ p ∈ primesIoc z X, scaled a p) ≤ 0.6933
  sum_wX_ge : 0.1993 ≤ (∑ p ∈ primesIoc w X, scaled a p)

theorem weightedPrimeSumIoc_le (br : IsBreak w L) (lo : z ≤ w) (hi : w ≤ X) (pos : 0 ≤ L)
    (t : MertensIntervalBounds a L z w X) : weightedPrimeSumIoc a L z X ≤ 0.33525*L := by
  rw [weightedPrimeSumIoc_eq a br lo hi]
  unfold breakRatio
  linarith only [t.zLow, t.wLow, t.xHigh, mul_le_mul_of_nonneg_left t.sum_zX_le pos,
    mul_le_mul_of_nonneg_left t.sum_wX_ge pos, pos]

theorem largePrime_term_le (hb : b = 1 ∨ b = 3) (N : ℕ) (big : 3 ≤ K) (p : ℕ) (pr : p.Prime)
    (pos : 0 ≤ L)
    (low : L ≤ 2*Real.log p) :
    (∑ i ∈ range N, if i%p ∈ shiftedRoots b K N p then largePrimeWeight L p else 0) ≤
      N*(largePrimeWeight L p*scaled (rootWeight b) p)+4*Real.log p := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have r := largePrimeWeight_nonneg pos p
  have p1 := shiftedRoots_card_le hb N big pr
  have bound : largePrimeWeight L p ≤ 2*Real.log p := by
    unfold largePrimeWeight breakRatio
    rcases le_total 0 (Real.log p-131/160*L) with h|h
    · rw [max_eq_right h];linarith
    rw [max_eq_left h];linarith
  have hpc := (residueOffsets_card_le N pr.pos (shiftedRoots b K N p)).trans
    (mul_le_mul_of_nonneg_right p1 (by positivity))
  apply (mul_le_mul_of_nonneg_right hpc r).trans
  unfold scaled
  rw [show (rootWeight b p*((N:ℝ)/p+1))*largePrimeWeight L p =
    N*(largePrimeWeight L p*(rootWeight b p/p)) + rootWeight b p * largePrimeWeight L p by ring]
  exact add_le_add le_rfl
    ((mul_le_mul (rootWeight_le_two ..) bound r (by norm_num)).trans_eq (by ring))

theorem largePrimeSum_le (hb : b = 1 ∨ b = 3) (N X : ℕ) (big : 3 ≤ K) (pos : 0 ≤ L)
    (low : L ≤ 2*Real.log (↑(z+1:ℕ)))
    (bound : ∀ X : ℕ, theta (fun _ => 1) X ≤ C*X) :
    (∑ i ∈ range N, ∑ p ∈ primeDivisorsIoc b K N X z i, largePrimeWeight L p) ≤
      N*weightedPrimeSumIoc (rootWeight b) L z X + 4*(C*X) := by
  unfold primeDivisorsIoc
  simp_rw [sum_filter]
  rw [sum_comm]
  apply (sum_le_sum (s:=primesIoc z X) fun p hp =>
    largePrime_term_le hb N big _ (mem_primesIoc.mp hp).1 pos
      (low.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (Nat.cast_le (α:=ℝ) |>.mpr (show z+1 ≤ p from (mem_primesIoc.mp hp).2.1)))
        (by norm_num)))).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have high := bound X
  simp only [theta, one_mul] at high
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun p _ _ => Real.log_natCast_nonneg p)).trans high)
    (by norm_num))

def breakPoint (N : ℕ) := iroot 160 (N^131)

theorem breakPoint_bounds {N : ℕ} (big : 2 ≤ N) :
    0 < N.sqrt ∧ N.sqrt ≤ breakPoint N ∧ breakPoint N ≤ N ∧
    IsBreak (breakPoint N) (Real.log N) ∧
    2*Real.log N.sqrt ≤ Real.log N ∧ Real.log N ≤ 2*Real.log (↑(N.sqrt+1:ℕ)) := by
  have pn : 0 < N := by omega
  have ps : 1 ≤ N.sqrt := Nat.le_sqrt'.mpr pn
  have bounds := iroot_bounds (by decide : 0 < 160) (N^131)
  change breakPoint N ^ 160 ≤ _ ∧ N^131 < (breakPoint N+1)^160 at bounds
  have order : N.sqrt ≤ breakPoint N := by
    apply Nat.le_of_lt_succ
    apply (Nat.pow_lt_pow_iff_left (by decide : 160 ≠ 0)).mp
    have le := Nat.pow_le_pow_left (Nat.sqrt_le' N) 80
    rw [← pow_mul] at le
    exact (le.trans (Nat.pow_le_pow_right pn (by decide : 80 ≤ 131))).trans_lt bounds.2
  have pw : 0 < breakPoint N := ps.trans order
  have log (x y m n : ℕ) (px : 0 < x) (le : x^m ≤ y^n) :
      m*Real.log x ≤ n*Real.log y := by
    have bd := Real.log_le_log (by positivity : 0 < (x:ℝ)^m)
      (by exact_mod_cast le : (x:ℝ)^m ≤ (y:ℝ)^n)
    rwa [Real.log_pow, Real.log_pow] at bd
  have a := log _ _ _ _ pw bounds.1
  have b := log _ _ _ _ pn bounds.2.le
  have l := log _ N 2 1 ps (by rw [pow_one];exact Nat.sqrt_le' N)
  have h := log N (N.sqrt+1) 1 2 pn (by rw [pow_one];exact (Nat.lt_succ_sqrt' N).le)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at a b l h
  exact ⟨ps, order, (Nat.pow_le_pow_iff_left (by decide : 160 ≠ 0)).mp
    (bounds.1.trans (Nat.pow_le_pow_right pn (by decide))),
    ⟨by unfold breakRatio; linarith only [a], by unfold breakRatio; linarith only [b]⟩, l, h⟩

theorem eventually_mertensIntervalBounds {a : ℕ → ℝ} (reg : HasWeightedPNT a) (pk : 0 < K) :
    ∀ᶠ N : ℕ in atTop, MertensIntervalBounds a (Real.log N) N.sqrt (breakPoint N) (K*N) := by
  have law : ∀ᶠ n : ℕ in atTop,
      (1-slack)*Real.log (↑(n+1:ℕ)) ≤ mertens a n ∧ mertens a n ≤ (1+slack)*Real.log n := by
    simpa only [show 2*(slack/2)=slack by ring] using
      reg.eventually_mertens_bounds (by unfold slack;norm_num : 0 < slack/2)
          (by unfold slack;norm_num)
  obtain ⟨B, h⟩ := eventually_atTop.mp (law.and
    ((sum_scaled_le reg (law.mono fun _ k => k.2)).and
      (sum_scaled_ge reg (law.mono fun _ k => k.1))))
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (B^2), eventually_ge_atTop (2:ℕ),
    tendsto_log_nat.eventually (eventually_ge_atTop (10^6 * Real.log K))]
    with N hLarge hi big spare
  obtain ⟨ps, sw, wn, ⟨wl, wh⟩, sl, sh⟩ := breakPoint_bounds big
  have sb : B ≤ N.sqrt := Nat.le_sqrt'.mpr hi
  have pn : 0 < N := by omega
  have low : N ≤ K*N := Nat.le_mul_of_pos_left N pk
  have z := (h _ sb).1
  have w := (h _ (sb.trans sw)).1
  have y := (h _ (hLarge.trans low)).1
  have upper : Real.log (↑(K*N:ℕ)) ≤ Real.log K + Real.log N := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast pk.ne') (by exact_mod_cast pn.ne')]
  have lower := Real.log_le_log (by positivity : 0 < (N:ℝ))
    (Nat.cast_le (α:=ℝ) |>.mpr (show N ≤ K*N+1 from Nat.le_succ_of_le low))
  have lg := Real.log_natCast_nonneg N
  unfold slack at z w y
  unfold breakRatio at wl wh
  have zl : 0.49999*Real.log N ≤ mertens a N.sqrt := by linarith only [z, sh, lg]
  have wu : mertens a (breakPoint N) ≤ 0.81876*Real.log N := by linarith only [w, wl, lg]
  have yl : 0.99999*Real.log N ≤ mertens a (K*N) := by linarith only [y, lower, lg]
  have yu : mertens a (K*N) ≤ 1.00001*Real.log N := by linarith only [y, upper, spare, lg]
  have pos (i) := zero_lt_one.trans_le (reg.one i)
  exact ⟨zl, by linarith only [z, sl, lg], by linarith only [w, wh, lg], wu, yl, yu,
    ((h _ sb).2.1 (K*N) (sw.trans (wn.trans low))).trans (numeric_upper (pos _) (pos _) yu zl),
    (numeric_lower (pos _) (pos _) yl wu).trans ((h _ (sb.trans sw)).2.2 (K*N) (wn.trans low))⟩

end
end B0141
