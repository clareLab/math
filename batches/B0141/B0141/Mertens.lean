module

public import B0141.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter
open scoped Topology Classical
noncomputable section

variable {f : ℕ → ℝ} {n z y : ℕ}

def mertens (f : ℕ → ℝ) (n : ℕ) := 1 + ∑ p ∈ primesLE n, f p*Real.log p/p

def mertensError (f : ℕ → ℝ) (n : ℕ) := mertens f n - theta f n/n

structure HasWeightedPNT (f : ℕ → ℝ) : Prop where
  nn : ∀ p, 0 ≤ f p
  tendsto_theta : Tendsto (fun n : ℕ => theta f n/n) atTop (𝓝 1)

theorem mertens_succ (f : ℕ → ℝ) (hp : (n+1).Prime) :
    mertens f (n+1) = mertens f n + f (n+1)*Real.log (↑(n+1:ℕ))/(↑(n+1:ℕ):ℝ) := by
  have miss : n+1 ∉ primesLE n := fun h => (Nat.lt_succ_self _).not_ge (mem_primesLE.mp h).1
  rw [mertens, mertens, primesLE_succ, ite_eq_left hp, sum_insert miss]
  ring

theorem HasWeightedPNT.mono (h : HasWeightedPNT f) : Monotone (mertens f) := by
  intro i j le
  apply add_le_add_right
  exact sum_le_sum_of_subset_of_nonneg (primesLE_mono le) (fun p _ _ =>
    div_nonneg (mul_nonneg (h.nn p) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _))

theorem HasWeightedPNT.one (h : HasWeightedPNT f) (n : ℕ) : 1 ≤ mertens f n :=
  le_add_of_nonneg_right (sum_nonneg fun p _ =>
    div_nonneg (mul_nonneg (h.nn p) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _))

theorem mertensError_succ (f : ℕ → ℝ) (pos : 0 < n) :
    mertensError f (n+1) - mertensError f n = (theta f n/n)/(↑(n+1:ℕ):ℝ) := by
  have miss : n+1 ∉ primesLE n := fun h => (Nat.lt_succ_self _).not_ge (mem_primesLE.mp h).1
  have pn : (0:ℝ) < n := by positivity
  by_cases pr : (n+1).Prime
  · rw [mertensError, mertensError, mertens_succ _ pr, theta, theta, primesLE_succ, ite_eq_left pr,
      sum_insert miss]
    push_cast
    field_simp
    ring
  simp only [mertensError, theta, mertens, primesLE_succ, ite_eq_right pr]
  push_cast
  field_simp
  ring

theorem log_step_bounds (pos : 0 < n) :
    1/(↑(n+1:ℕ):ℝ) ≤ Real.log (↑(n+1:ℕ)) - Real.log n ∧
    Real.log (↑(n+1:ℕ)) - Real.log n ≤ 1/(n:ℝ) := by
  have pn : (0:ℝ) < n := by positivity
  have pp : (0:ℝ) < ↑(n+1:ℕ) := by positivity
  have a := Real.log_le_sub_one_of_pos (div_pos pn pp)
  have b := Real.log_le_sub_one_of_pos (div_pos pp pn)
  rw [Real.log_div pn.ne' pp.ne'] at a
  rw [Real.log_div pp.ne' pn.ne'] at b
  rw [show (n:ℝ)/↑(n+1:ℕ) = 1-1/↑(n+1:ℕ) by push_cast;field_simp;ring] at a
  rw [show (↑(n+1:ℕ):ℝ)/n = 1+1/n by push_cast;field_simp] at b
  constructor <;> linarith

theorem HasWeightedPNT.eventually_theta_div_bounds (h : HasWeightedPNT f) : ∀ᶠ n : ℕ in atTop,
    999/1000 ≤ theta f n/n ∧ theta f n/n ≤ 1001/1000 :=
  (h.tendsto_theta.eventually_const_le (by norm_num : (999:ℝ)/1000 < 1)).and
    (h.tendsto_theta.eventually_le_const (by norm_num : (1:ℝ) < 1001/1000))

theorem HasWeightedPNT.changes_at (h : HasWeightedPNT f) {ε : ℝ} (posε : 0 < ε) (small : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
    (1-ε)*(Real.log (↑(n+2:ℕ)) - Real.log (↑(n+1:ℕ))) ≤ mertensError f (n+1)-mertensError f n ∧
    mertensError f (n+1)-mertensError f n ≤ (1+ε)*(Real.log (↑(n+1:ℕ)) - Real.log n) := by
  have hRatio := (h.tendsto_theta.eventually_const_le (show 1-ε < 1 by linarith)).and
    (h.tendsto_theta.eventually_le_const (show 1 < 1+ε by linarith))
  filter_upwards [hRatio, eventually_gt_atTop 0] with n a pos
  rw [mertensError_succ _ pos]
  have p : (0:ℝ) < ↑(n+1:ℕ) := by positivity
  constructor
  · refine (mul_le_mul_of_nonneg_left (log_step_bounds (Nat.succ_pos n)).2
      (by linarith : (0:ℝ) ≤ (1-ε))).trans ?_
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right a.1 p.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_step_bounds pos).1
    (by linarith : (0:ℝ) ≤ (1+ε)))
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right a.2 p.le

theorem HasWeightedPNT.eventually_mertens_bounds (h : HasWeightedPNT f) {ε : ℝ} (p : 0 < ε)
    (small : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
    (1-2*ε) * Real.log (↑(n+1:ℕ)) ≤ mertens f n ∧ mertens f n ≤ (1+2*ε) * Real.log n := by
  obtain ⟨N, tail⟩ := eventually_atTop.mp (h.changes_at p small)
  have cmp (n : ℕ) (hn : N ≤ n) :
      (1-ε)*(Real.log (↑(n+1:ℕ)) - Real.log (↑(N+1:ℕ))) ≤ mertensError f n-mertensError f N ∧
      mertensError f n-mertensError f N ≤ (1+ε)*(Real.log n - Real.log N) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have p := tail i hi
      constructor <;> linarith only [ih, p]
  let c := |mertensError f N| + Real.log (↑(N+1:ℕ)) + 2
  filter_upwards [eventually_ge_atTop N, tendsto_log_nat.eventually (eventually_ge_atTop (c/ε)),
    h.eventually_theta_div_bounds, eventually_gt_atTop 0] with n hn high hRatio pos
  have t := cmp n hn
  have mono := Real.log_le_log (by positivity : 0 < (n:ℝ))
    (Nat.cast_le.mpr (Nat.le_succ n) : (n:ℝ) ≤ ↑(n+1:ℕ))
  have a : |mertensError f N| + Real.log (↑(N+1:ℕ)) + 2 ≤ Real.log n*ε := (div_le_iff₀ p).mp high
  have eq : mertensError f n = mertens f n - theta f n/n := rfl
  constructor <;> linarith only [t, hRatio, mono, a, eq, le_abs_self (mertensError f N),
    neg_le_abs (mertensError f N), Real.log_natCast_nonneg N, Real.log_natCast_nonneg (N+1),
    mul_le_mul_of_nonneg_right mono p.le, mul_nonneg p.le (Real.log_natCast_nonneg (N+1)),
    mul_nonneg p.le (Real.log_natCast_nonneg N)]

def rootModulus (b : ℕ) : ℕ := if b = 1 then 4 else 3

def rootWeight (b p : ℕ) : ℝ := if p ≡ 1 [MOD rootModulus b] then 2 else 0

theorem hasWeightedPNT_of_modEq {q : ℕ} [NeZero q] (tot : Nat.totient q = 2) :
    HasWeightedPNT (fun p => if p ≡ 1 [MOD q] then (2:ℝ) else 0) := by
  have t := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (Nat.coprime_one_left q)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have law := t.const_mul 2
  rw [tot] at law
  norm_num only [Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0)] at law
  refine ⟨fun p => by split <;> norm_num, law.congr ?_⟩
  intro n
  have eq : ((Ioc 0 n).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]) =
      (primesLE n).filter fun p => p ≡ 1 [MOD q] := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_primesLE]
    exact ⟨fun h => ⟨⟨h.1.2, h.2.1⟩, h.2.2⟩,
      fun h => ⟨⟨h.1.2.pos, h.1.1⟩, h.1.2, h.2⟩⟩
  simp only [Function.comp_apply, Nat.floor_natCast, eq, theta, ite_mul, zero_mul,
    ← sum_filter, ← mul_sum, mul_div_assoc]

theorem rootWeight_hasWeightedPNT {b : ℕ} (hb : b = 1 ∨ b = 3) : HasWeightedPNT (rootWeight b) := by
  rcases hb with rfl|rfl
  · have eq : rootWeight 1 = fun p => if p ≡ 1 [MOD 4] then (2:ℝ) else 0 := by
      funext p
      simp [rootWeight, rootModulus]
    rw [eq]
    exact hasWeightedPNT_of_modEq (by decide)
  · have eq : rootWeight 3 = fun p => if p ≡ 1 [MOD 3] then (2:ℝ) else 0 := by
      funext p
      simp [rootWeight, rootModulus]
    rw [eq]
    exact hasWeightedPNT_of_modEq (by decide)

theorem rootWeight_nonneg (b p : ℕ) : 0 ≤ rootWeight b p := by
  unfold rootWeight
  split <;> norm_num

theorem rootWeight_le_two (b p : ℕ) : rootWeight b p ≤ 2 := by
  unfold rootWeight
  split <;> norm_num

def scaled (f : ℕ → ℝ) (p : ℕ) := f p / p

theorem scaled_le_log_step {c : ℝ} (reg : HasWeightedPNT f)
    (fast : ∀ᶠ n : ℕ in atTop, mertens f n ≤ c * Real.log n) :
    ∀ᶠ n : ℕ in atTop, (n+1).Prime →
      scaled f (n+1) ≤ c*(Real.log (mertens f (n+1))-Real.log (mertens f n)) := by
  obtain ⟨m, tail⟩ := eventually_atTop.mp fast
  filter_upwards [eventually_ge_atTop m] with n hLarge
  intro pr
  let p := n+1
  have pc := zero_lt_one.trans_le (reg.one p)
  have old := zero_lt_one.trans_le (reg.one n)
  have bd := Real.log_le_sub_one_of_pos (div_pos old pc)
  rw [Real.log_div old.ne' pc.ne'] at bd
  have jump : mertens f p-mertens f n ≤
      (Real.log (mertens f p)-Real.log (mertens f n))*mertens f p := by
    linarith only [(le_div_iff₀ pc).mp (show Real.log (mertens f n)-Real.log (mertens f p)+1 ≤
      mertens f n / mertens f p by linarith only [bd])]
  have delta : scaled f p * Real.log p = mertens f p-mertens f n := by
    rw [mertens_succ f pr, scaled]
    ring
  have nn := sub_nonneg.mpr (Real.log_le_log old (reg.mono (Nat.le_succ n)))
  have lg := Real.log_pos (by exact_mod_cast pr.one_lt : (1:ℝ) < p)
  apply le_of_mul_le_mul_right _ lg
  change scaled f p * Real.log p ≤ c*(Real.log (mertens f p)-Real.log (mertens f n))*_
  linarith only [delta, jump, mul_le_mul_of_nonneg_left (tail p (by unfold p;omega)) nn]

theorem sum_scaled_le {c : ℝ} (reg : HasWeightedPNT f)
    (fast : ∀ᶠ n : ℕ in atTop, mertens f n ≤ c * Real.log n) :
    ∀ᶠ z : ℕ in atTop, ∀ y ≥ z, ∑ p ∈ primesIoc z y, scaled f p ≤
       c*(Real.log (mertens f y)-Real.log (mertens f z)) := by
  obtain ⟨m, tail⟩ := eventually_atTop.mp (scaled_le_log_step reg fast)
  filter_upwards [eventually_ge_atTop m] with z hLarge
  intro y le
  induction y, le using Nat.le_induction with
  | base => simp [primesIoc]
  | succ i le ih =>
    by_cases prime : (i+1).Prime
    · have eq : primesIoc z (i+1) = insert (i+1) (primesIoc z i) := by
        ext x
        simp only [mem_primesIoc, mem_insert]
        grind
      rw [eq, sum_insert (by rw [mem_primesIoc];omega)]
      linarith only [ih, tail i (hLarge.trans le) prime]
    have eq : primesLE (i+1) = primesLE i := by rw [primesLE_succ, ite_eq_right prime]
    unfold primesIoc mertens at *
    rw [eq]
    exact ih

theorem sum_log_scaled (f : ℕ → ℝ) (le : z ≤ y) :
    ∑ p ∈ primesIoc z y, Real.log p * scaled f p = mertens f y - mertens f z := by
  unfold primesIoc mertens scaled
  rw [sum_sdiff_eq_sub (primesLE_mono le)]
  simp_rw [← mul_div_assoc, mul_comm (Real.log _)]
  ring

end
end B0141
