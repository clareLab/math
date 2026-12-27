module

public import B0141.PrimeSums
public import B0141.MaximumPrinciple
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Filter
open scoped Classical Topology
noncomputable section

def massDeficit (w v : ℝ) : ℝ :=
  1 - selbergMass (sieveSet localDensity ⌈w⌉₊) localDensity (w ^ v)

def limitDeficit (v : ℝ) : ℝ := limsup (fun w => massDeficit w v) atTop

def gridPoint (k : ℕ) : ℝ := gridScaled k / 100

theorem density_prop (n : ℕ) : ∀ q ∈ sieveSet localDensity n,
    0 ≤ localDensity q ∧ localDensity q < 1 :=
  sieveSet_prop (fun _ h => localDensity_lt_one h) n

theorem massDeficit_nonneg (w v : ℝ) : 0 ≤ massDeficit w v := by
  unfold massDeficit
  linarith [selbergMass_le_one (density_prop ⌈w⌉₊) (w ^ v)]

theorem massDeficit_le_one (w v : ℝ) : massDeficit w v ≤ 1 := by
  unfold massDeficit
  linarith [selbergMass_nonneg (density_prop ⌈w⌉₊) (w ^ v)]

theorem massDeficit_anti {w v v' : ℝ} (hw : 1 ≤ w) (h : v ≤ v') :
    massDeficit w v' ≤ massDeficit w v := by
  unfold massDeficit
  linarith [selbergMass_mono (density_prop ⌈w⌉₊) (Real.rpow_le_rpow_of_exponent_le hw h)]

theorem bounded_massDeficit (v : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun w => massDeficit w v) :=
  isBoundedUnder_of ⟨1, fun w => massDeficit_le_one w v⟩

theorem cobounded_massDeficit (v : ℝ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun w => massDeficit w v) :=
  isCoboundedUnder_le_of_le atTop (fun w => massDeficit_nonneg w v)

theorem limitDeficit_le_of_eventually {v c : ℝ} (h : ∀ᶠ w in atTop, massDeficit w v ≤ c) :
    limitDeficit v ≤ c :=
  limsup_le_of_le (cobounded_massDeficit v) h

theorem eventually_massDeficit_lt {v c : ℝ} (h : limitDeficit v < c) :
    ∀ᶠ w in atTop, massDeficit w v < c :=
  eventually_lt_of_limsup_lt h (bounded_massDeficit v)

theorem limitDeficit_le_one (v : ℝ) : limitDeficit v ≤ 1 :=
  limitDeficit_le_of_eventually (Eventually.of_forall fun w => massDeficit_le_one w v)

theorem limitDeficit_nonneg (v : ℝ) : 0 ≤ limitDeficit v :=
  le_limsup_of_frequently_le (Frequently.of_forall fun w => massDeficit_nonneg w v)
    (bounded_massDeficit v)

theorem limitDeficit_anti {v v' : ℝ} (h : v ≤ v') : limitDeficit v' ≤ limitDeficit v := by
  refine limsup_le_limsup ?_ (cobounded_massDeficit v') (bounded_massDeficit v)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with w hw
  exact massDeficit_anti hw h

theorem ceil_sub_one_le {w : ℝ} (hw : 0 ≤ w) : ((⌈w⌉₊ - 1 : ℕ) : ℝ) ≤ w := by
  rcases Nat.eq_zero_or_pos ⌈w⌉₊ with h | h
  · rw [h]
    simpa using hw
  · rw [Nat.cast_sub h, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hw]

theorem sum_sieveSet_log_le : ∀ᶠ w : ℝ in atTop,
    ∑ q ∈ sieveSet localDensity ⌈w⌉₊, localDensity q * Real.log q ≤ 2.01 * Real.log w := by
  have t : Tendsto (fun w : ℝ => ⌈w⌉₊ - 1) atTop atTop := by
    simpa using tendsto_ceil_rpow (α := 1) one_pos
  filter_upwards [t.eventually (sum_localDensity_mul_log_le (by norm_num : (0:ℝ) < 0.01)),
    eventually_ge_atTop (2:ℝ)] with w h hw
  have sub : sieveSet localDensity ⌈w⌉₊ ⊆ Nat.primesLE (⌈w⌉₊ - 1) := by
    intro q hq
    obtain ⟨lt, pr, _⟩ := mem_sieveSet.mp hq
    exact Nat.mem_primesLE.mpr ⟨by omega, pr⟩
  have le1 := sum_le_sum_of_subset_of_nonneg sub fun q _ _ =>
    mul_nonneg (localDensity_nonneg q) (Real.log_natCast_nonneg q)
  have c1 : 1 ≤ ⌈w⌉₊ - 1 := by
    have : (2:ℝ) ≤ ⌈w⌉₊ := hw.trans (Nat.le_ceil w)
    have : 2 ≤ ⌈w⌉₊ := by exact_mod_cast this
    omega
  have lw : Real.log ((⌈w⌉₊ - 1 : ℕ) : ℝ) ≤ Real.log w :=
    Real.log_le_log (by exact_mod_cast c1) (ceil_sub_one_le (by linarith))
  have l0 := Real.log_natCast_nonneg (⌈w⌉₊ - 1)
  nlinarith

theorem massDeficit_le_exp : ∀ᶠ w : ℝ in atTop, ∀ v : ℝ,
    massDeficit w v ≤ Real.exp (-v + 2.01 * Real.exp 1) := by
  filter_upwards [sum_sieveSet_log_le, eventually_gt_atTop (1:ℝ)] with w hs hw v
  have b := one_sub_selbergMass_le_exp (density_prop ⌈w⌉₊) (sieveSet_pos ⌈w⌉₊) (c := 1) hw
    zero_le_one (fun q hq => Nat.lt_ceil.mp (mem_sieveSet.mp hq).1) hs
    (Real.rpow_pos_of_pos (by linarith) v)
  have e : (1:ℝ) * Real.log (w ^ v) / Real.log w = v := by
    rw [Real.log_rpow (by linarith), one_mul, mul_div_assoc, div_self (Real.log_pos hw).ne',
      mul_one]
  have e2 : (1:ℝ) * Real.exp 1 * 2.01 = 2.01 * Real.exp 1 := by ring
  rw [e, e2] at b
  exact b

theorem exp_bound_sixteen : Real.exp (-16 + 2.01 * Real.exp 1) ≤ 3 / 10 ^ 5 := by
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_one_gt_d9
  have step : Real.exp (-16 + 2.01 * Real.exp 1) ≤ Real.exp (-10.53) :=
    Real.exp_le_exp.mpr (by linarith)
  have big : 33334 ≤ Real.exp 10.53 := by
    have h1 : Real.exp 10 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : 1.265 ≤ Real.exp 0.265 := by linarith [Real.add_one_le_exp (0.265:ℝ)]
    have h3 : Real.exp 0.53 = Real.exp 0.265 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp 10.53 = Real.exp 10 * Real.exp 0.53 := by
      rw [← Real.exp_add]; norm_num
    have p10 : (2.7182818283:ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) e2.le 10
    have p2 : (1.265:ℝ) ^ 2 ≤ Real.exp 0.265 ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    rw [h4, h1, h3]
    have : (33334:ℝ) ≤ 2.7182818283 ^ 10 * 1.265 ^ 2 := by norm_num
    nlinarith [pow_pos (Real.exp_pos 1) 10, pow_pos (Real.exp_pos 0.265) 2]
  have : Real.exp (-10.53) = (Real.exp 10.53)⁻¹ := by rw [← Real.exp_neg]
  rw [this] at step
  refine step.trans ?_
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem limitDeficit_le_of_sixteen {v : ℝ} (hv : 16 ≤ v) : limitDeficit v ≤ 3 / 10 ^ 5 := by
  refine limitDeficit_le_of_eventually ?_
  filter_upwards [massDeficit_le_exp] with w h
  refine (h v).trans ((Real.exp_le_exp.mpr (by linarith)).trans exp_bound_sixteen)

theorem gridPoint_gridFloor_le {p q : ℕ} (hq : 0 < q) (_hp : p ≤ 16 * q) :
    gridPoint (gridFloor p q) ≤ (p : ℝ) / q := by
  have qr : (0:ℝ) < q := by exact_mod_cast hq
  unfold gridPoint gridFloor gridScaled
  rw [div_le_div_iff₀ (by norm_num) qr]
  split_ifs with h1 h2 h2
  · have : 100 * p / q * q ≤ 100 * p := Nat.div_mul_le_self _ _
    have c : ((100 * p / q : ℕ) : ℝ) * q ≤ (p : ℝ) * 100 := by
      have : ((100 * p / q * q : ℕ) : ℝ) ≤ ((100 * p : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    exact c
  · exact absurd (Nat.div_le_of_le_mul (by omega)) h2
  · have m : (20 * p - 100 * q) / q * q ≤ 20 * p - 100 * q := Nat.div_mul_le_self _ _
    have c5 : 5 * q < p := by omega
    have e : 500 + (20 * p - 100 * q) / q ≤ 500 := h2
    have z : (20 * p - 100 * q) / q = 0 := by
      generalize (20 * p - 100 * q) / q = k at e ⊢
      omega
    rw [z]
    push_cast
    have : (5:ℝ) * q < p := by exact_mod_cast c5
    linarith
  · have m : (20 * p - 100 * q) / q * q ≤ 20 * p - 100 * q := Nat.div_mul_le_self _ _
    have c5 : 5 * q < p := by omega
    set k := (20 * p - 100 * q) / q
    have e : 5 * (500 + k) - 2000 = 500 + 5 * k := by omega
    rw [e]
    have m' : (k : ℝ) * q ≤ 20 * p - 100 * q := by
      have : ((k * q : ℕ) : ℝ) ≤ ((20 * p - 100 * q : ℕ) : ℝ) := by exact_mod_cast m
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
    push_cast
    linarith [m']

theorem limitDeficit_le_realBounded {p q : ℕ} (hq : 0 < q) :
    limitDeficit ((p : ℝ) / q) ≤ realBounded (fun k => limitDeficit (gridPoint k)) p q := by
  unfold realBounded
  split_ifs with h
  · exact limitDeficit_anti (gridPoint_gridFloor_le hq h)
  · push Not at h
    refine limitDeficit_le_of_sixteen ?_
    rw [le_div_iff₀ (by exact_mod_cast hq)]
    have : ((16 * q : ℕ) : ℝ) < p := by exact_mod_cast h
    push_cast at this
    linarith

theorem sum_Ico_blocks (F : ℕ → ℝ) (c : ℕ → ℕ) (hc : Monotone c) (K : ℕ) :
    ∑ p ∈ (Ico (c 0) (c K)).filter Nat.Prime, F p =
      ∑ i ∈ range K, ∑ p ∈ (Ico (c i) (c (i + 1))).filter Nat.Prime, F p := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← ih]
    simp only [sum_filter]
    exact (sum_Ico_consecutive _ (hc (Nat.zero_le K)) (hc (Nat.le_succ K))).symm

def gridCeil (k : ℕ) (w : ℝ) : ℕ := ⌈w ^ ((k : ℝ) / 100)⌉₊

theorem gridCeil_hundred (w : ℝ) : gridCeil 100 w = ⌈w⌉₊ := by
  simp [gridCeil]

theorem gridCeil_mono {w : ℝ} (hw : 1 ≤ w) {k l : ℕ} (h : k ≤ l) :
    gridCeil k w ≤ gridCeil l w :=
  ceil_rpow_mono (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)) hw

theorem tendsto_gridCeil_product {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 100) :
    Tendsto (fun w => intervalProduct localDensity (gridCeil k w) ⌈w⌉₊) atTop
      (𝓝 (((k : ℝ) / 100) ^ 2)) := by
  rcases lt_or_eq_of_le h2 with h | h
  · have t := tendsto_intervalProduct (α := (k : ℝ) / 100) (β := 1) (by positivity)
      (by rw [div_lt_one (by norm_num)]; exact_mod_cast h)
    simpa [gridCeil, Real.rpow_one] using t
  · subst h
    simp [gridCeil_hundred, intervalProduct_self]

theorem limitDeficit_recursion {s : ℕ} (hs : 0 < s) :
    limitDeficit ((s : ℝ) / 100) ≤ (4 * limitDeficit ((s : ℝ) / 2) +
      ∑ i ∈ range 98, (2 * i + 5 : ℝ) * limitDeficit ((s : ℝ) / (i + 3) - 1)) / 10 ^ 4 := by
  set E0 := limitDeficit ((s : ℝ) / 2) with hE0
  set Ei := fun i : ℕ => limitDeficit ((s : ℝ) / (i + 3) - 1) with hEi
  have sr : (0:ℝ) < s := by exact_mod_cast hs
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set e := ε / 2 with he
  have e0 : 0 < e := by positivity
  have t2 : Tendsto (fun w : ℝ => w ^ (((2:ℕ):ℝ) / 100)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h0 : ∀ᶠ w : ℝ in atTop, massDeficit (w ^ (((2:ℕ):ℝ) / 100)) ((s:ℝ) / 2) < E0 + e :=
    t2.eventually (eventually_massDeficit_lt (by linarith))
  have hi : ∀ i ∈ range 98, ∀ᶠ y : ℝ in atTop,
      massDeficit y ((s:ℝ) / (i + 3) - 1) < Ei i + e :=
    fun i _ => eventually_massDeficit_lt (by simp only [hEi]; linarith)
  obtain ⟨W, hW⟩ := eventually_atTop.mp ((eventually_all_finset (range 98)).mpr hi)
  have hW' : ∀ᶠ w : ℝ in atTop, W ≤ w ^ (((2:ℕ):ℝ) / 100) := t2.eventually (eventually_ge_atTop W)
  set L := (((2:ℕ):ℝ) / 100) ^ 2 * (E0 + e) + ∑ i ∈ range 98,
    ((((i + 3 : ℕ) : ℝ) / 100) ^ 2 - (((i + 2 : ℕ) : ℝ) / 100) ^ 2) * (Ei i + e) with hLdef
  set f := fun w : ℝ => intervalProduct localDensity (gridCeil 2 w) ⌈w⌉₊ * (E0 + e) +
    ∑ i ∈ range 98, (intervalProduct localDensity (gridCeil (i + 3) w) ⌈w⌉₊ -
      intervalProduct localDensity (gridCeil (i + 2) w) ⌈w⌉₊) * (Ei i + e) with hf
  have tf : Tendsto f atTop (𝓝 L) := by
    refine ((tendsto_gridCeil_product (by norm_num) (by norm_num)).mul_const _).add
      (tendsto_finsetSum _ fun i hi => ?_)
    have hi' := mem_range.mp hi
    exact ((tendsto_gridCeil_product (by omega) (by omega)).sub
      (tendsto_gridCeil_product (by omega) (by omega))).mul_const _
  have hL : L = (4 * E0 + ∑ i ∈ range 98, (2 * i + 5 : ℝ) * Ei i) / 10 ^ 4 + e := by
    have s98 : ∑ i ∈ range 98, (2 * (i:ℝ) + 5) = 9996 := by
      have : ∑ i ∈ range 98, (2 * i + 5) = 9996 := by decide
      have c := congrArg (Nat.cast : ℕ → ℝ) this
      push_cast at c
      exact c
    have term : ∀ i ∈ range 98, ((((i + 3 : ℕ) : ℝ) / 100) ^ 2 - (((i + 2 : ℕ) : ℝ) / 100) ^ 2) *
        (Ei i + e) = (2 * i + 5 : ℝ) * Ei i / 10 ^ 4 + e * ((2 * i + 5 : ℝ) / 10 ^ 4) := by
      intro i _
      push_cast
      ring
    rw [hLdef, sum_congr rfl term, sum_add_distrib, ← mul_sum, ← sum_div, ← sum_div, s98]
    push_cast
    ring
  have main : ∀ᶠ w : ℝ in atTop, massDeficit w ((s:ℝ) / 100) ≤ f w := by
    filter_upwards [h0, hW', eventually_ge_atTop (1:ℝ)] with w h0w hWw hw
    have w0 : (0:ℝ) < w := by linarith
    set n := ⌈w⌉₊ with hn
    have mono : Monotone fun i => gridCeil (i + 2) w := fun k l h => gridCeil_mono hw (by omega)
    have top : gridCeil (98 + 2) w = n := gridCeil_hundred w
    have b2n : gridCeil 2 w ≤ n := top ▸ mono (Nat.zero_le 98)
    have unroll := one_sub_selbergMass_unroll (g := localDensity) localDensity_nonneg
      (fun _ h => localDensity_lt_one h) b2n (w ^ ((s:ℝ) / 100))
    have blocks := sum_Ico_blocks (fun p =>
      localDensity p * intervalProduct localDensity (p + 1) n *
      (1 - selbergMass (sieveSet localDensity p) localDensity (w ^ ((s:ℝ) / 100) / p)))
      (fun i => gridCeil (i + 2) w) mono 98
    simp only [top] at blocks
    have first : 1 - selbergMass (sieveSet localDensity (gridCeil 2 w)) localDensity
        (w ^ ((s:ℝ) / 100)) = massDeficit (w ^ (((2:ℕ):ℝ) / 100)) ((s:ℝ) / 2) := by
      unfold massDeficit
      rw [← Real.rpow_mul w0.le]
      congr 2
      push_cast
      ring_nf
    have ipn := intervalProduct_nonneg (g := localDensity) (fun _ h => localDensity_lt_one h)
    have block : ∀ i ∈ range 98, ∑ p ∈ (Ico (gridCeil (i + 2) w) (gridCeil (i + 1 + 2) w)).filter
        Nat.Prime, localDensity p * intervalProduct localDensity (p + 1) n *
          (1 - selbergMass (sieveSet localDensity p) localDensity (w ^ ((s:ℝ) / 100) / p)) ≤
        (intervalProduct localDensity (gridCeil (i + 3) w) n -
          intervalProduct localDensity (gridCeil (i + 2) w) n) * (Ei i + e) := by
      intro i hi
      have hi' := mem_range.mp hi
      have up : gridCeil (i + 3) w ≤ n := by
        rw [← top]; exact gridCeil_mono hw (by omega)
      rw [← sum_mul_intervalProduct (fun _ h => localDensity_lt_one h)
        (gridCeil_mono hw (by omega : i + 2 ≤ i + 3)) up, sum_mul]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpI, pr⟩ := mem_filter.mp hp
      obtain ⟨lo, hi2⟩ := mem_Ico.mp hpI
      have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
      have wgt : 0 ≤ localDensity p * intervalProduct localDensity (p + 1) n :=
        mul_nonneg (localDensity_nonneg p) (ipn _ _)
      refine mul_le_mul_of_nonneg_left ?_ wgt
      have plt : (p:ℝ) < w ^ (((i + 3 : ℕ) : ℝ) / 100) := Nat.lt_ceil.mp hi2
      have pow_le : (p:ℝ) ^ ((s:ℝ) / (i + 3)) ≤ w ^ ((s:ℝ) / 100) := by
        calc (p:ℝ) ^ ((s:ℝ) / (i + 3)) ≤ (w ^ (((i + 3 : ℕ) : ℝ) / 100)) ^ ((s:ℝ) / (i + 3)) :=
              Real.rpow_le_rpow pp.le plt.le (by positivity)
          _ = w ^ ((s:ℝ) / 100) := by
              rw [← Real.rpow_mul w0.le]
              congr 1
              push_cast
              field_simp
      have arg : (p:ℝ) ^ ((s:ℝ) / (i + 3) - 1) ≤ w ^ ((s:ℝ) / 100) / p := by
        rw [Real.rpow_sub_one pp.ne']
        exact div_le_div_of_nonneg_right pow_le pp.le
      have m := selbergMass_mono (density_prop p) arg
      have pW : W ≤ (p:ℝ) := by
        have a : w ^ (((2:ℕ):ℝ) / 100) ≤ gridCeil 2 w := Nat.le_ceil _
        have b : gridCeil 2 w ≤ gridCeil (i + 2) w := gridCeil_mono hw (by omega)
        have c : ((gridCeil (i + 2) w : ℕ) : ℝ) ≤ p := by exact_mod_cast lo
        have b' : ((gridCeil 2 w : ℕ) : ℝ) ≤ gridCeil (i + 2) w := by exact_mod_cast b
        linarith
      have d := hW p pW i hi
      have md : massDeficit p ((s:ℝ) / (i + 3) - 1) =
          1 - selbergMass (sieveSet localDensity p) localDensity
            ((p:ℝ) ^ ((s:ℝ) / (i + 3) - 1)) := by
        simp [massDeficit]
      linarith
    have firstb : intervalProduct localDensity (gridCeil 2 w) n *
        (1 - selbergMass (sieveSet localDensity (gridCeil 2 w)) localDensity (w ^ ((s:ℝ) / 100))) ≤
        intervalProduct localDensity (gridCeil 2 w) n * (E0 + e) := by
      rw [first]
      exact mul_le_mul_of_nonneg_left h0w.le (ipn _ _)
    have md : massDeficit w ((s:ℝ) / 100) =
        1 - selbergMass (sieveSet localDensity n) localDensity (w ^ ((s:ℝ) / 100)) := rfl
    rw [md, unroll, blocks]
    simp only [hf]
    have bs := sum_le_sum block
    simp only [show ∀ i : ℕ, i + 1 + 2 = i + 3 from fun i => by ring] at bs
    linarith
  have fin : ∀ᶠ w : ℝ in atTop, massDeficit w ((s:ℝ) / 100) ≤ L + e := by
    filter_upwards [main, tf.eventually (gt_mem_nhds (by linarith : L < L + e))] with w a b
    linarith
  have := limitDeficit_le_of_eventually fin
  rw [hL] at this
  linarith

theorem limitDeficit_grid_recursion {j : ℕ} (h1 : 1 ≤ j) :
    limitDeficit (gridPoint j) ≤ realRecursion (fun k => limitDeficit (gridPoint k)) j := by
  have hs : 0 < gridScaled j := by unfold gridScaled; split_ifs <;> omega
  have r := limitDeficit_recursion hs
  unfold realRecursion
  refine r.trans ?_
  have first : limitDeficit ((gridScaled j : ℝ) / 2) ≤
      realBounded (fun k => limitDeficit (gridPoint k)) (gridScaled j) 2 := by
    have := limitDeficit_le_realBounded (p := gridScaled j) (q := 2) (by norm_num)
    simpa using this
  have rest : ∀ i ∈ range 98, (2 * i + 5 : ℝ) * limitDeficit ((gridScaled j : ℝ) / (i + 3) - 1) ≤
      (2 * i + 5 : ℝ) * (if gridScaled j ≤ i + 3 then 1 else
        realBounded (fun k => limitDeficit (gridPoint k)) (gridScaled j - (i + 3)) (i + 3)) := by
    intro i _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with h
    · exact limitDeficit_le_one _
    · have := limitDeficit_le_realBounded (p := gridScaled j - (i + 3)) (q := i + 3) (by omega)
      have e : (((gridScaled j - (i + 3) : ℕ) : ℝ) / ((i + 3 : ℕ) : ℝ)) =
          (gridScaled j : ℝ) / (i + 3) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        field_simp
      rw [e] at this
      exact this
  gcongr ?_ / _
  have := sum_le_sum rest
  linarith

theorem limitDeficit_le_deficit {j : ℕ} (hj : j ≤ 720) : limitDeficit (gridPoint j) ≤ deficit j :=
  maximum_principle (fun k => limitDeficit (gridPoint k)) (limitDeficit_le_one _)
    (fun _ h1 _ => limitDeficit_grid_recursion h1) j hj

theorem eventually_massDeficit_lt_deficit {j : ℕ} (hj : j ≤ 720) {v : ℝ} (hv : gridPoint j ≤ v)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ w : ℝ in atTop, massDeficit w v < deficit j + ε :=
  eventually_massDeficit_lt (by linarith [limitDeficit_anti hv, limitDeficit_le_deficit hj])

end
end B0141
