module

public import B0141.SiftedLowerBound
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

def logWeight (N p : ℕ) : ℝ := 48 / 5 * Real.log (siftingLimit N) - Real.log p

def factorWeight (N i : ℕ) : ℝ :=
  ∑ p ∈ (Ico (siftingBound N) ⌈siftingLimit N ^ ((48:ℝ) / 5)⌉₊).filter
    (fun p => p.Prime ∧ p ∣ value 1 N i * value 3 N i), logWeight N p

def upperQuotient (N p : ℕ) : ℝ :=
  localDensity p /
    selbergMass (sieveSet localDensity (siftingBound N)) localDensity (sieveLevel N p)

def upperExponent (j : ℕ) : ℝ := ((50 + j : ℕ) : ℝ) / 50

theorem block_upperQuotient {b b' v r S : ℝ} (hb : 0 < b) (hbb' : b < b') (hb' : b' < 11)
    (hbk : b ≤ 48 / 5) (hv0 : 0 ≤ v) (hv : v < (11 - b') / 2)
    (hd : ∀ᶠ w : ℝ in atTop, massDeficit w v < 1 - 1 / r) (hr : 0 < r)
    (hS : 2 * Real.log (b' / b) < S) :
    ∀ᶠ N : ℕ in atTop,
      ∑ p ∈ (Ico ⌈siftingLimit N ^ b⌉₊ ⌈siftingLimit N ^ b'⌉₊).filter Nat.Prime,
        logWeight N p * upperQuotient N p ≤
      (48 / 5 - b) * Real.log (siftingLimit N) * r * S := by
  have t := (tendsto_sum_localDensity hb hbb').comp tendsto_siftingLimit
  filter_upwards [t.eventually (gt_mem_nhds hS), tendsto_siftingLimit.eventually hd,
    eventually_level_ratio_limit (hb.trans hbb') hb' hv0 hv, eventually_sifting_bounds]
    with N hsum hdN hlev hbd
  obtain ⟨h3, hL, hz, -, -, -, -⟩ := hbd
  simp only [Function.comp_apply] at hsum
  set z := siftingLimit N
  have lz : 0 < Real.log z := Real.log_pos (by linarith)
  have term : ∀ p ∈ (Ico ⌈z ^ b⌉₊ ⌈z ^ b'⌉₊).filter Nat.Prime,
      logWeight N p * upperQuotient N p ≤ (48 / 5 - b) * Real.log z * r * localDensity p := by
    intro p hp
    obtain ⟨hpI, pr⟩ := mem_filter.mp hp
    obtain ⟨hpa, hpb⟩ := mem_Ico.mp hpI
    obtain ⟨xi1, hvu⟩ := hlev p pr.one_lt.le (Nat.lt_ceil.mp hpb)
    have Q := selbergMass_eq_one_sub (w := z) (ξ := sieveLevel N p) (by linarith) (by linarith)
    set m := massDeficit z (Real.log (sieveLevel N p) / Real.log z)
    have mv := massDeficit_anti (w := z) (by linarith) hvu
    have m1 : m < 1 - 1 / r := mv.trans_lt hdN
    have Qr : 1 / r < 1 - m := by linarith
    have Q0 : 0 < 1 - m := lt_trans (by positivity) Qr
    have uq : upperQuotient N p ≤ localDensity p * r := by
      unfold upperQuotient
      rw [show siftingBound N = ⌈z⌉₊ from rfl, Q, div_le_iff₀ Q0]
      have g0 := localDensity_nonneg p
      have : 1 ≤ r * (1 - m) := by
        rw [div_lt_iff₀ hr] at Qr
        linarith
      nlinarith
    have uq0 : 0 ≤ upperQuotient N p := by
      unfold upperQuotient
      rw [show siftingBound N = ⌈z⌉₊ from rfl, Q]
      exact div_nonneg (localDensity_nonneg p) Q0.le
    have lp : b * Real.log z ≤ Real.log p := by
      have pz : z ^ b ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hpa)
      have := Real.log_le_log (by positivity) pz
      rwa [Real.log_rpow (by linarith)] at this
    have lw : logWeight N p ≤ (48 / 5 - b) * Real.log z := by
      unfold logWeight
      linarith
    have kb : 0 ≤ (48 / 5 - b) * Real.log z := mul_nonneg (by linarith) lz.le
    calc logWeight N p * upperQuotient N p ≤ (48 / 5 - b) * Real.log z * upperQuotient N p :=
          mul_le_mul_of_nonneg_right lw uq0
      _ ≤ (48 / 5 - b) * Real.log z * (localDensity p * r) := mul_le_mul_of_nonneg_left uq kb
      _ = (48 / 5 - b) * Real.log z * r * localDensity p := by ring
  refine (sum_le_sum term).trans ?_
  rw [← mul_sum]
  have kb : 0 ≤ (48 / 5 - b) * Real.log z * r :=
    mul_nonneg (mul_nonneg (by linarith) lz.le) hr.le
  exact mul_le_mul_of_nonneg_left hsum.le kb

theorem upperExponent_pos (j : ℕ) : 0 < upperExponent j := by
  unfold upperExponent
  positivity

theorem upperExponent_lt (j : ℕ) : upperExponent j < upperExponent (j + 1) := by
  unfold upperExponent
  gcongr
  omega

theorem upperLevel_spec {j : ℕ} (hj : j < 430) :
    gridPoint (498 - j) < (11 - upperExponent (j + 1)) / 2 ∧
    ∀ᶠ w : ℝ in atTop, massDeficit w (gridPoint (498 - j)) <
      1 - 1 / ((upperRatio j : ℝ) / 10^6) := by
  have spec := upperRatio_spec j hj
  have hD : deficitBound (498 - j) ≤ 10^18 := by
    by_contra hc
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at spec
    omega
  have gp : gridPoint (498 - j) = ((498 - j : ℕ) : ℝ) / 100 := by
    unfold gridPoint gridScaled
    rw [ite_eq_left (by omega)]
  constructor
  · rw [gp, Nat.cast_sub (by omega)]
    unfold upperExponent
    push_cast
    nlinarith
  · have R0 : (0:ℝ) < upperRatio j := by
      have : 0 < upperRatio j := by unfold upperRatio; exact Nat.succ_pos _
      exact_mod_cast this
    have ε0 : 0 < 1 - 1 / ((upperRatio j : ℝ) / 10^6) - deficit (498 - j) := by
      unfold deficit
      have h' : (10^24 : ℝ) < upperRatio j * (10^18 - deficitBound (498 - j)) := by
        have := (Nat.cast_lt (α := ℝ)).mpr spec
        rw [Nat.cast_mul, Nat.cast_sub hD] at this
        push_cast at this
        norm_num
        linarith
      rw [one_div_div]
      have : (10^6 : ℝ) / upperRatio j < 1 - (deficitBound (498 - j) : ℝ) / 10^18 := by
        rw [div_lt_iff₀ R0]
        nlinarith
      linarith
    filter_upwards [eventually_massDeficit_lt_deficit (by omega : 498 - j ≤ 720) le_rfl ε0]
      with w hw
    linarith

theorem two_log_lt (j : ℕ) :
    2 * Real.log (upperExponent (j + 1) / upperExponent j) < 2 / ((50 + j : ℕ) : ℝ) := by
  have e : upperExponent (j + 1) / upperExponent j = 1 + 1 / ((50 + j : ℕ) : ℝ) := by
    unfold upperExponent
    push_cast
    field_simp
    ring
  rw [e]
  have pos : (0:ℝ) < 1 / ((50 + j : ℕ) : ℝ) := by positivity
  have l := Real.log_lt_sub_one_of_pos (by linarith : (0:ℝ) < 1 + 1 / ((50 + j : ℕ) : ℝ))
    (by linarith)
  have : 2 / ((50 + j : ℕ) : ℝ) = 2 * (1 / ((50 + j : ℕ) : ℝ)) := by ring
  rw [this]
  linarith

theorem upper_weight_le (j : ℕ) (hj : j < 430) :
    (48 / 5 - upperExponent j) * (2 / ((50 + j : ℕ) : ℝ)) ≤ (upperWeight j : ℝ) / 10^6 := by
  have B0 : 0 < 50 * (50 + j) := by positivity
  have nat := Nat.lt_div_mul_add (a := 2 * 10^6 * (430 - j)) B0
  have nat' : ((2 * 10^6 * (430 - j) : ℕ) : ℝ) <
      ((2 * 10^6 * (430 - j) / (50 * (50 + j)) : ℕ) : ℝ) * ((50 * (50 + j) : ℕ) : ℝ) +
        ((50 * (50 + j) : ℕ) : ℝ) := by exact_mod_cast nat
  have uw : (upperWeight j : ℝ) = ((2 * 10^6 * (430 - j) / (50 * (50 + j)) : ℕ) : ℝ) + 1 := by
    unfold upperWeight
    push_cast
    ring
  rw [uw]
  set K := ((2 * 10^6 * (430 - j) / (50 * (50 + j)) : ℕ) : ℝ)
  have hj' : j ≤ 430 := by omega
  push_cast [Nat.cast_sub hj'] at nat'
  unfold upperExponent
  push_cast
  have a0 : (0:ℝ) < 50 + j := by positivity
  have e : (48 / 5 - (50 + (j:ℝ)) / 50) * (2 / (50 + j)) =
      2 * (430 - j) / (50 * (50 + j)) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem sum_factorWeight_le : ∀ᶠ N : ℕ in atTop,
    ∑ i ∈ siftedSet N (sieveSet localDensity (siftingBound N)), factorWeight N i ≤
      3101 / 100 * N * sieveProduct (sieveSet localDensity (siftingBound N)) localDensity *
        Real.log (siftingLimit N) := by
  have blocks : ∀ j ∈ range 430, ∀ᶠ N : ℕ in atTop,
      ∑ p ∈ (Ico ⌈siftingLimit N ^ upperExponent j⌉₊
          ⌈siftingLimit N ^ upperExponent (j + 1)⌉₊).filter Nat.Prime,
        logWeight N p * upperQuotient N p ≤
      ((upperWeight j * upperRatio j : ℕ) : ℝ) / 10^12 * Real.log (siftingLimit N) := by
    intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨hv, hd⟩ := upperLevel_spec hj'
    have R0 : (0:ℝ) < (upperRatio j : ℝ) / 10^6 := by
      have : 0 < upperRatio j := by unfold upperRatio; exact Nat.succ_pos _
      positivity
    have b11 : upperExponent (j + 1) < 11 := by
      unfold upperExponent
      rw [div_lt_iff₀ (by norm_num)]
      exact_mod_cast (by omega : 50 + (j + 1) < 11 * 50)
    have bk : upperExponent j ≤ 48 / 5 := by
      unfold upperExponent
      rw [div_le_iff₀ (by norm_num)]
      have h480 : ((50 + j : ℕ) : ℝ) ≤ 480 := by exact_mod_cast (by omega : 50 + j ≤ 480)
      linarith
    have g0 : 0 ≤ gridPoint (498 - j) := by unfold gridPoint; positivity
    filter_upwards [block_upperQuotient (upperExponent_pos j) (upperExponent_lt j) b11 bk g0 hv
      hd R0 (two_log_lt j), eventually_sifting_bounds] with N h hb
    obtain ⟨-, hL, hz, -, -, -, -⟩ := hb
    refine h.trans ?_
    have lz : 0 ≤ Real.log (siftingLimit N) := Real.log_nonneg (by linarith)
    have w := upper_weight_le j hj'
    have e : (48 / 5 - upperExponent j) * Real.log (siftingLimit N) * ((upperRatio j : ℝ) / 10^6) *
        (2 / ((50 + j : ℕ) : ℝ)) = ((48 / 5 - upperExponent j) * (2 / ((50 + j : ℕ) : ℝ))) *
          ((upperRatio j : ℝ) / 10^6) * Real.log (siftingLimit N) := by ring
    rw [e]
    have : ((upperWeight j * upperRatio j : ℕ) : ℝ) / 10^12 * Real.log (siftingLimit N) =
        ((upperWeight j : ℝ) / 10^6) * ((upperRatio j : ℝ) / 10^6) *
          Real.log (siftingLimit N) := by push_cast; ring
    rw [this]
    gcongr
  filter_upwards [(eventually_all_finset (range 430)).mpr blocks, eventually_sifting_bounds,
    eventually_level_ratio_limit (b := 48 / 5) (v := 0) (by norm_num) (by norm_num) le_rfl
      (by norm_num), sieveProduct_siftingBound_ge] with N hbl hb hlev hV
  obtain ⟨h3, hL, hz, hzn, -, -, -⟩ := hb
  set n := siftingBound N
  set z := siftingLimit N with hzdef
  set P := sieveSet localDensity n
  set V := sieveProduct P localDensity
  set A := (Ico n ⌈z ^ ((48:ℝ) / 5)⌉₊).filter Nat.Prime
  have z1 : 1 ≤ z := by linarith
  have lz : 0 < Real.log z := Real.log_pos (by linarith)
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have zk : z ^ ((48:ℝ) / 5) ≤ N := by
    rw [hzdef, siftingLimit_rpow]
    calc (N : ℝ) ^ ((48:ℝ) / 5 / 11) ≤ (N : ℝ) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      _ = N := Real.rpow_one _
  have hA : ∀ p ∈ A, p.Prime ∧ n ≤ p ∧ (p : ℝ) < z ^ ((48:ℝ) / 5) := fun p hp => by
    obtain ⟨hpI, pr⟩ := mem_filter.mp hp
    exact ⟨pr, (mem_Ico.mp hpI).1, Nat.lt_ceil.mp (mem_Ico.mp hpI).2⟩
  have ident : ∑ i ∈ siftedSet N P, factorWeight N i =
      ∑ p ∈ A, logWeight N p * ((siftedMultiples N p P).card : ℝ) := by
    have e1 : ∀ i, factorWeight N i =
        ∑ p ∈ A, if p ∣ value 1 N i * value 3 N i then logWeight N p else 0 := by
      intro i
      unfold factorWeight
      rw [← filter_filter, sum_filter]
    simp only [e1]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have per : ∀ p ∈ A, logWeight N p * ((siftedMultiples N p P).card : ℝ) ≤
      N * V * (logWeight N p * upperQuotient N p) +
        48 / 5 * Real.log z * (4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2) := by
    intro p hp
    obtain ⟨pr, pn, pz⟩ := hA p hp
    obtain ⟨xi, -⟩ := hlev p pr.one_lt.le pz
    have pP : p ∉ P := fun h => by
      have := (mem_sieveSet.mp h).1
      omega
    have b := card_siftedMultiples_le_mass (N := N) pr
      (fun q hq => ⟨(mem_sieveSet.mp hq).2.1, (mem_sieveSet.mp hq).2.2⟩) pP xi
    have lw0 : 0 ≤ logWeight N p := by
      unfold logWeight
      have := Real.log_le_log (by exact_mod_cast pr.pos) pz.le
      rw [Real.log_rpow (by linarith)] at this
      linarith
    have lwk : logWeight N p ≤ 48 / 5 * Real.log z := by
      unfold logWeight
      linarith [Real.log_natCast_nonneg p]
    have err0 : 0 ≤ 4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2 := by positivity
    have e : (N : ℝ) * localDensity p * sieveProduct P localDensity /
        selbergMass P localDensity (sieveLevel N p) = N * V * upperQuotient N p := by
      unfold upperQuotient
      ring
    rw [e] at b
    calc logWeight N p * ((siftedMultiples N p P).card : ℝ)
        ≤ logWeight N p * (N * V * upperQuotient N p +
            4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2) :=
          mul_le_mul_of_nonneg_left b lw0
      _ = N * V * (logWeight N p * upperQuotient N p) +
            logWeight N p * (4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2) := by
          ring
      _ ≤ N * V * (logWeight N p * upperQuotient N p) +
            48 / 5 * Real.log z *
              (4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2) := by
          gcongr
  have mono : Monotone fun j => ⌈z ^ upperExponent j⌉₊ := fun i j h =>
    ceil_rpow_mono (by unfold upperExponent; gcongr) z1
  have blocksum := sum_Ico_blocks (fun p => logWeight N p * upperQuotient N p)
    (fun j => ⌈z ^ upperExponent j⌉₊) mono 430
  have c0 : ⌈z ^ upperExponent 0⌉₊ = n := by
    unfold upperExponent
    norm_num
    rfl
  have cK : ⌈z ^ upperExponent 430⌉₊ = ⌈z ^ ((48:ℝ) / 5)⌉₊ := by
    unfold upperExponent
    norm_num
  simp only [c0, cK] at blocksum
  have main : ∑ p ∈ A, logWeight N p * upperQuotient N p ≤ 31 * Real.log z := by
    rw [blocksum]
    refine (sum_le_sum hbl).trans ?_
    rw [← sum_mul, ← sum_div]
    have cert := upper_certificate
    have cast : ((((List.range 430).map fun j => upperWeight j * upperRatio j).sum : ℕ) : ℝ) ≤
        31 * 10^12 := by exact_mod_cast cert
    rw [list_sum_range] at cast
    have : (∑ j ∈ range 430, ((upperWeight j * upperRatio j : ℕ) : ℝ)) / 10^12 ≤ 31 := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    exact mul_le_mul_of_nonneg_right this lz.le
  have errs := sum_remainder_le (A := A) (N := N) (fun p hp => by
      obtain ⟨pr, pn, pz⟩ := hA p hp
      refine mem_Icc.mpr ⟨pr.one_lt.le, ?_⟩
      have : (p : ℝ) ≤ N := pz.le.trans zk
      exact_mod_cast this) h3
    (fun p hp => by
      obtain ⟨pr, pn, pz⟩ := hA p hp
      exact (hlev p pr.one_lt.le pz).1.le)
  have errs' : 4 * N * (1 + Real.log N) ^ 9 / Real.log N ^ 30 ≤ 1 / 1000 * N * V := by
    have r := remainder_small hL
    have : 4 * (N : ℝ) * (1 + Real.log N) ^ 9 / Real.log N ^ 30 =
        N * (4 * (1 + Real.log N) ^ 9 / Real.log N ^ 30) := by ring
    rw [this]
    calc (N : ℝ) * (4 * (1 + Real.log N) ^ 9 / Real.log N ^ 30)
        ≤ N * (1 / 1000 * (1 / (10 ^ 4 * Real.log N ^ 2))) := by gcongr
      _ ≤ N * (1 / 1000 * V) := by gcongr
      _ = 1 / 1000 * N * V := by ring
  rw [ident]
  refine (sum_le_sum per).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have V0 : 0 ≤ V := (sieveProduct_pos fun q hq => (mem_sieveSet.mp hq).2.1).le
  have NV : 0 ≤ (N : ℝ) * V := mul_nonneg N0.le V0
  have m1 := mul_le_mul_of_nonneg_left main NV
  have m2 := mul_le_mul_of_nonneg_left (errs.trans errs') (by positivity :
    (0:ℝ) ≤ 48 / 5 * Real.log z)
  nlinarith

end
end B0141
