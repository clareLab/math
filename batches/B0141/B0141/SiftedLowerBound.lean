module

public import B0141.SmallPrimes
public import B0141.SieveCertificate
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

theorem tendsto_inv_intervalProduct {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun w : ℝ => 1 / intervalProduct localDensity ⌈w ^ α⌉₊ ⌈w⌉₊) atTop
      (𝓝 (1 / α ^ 2)) := by
  rcases lt_or_eq_of_le hα1 with h | rfl
  · have t := tendsto_intervalProduct hα h
    simp only [Real.rpow_one, div_one] at t
    exact tendsto_const_nhds.div t (by positivity)
  · simp only [Real.rpow_one, intervalProduct_self, one_pow]
    exact tendsto_const_nhds

theorem selbergMass_prime_eq {N p : ℕ} (hp : 2 ≤ p) (hξ : 1 < sieveLevel N p) :
    selbergMass (sieveSet localDensity p) localDensity (sieveLevel N p) =
      1 - massDeficit p (Real.log (sieveLevel N p) / Real.log p) := by
  have Q := selbergMass_eq_one_sub (w := p) (ξ := sieveLevel N p)
    (by exact_mod_cast (by omega : 1 < p)) (by linarith)
  rwa [Nat.ceil_natCast] at Q

theorem ratio_le_of_deficit {m d c : ℝ} (hm0 : 0 ≤ m) (hm : m < d) (hd1 : d < 1)
    (hc : d ≤ c * (1 - d)) : 1 / (1 - m) - 1 ≤ c := by
  rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
  nlinarith

theorem block_lowerQuotient {α β v d c η : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1)
    (hv0 : 0 ≤ v) (hv : v < (11 - β) / (2 * β)) (hd : ∀ᶠ w : ℝ in atTop, massDeficit w v < d)
    (hd1 : d < 1) (hc : d ≤ c * (1 - d)) (hc0 : 0 ≤ c) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      ∑ p ∈ (Ico ⌈siftingLimit N ^ α⌉₊ ⌈siftingLimit N ^ β⌉₊).filter Nat.Prime,
        lowerQuotient N p ≤
      c * (1 / α ^ 2 - 1 / β ^ 2 + η) *
        sieveProduct (sieveSet localDensity (siftingBound N)) localDensity := by
  obtain ⟨W, hW⟩ := eventually_atTop.mp hd
  have hβ0 : 0 < β := hα.trans hαβ
  have tα := (tendsto_inv_intervalProduct hα (hαβ.le.trans hβ)).comp tendsto_siftingLimit
  have tβ := (tendsto_inv_intervalProduct hβ0 hβ).comp tendsto_siftingLimit
  have tdiff := tα.sub tβ
  have tz : Tendsto (fun N => siftingLimit N ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_siftingLimit
  filter_upwards [tdiff.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη)),
    eventually_level_ratio hβ0 hβ hv0 hv, tz.eventually (eventually_ge_atTop (max W 2)),
    eventually_sifting_bounds] with N h1 hlev hzα hb
  obtain ⟨h3, hL, hz, hzn, -, -, -⟩ := hb
  set z := siftingLimit N
  set n := siftingBound N
  set a := ⌈z ^ α⌉₊
  set b := ⌈z ^ β⌉₊
  have z1 : 1 ≤ z := by linarith
  have ab : a ≤ b := ceil_rpow_mono hαβ.le z1
  have bn : b ≤ n := Nat.ceil_mono (by
    calc z ^ β ≤ z ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le z1 hβ
      _ = z := Real.rpow_one z)
  have Vn0 : 0 < sieveProduct (sieveSet localDensity n) localDensity :=
    sieveProduct_pos fun q hq => (mem_sieveSet.mp hq).2.1
  have term : ∀ p ∈ (Ico a b).filter Nat.Prime, lowerQuotient N p ≤
      c * (localDensity p * sieveProduct (sieveSet localDensity p) localDensity) := by
    intro p hp
    obtain ⟨hpI, pr⟩ := mem_filter.mp hp
    obtain ⟨hpa, hpb⟩ := mem_Ico.mp hpI
    have pa : max W 2 ≤ (p : ℝ) := hzα.trans ((Nat.le_ceil _).trans (by exact_mod_cast hpa))
    have p2 : 2 ≤ p := by
      have : (2:ℝ) ≤ p := (le_max_right _ _).trans pa
      exact_mod_cast this
    have pW : W ≤ (p : ℝ) := (le_max_left _ _).trans pa
    obtain ⟨xi1, hvu⟩ := hlev p p2 (Nat.lt_ceil.mp hpb)
    have Q := selbergMass_prime_eq p2 xi1
    have m0 := massDeficit_nonneg (p : ℝ) (Real.log (sieveLevel N p) / Real.log p)
    have mv := massDeficit_anti (w := p) (by exact_mod_cast (by omega : 1 ≤ p)) hvu
    have md := hW p pW
    have r := ratio_le_of_deficit m0 (mv.trans_lt md) hd1 hc
    unfold lowerQuotient
    rw [Q]
    have g0 := localDensity_nonneg p
    have V0 := (sieveProduct_pos (P := sieveSet localDensity p)
      fun q hq => (mem_sieveSet.mp hq).2.1).le
    calc localDensity p * sieveProduct (sieveSet localDensity p) localDensity *
          (1 / (1 - massDeficit (p : ℝ) (Real.log (sieveLevel N p) / Real.log p)) - 1)
        ≤ localDensity p * sieveProduct (sieveSet localDensity p) localDensity * c :=
          mul_le_mul_of_nonneg_left r (mul_nonneg g0 V0)
      _ = c * (localDensity p * sieveProduct (sieveSet localDensity p) localDensity) := by ring
  refine (sum_le_sum term).trans ?_
  rw [← mul_sum, sum_mul_sieveProduct_Ico ab]
  have Va := sieveProduct_eq_mul (g := localDensity) localDensity_nonneg (ab.trans bn)
  have Vb := sieveProduct_eq_mul (g := localDensity) localDensity_nonneg bn
  have Ia : 0 < intervalProduct localDensity a n := by
    have : 0 < sieveProduct (sieveSet localDensity a) localDensity *
        intervalProduct localDensity a n := by rw [← Va]; exact Vn0
    exact pos_of_mul_pos_right this (sieveProduct_pos fun q hq => (mem_sieveSet.mp hq).2.1).le
  have Ib : 0 < intervalProduct localDensity b n := by
    have : 0 < sieveProduct (sieveSet localDensity b) localDensity *
        intervalProduct localDensity b n := by rw [← Vb]; exact Vn0
    exact pos_of_mul_pos_right this (sieveProduct_pos fun q hq => (mem_sieveSet.mp hq).2.1).le
  have ea : sieveProduct (sieveSet localDensity a) localDensity =
      sieveProduct (sieveSet localDensity n) localDensity *
        (1 / intervalProduct localDensity a n) := by
    rw [Va]
    field_simp
  have eb : sieveProduct (sieveSet localDensity b) localDensity =
      sieveProduct (sieveSet localDensity n) localDensity *
        (1 / intervalProduct localDensity b n) := by
    rw [Vb]
    field_simp
  rw [ea, eb]
  simp only [Function.comp_apply] at h1
  have key : 1 / intervalProduct localDensity a n - 1 / intervalProduct localDensity b n ≤
      1 / α ^ 2 - 1 / β ^ 2 + η := h1.le
  have : sieveProduct (sieveSet localDensity n) localDensity *
      (1 / intervalProduct localDensity a n) -
      sieveProduct (sieveSet localDensity n) localDensity *
        (1 / intervalProduct localDensity b n) ≤
      (1 / α ^ 2 - 1 / β ^ 2 + η) * sieveProduct (sieveSet localDensity n) localDensity := by
    nlinarith
  calc c * (sieveProduct (sieveSet localDensity n) localDensity *
        (1 / intervalProduct localDensity a n) -
        sieveProduct (sieveSet localDensity n) localDensity *
          (1 / intervalProduct localDensity b n))
      ≤ c * ((1 / α ^ 2 - 1 / β ^ 2 + η) *
          sieveProduct (sieveSet localDensity n) localDensity) :=
        mul_le_mul_of_nonneg_left this hc0
    _ = c * (1 / α ^ 2 - 1 / β ^ 2 + η) *
          sieveProduct (sieveSet localDensity n) localDensity := by ring

def lowerExponent (j : ℕ) : ℝ := ((j + 20 : ℕ) : ℝ) / 400

def lowerLevel (j : ℕ) : ℝ :=
  if 51*j < 3329 then 25 else if 16*(2*j+42) < 4379 - j then 16
  else gridPoint (gridFloor (1000*(4379-j) - 1) (1000*(2*j+42)))

theorem exp_nineteen_ge : 10 ^ 8 ≤ Real.exp 19 := by
  have e2 := Real.exp_one_gt_d9
  have h : Real.exp 19 = Real.exp 1 ^ 19 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc (10:ℝ) ^ 8 ≤ 2.7182818283 ^ 19 := by norm_num
    _ ≤ Real.exp 1 ^ 19 := pow_le_pow_left₀ (by norm_num) e2.le 19

theorem exp_bound_twentyfive : Real.exp (-25 + 2.01 * Real.exp 1) ≤ 1 / 10 ^ 8 := by
  have e1 := Real.exp_one_lt_d9
  have step : Real.exp (-25 + 2.01 * Real.exp 1) ≤ Real.exp (-19) :=
    Real.exp_le_exp.mpr (by linarith)
  refine step.trans ?_
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) exp_nineteen_ge

theorem lowerExponent_pos (j : ℕ) : 0 < lowerExponent j := by
  unfold lowerExponent
  positivity

theorem lowerExponent_lt (j : ℕ) : lowerExponent j < lowerExponent (j + 1) := by
  unfold lowerExponent
  gcongr
  omega

theorem lowerExponent_le_one {j : ℕ} (hj : j ≤ 380) : lowerExponent j ≤ 1 := by
  unfold lowerExponent
  rw [div_le_one (by norm_num)]
  exact_mod_cast (by omega : j + 20 ≤ 400)

theorem deficit_lt_of_spec {D C : ℕ} (h : 10^12 * D < C * (10^18 - D)) :
    (D : ℝ) / 10^18 < (C / 10^12 : ℝ) / (1 + C / 10^12) := by
  have hD : D ≤ 10^18 := by
    by_contra hc
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at h
    omega
  obtain ⟨E, hE⟩ : ∃ E, D + E = 10^18 := ⟨10^18 - D, by omega⟩
  have hE' : 10^18 - D = E := by omega
  rw [hE'] at h
  have hEr : (E : ℝ) = 10^18 - D := by
    have : ((D + E : ℕ) : ℝ) = ((10^18 : ℕ) : ℝ) := by rw [hE]
    push_cast at this
    linarith
  have h' : (10^12 : ℝ) * D < C * (10^18 - D) := by
    rw [← hEr]
    exact_mod_cast h
  have C0 : (0:ℝ) ≤ C := Nat.cast_nonneg C
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem lowerLevel_spec {j : ℕ} (hj : j < 380) :
    0 ≤ lowerLevel j ∧
    lowerLevel j < (11 - lowerExponent (j + 1)) / (2 * lowerExponent (j + 1)) ∧
    ∀ᶠ w : ℝ in atTop, massDeficit w (lowerLevel j) <
      ((lowerRatio j : ℝ) / 10^12) / (1 + (lowerRatio j : ℝ) / 10^12) := by
  have spec := deficit_lt_of_spec (lowerRatio_spec j hj)
  have thr : (11 - lowerExponent (j + 1)) / (2 * lowerExponent (j + 1)) =
      ((4379 - j : ℕ) : ℝ) / ((2 * j + 42 : ℕ) : ℝ) := by
    unfold lowerExponent
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  rw [thr]
  have q0 : (0:ℝ) < ((2 * j + 42 : ℕ) : ℝ) := by positivity
  unfold lowerLevel
  unfold lowerDeficit at spec
  split_ifs at spec ⊢ with h1 h2
  · refine ⟨by norm_num, ?_, ?_⟩
    · rw [lt_div_iff₀ q0]
      exact_mod_cast (by omega : 25 * (2 * j + 42) < 4379 - j)
    · filter_upwards [massDeficit_le_exp] with w hw
      refine lt_of_le_of_lt ((hw 25).trans exp_bound_twentyfive) (lt_of_le_of_lt ?_ spec)
      norm_num
  · refine ⟨by norm_num, ?_, ?_⟩
    · rw [lt_div_iff₀ q0]
      exact_mod_cast h2
    · filter_upwards [massDeficit_le_exp] with w hw
      refine lt_of_le_of_lt ((hw 16).trans exp_bound_sixteen) (lt_of_le_of_lt ?_ spec)
      norm_num
  · have hp : 1000 * (4379 - j) - 1 ≤ 16 * (1000 * (2 * j + 42)) := by omega
    have g := gridPoint_gridFloor_le (by omega : 0 < 1000 * (2 * j + 42)) hp
    refine ⟨?_, ?_, ?_⟩
    · unfold gridPoint
      positivity
    · refine lt_of_le_of_lt g ?_
      rw [div_lt_div_iff₀ (by positivity) q0]
      have : ((1000 * (4379 - j) - 1 : ℕ) : ℝ) = 1000 * ((4379 - j : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [this]
      push_cast
      nlinarith
    · have hi := gridFloor_le hp
      have ε0 : 0 < ((lowerRatio j : ℝ) / 10^12) / (1 + (lowerRatio j : ℝ) / 10^12) -
          deficit (gridFloor (1000 * (4379 - j) - 1) (1000 * (2 * j + 42))) := by
        unfold deficit
        linarith
      filter_upwards [eventually_massDeficit_lt_deficit hi le_rfl ε0] with w hw
      linarith

theorem remainder_small {L : ℝ} (hL : 1000 ≤ L) :
    4 * (1 + L) ^ 9 / L ^ 30 ≤ 1 / 1000 * (1 / (10 ^ 4 * L ^ 2)) := by
  have L0 : 0 < L := by linarith
  have h1 : (1 + L) ^ 9 ≤ (2 * L) ^ 9 := pow_le_pow_left₀ (by linarith) (by linarith) 9
  have h2 : (2048 * 10 ^ 7 : ℝ) ≤ L ^ 19 :=
    calc (2048 * 10 ^ 7 : ℝ) ≤ 1000 ^ 19 := by norm_num
      _ ≤ L ^ 19 := pow_le_pow_left₀ (by norm_num) hL 19
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 1000 * (1 / (10 ^ 4 * L ^ 2)) * L ^ 30 = L ^ 19 * L ^ 9 / 10 ^ 7 := by
    field_simp
    ring
  rw [e]
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg L0.le 9)
  have h4 : (2 * L) ^ 9 = 512 * L ^ 9 := by ring
  rw [h4] at h1
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem sum_filter_Ico_split (F : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ p ∈ (Ico a c).filter Nat.Prime, F p =
      ∑ p ∈ (Ico a b).filter Nat.Prime, F p + ∑ p ∈ (Ico b c).filter Nat.Prime, F p := by
  simp only [sum_filter]
  exact (sum_Ico_consecutive _ hab hbc).symm

theorem sieveProduct_siftingBound_ge : ∀ᶠ N : ℕ in atTop,
    1 / (10 ^ 4 * Real.log N ^ 2) ≤
      sieveProduct (sieveSet localDensity (siftingBound N)) localDensity := by
  filter_upwards [tendsto_siftingBound.eventually sieveProduct_lower_bound,
    eventually_sifting_bounds] with N hV hb
  obtain ⟨-, hL, -, -, -, hn1, hn2⟩ := hb
  refine le_trans ?_ hV
  have ln0 : 0 < Real.log (siftingBound N) := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  have : Real.log (siftingBound N) ^ 2 ≤ (Real.log N / 10) ^ 2 :=
    pow_le_pow_left₀ ln0.le hn2 2
  nlinarith

theorem card_siftedSet_ge : ∀ᶠ N : ℕ in atTop,
    99 / 100 * N * sieveProduct (sieveSet localDensity (siftingBound N)) localDensity ≤
      ((siftedSet N (sieveSet localDensity (siftingBound N))).card : ℝ) := by
  obtain ⟨P0, hP0, hmid⟩ := sum_lowerQuotient_middle
  have blocks : ∀ j ∈ range 380, ∀ᶠ N : ℕ in atTop,
      ∑ p ∈ (Ico ⌈siftingLimit N ^ lowerExponent j⌉₊
          ⌈siftingLimit N ^ lowerExponent (j + 1)⌉₊).filter Nat.Prime, lowerQuotient N p ≤
        ((lowerRatio j : ℝ) / 10^12) *
          (1 / lowerExponent j ^ 2 - 1 / lowerExponent (j + 1) ^ 2 + 1 / 10^6) *
          sieveProduct (sieveSet localDensity (siftingBound N)) localDensity := by
    intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨hv0, hv, hd⟩ := lowerLevel_spec hj'
    set c := (lowerRatio j : ℝ) / 10^12
    have c0 : 0 ≤ c := by positivity
    exact block_lowerQuotient (lowerExponent_pos j) (lowerExponent_lt j)
      (lowerExponent_le_one (by omega)) hv0 hv hd
      (by rw [div_lt_one (by positivity)]; linarith)
      (by field_simp; ring_nf; exact le_rfl) c0 (by norm_num)
  have tz : Tendsto (fun N => siftingLimit N ^ ((1:ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_siftingLimit
  filter_upwards [(eventually_all_finset (range 380)).mpr blocks, hmid,
    lowerQuotient_eq_zero P0, eventually_sifting_bounds, eventually_mul_log_pow_lt,
    sieveProduct_siftingBound_ge, tz.eventually (eventually_ge_atTop (P0 : ℝ))]
    with N hbl hmidN hzero hb hsmall hV hzP
  obtain ⟨h3, hL, hz, hzn, -, -, -⟩ := hb
  set n := siftingBound N with hn
  set z := siftingLimit N with hzdef
  set P := sieveSet localDensity n
  set V := sieveProduct P localDensity
  have hPp : ∀ p ∈ P, p.Prime ∧ 0 < localDensity p := fun p hp =>
    ⟨(mem_sieveSet.mp hp).2.1, (mem_sieveSet.mp hp).2.2⟩
  have z1 : 1 ≤ z := by linarith
  have nN : n ≤ N := by
    have : (n : ℝ) ≤ N := by
      have e : (N : ℝ) = z * (N : ℝ) ^ ((10:ℝ) / 11) := by
        rw [hzdef, siftingLimit, ← Real.rpow_add (by exact_mod_cast (by omega : 0 < N))]
        norm_num
      have one : 1 ≤ (N : ℝ) ^ ((10:ℝ) / 11) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have hn' : (n : ℝ) ≤ z + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have zle : z ≤ (N : ℝ) ^ ((10:ℝ) / 11) := by
        rw [hzdef, siftingLimit]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
          (by norm_num)
      have two : 2 ≤ (N : ℝ) ^ ((10:ℝ) / 11) := hz.trans zle
      nlinarith [mul_le_mul_of_nonneg_left two (by linarith : (0:ℝ) ≤ z)]
    exact_mod_cast this
  have L0 : 0 < Real.log N := by linarith
  have per : ∀ p ∈ P, ((siftedMultiples N p (sieveSet localDensity p)).card : ℝ) ≤
      N * (localDensity p * sieveProduct (sieveSet localDensity p) localDensity) +
        N * lowerQuotient N p +
        4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2 := by
    intro p hp
    obtain ⟨pn, pr, -⟩ := mem_sieveSet.mp hp
    have pz : (p : ℝ) < z := Nat.lt_ceil.mp pn
    have xi := one_lt_sieveLevel pr.pos (by omega) (hsmall p pz)
    have b := card_siftedMultiples_le_mass (N := N) pr
      (fun q hq => ⟨(mem_sieveSet.mp hq).2.1, (mem_sieveSet.mp hq).2.2⟩)
      (not_mem_sieveSet _ p) xi
    have S1 := one_le_selbergSum (P := sieveSet localDensity p) (g := localDensity)
      (fun q hq => ⟨(mem_sieveSet.mp hq).2.2, localDensity_lt_one (mem_sieveSet.mp hq).2.1⟩) xi
    have Q0 : 0 < selbergMass (sieveSet localDensity p) localDensity (sieveLevel N p) := by
      rw [selbergMass]
      exact mul_pos (sieveProduct_pos fun q hq => (mem_sieveSet.mp hq).2.1) (by linarith)
    have e : (N : ℝ) * localDensity p * sieveProduct (sieveSet localDensity p) localDensity /
        selbergMass (sieveSet localDensity p) localDensity (sieveLevel N p) =
        N * (localDensity p * sieveProduct (sieveSet localDensity p) localDensity) +
          N * lowerQuotient N p := by
      unfold lowerQuotient
      field_simp
      ring
    linarith
  have card := card_siftedSet_sieveSet N n
  have sumV := sum_mul_sieveProduct (g := localDensity) localDensity_nonneg n
  have errs := sum_remainder_le (A := P) (N := N) (fun p hp => by
      obtain ⟨pn, pr, -⟩ := mem_sieveSet.mp hp
      exact mem_Icc.mpr ⟨pr.one_lt.le, by omega⟩) h3
    (fun p hp => by
      obtain ⟨pn, pr, -⟩ := mem_sieveSet.mp hp
      exact (one_lt_sieveLevel pr.pos (by omega) (hsmall p (Nat.lt_ceil.mp pn))).le)
  have errs' : 4 * N * (1 + Real.log N) ^ 9 / Real.log N ^ 30 ≤ 1 / 1000 * N * V := by
    have r := remainder_small hL
    have : 4 * (N : ℝ) * (1 + Real.log N) ^ 9 / Real.log N ^ 30 =
        N * (4 * (1 + Real.log N) ^ 9 / Real.log N ^ 30) := by ring
    rw [this]
    have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    calc (N : ℝ) * (4 * (1 + Real.log N) ^ 9 / Real.log N ^ 30)
        ≤ N * (1 / 1000 * (1 / (10 ^ 4 * Real.log N ^ 2))) := by gcongr
      _ ≤ N * (1 / 1000 * V) := by gcongr
      _ = 1 / 1000 * N * V := by ring
  have zeroQ : ∀ p ∈ (Ico 0 n).filter Nat.Prime, p ∉ P → lowerQuotient N p = 0 := by
    intro p hp hpP
    obtain ⟨hpI, pr⟩ := mem_filter.mp hp
    have g0 : localDensity p = 0 := by
      have : ¬ 0 < localDensity p := fun h =>
        hpP (mem_sieveSet.mpr ⟨(mem_Ico.mp hpI).2, pr, h⟩)
      linarith [localDensity_nonneg p]
    simp [lowerQuotient, g0]
  have subP : P ⊆ (Ico 0 n).filter Nat.Prime := fun p hp => by
    obtain ⟨pn, pr, -⟩ := mem_sieveSet.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, pn⟩, pr⟩
  have sumQ : ∑ p ∈ P, lowerQuotient N p = ∑ p ∈ (Ico 0 n).filter Nat.Prime, lowerQuotient N p :=
    sum_subset subP zeroQ
  have c0 : ⌈z ^ lowerExponent 0⌉₊ = ⌈z ^ ((1:ℝ) / 20)⌉₊ := by
    unfold lowerExponent
    norm_num
  have cK : ⌈z ^ lowerExponent 380⌉₊ = n := by
    unfold lowerExponent
    norm_num
    rfl
  have P0c : P0 ≤ ⌈z ^ ((1:ℝ) / 20)⌉₊ := by
    have := hzP.trans (Nat.le_ceil (z ^ ((1:ℝ) / 20)))
    exact_mod_cast this
  have mono : Monotone fun j => ⌈z ^ lowerExponent j⌉₊ := fun i j h =>
    ceil_rpow_mono (by unfold lowerExponent; gcongr) z1
  have cn : ⌈z ^ ((1:ℝ) / 20)⌉₊ ≤ n := by
    rw [← c0, ← cK]
    exact mono (Nat.zero_le 380)
  have split1 := sum_filter_Ico_split (lowerQuotient N) (Nat.zero_le P0) (P0c.trans cn)
  have split2 := sum_filter_Ico_split (lowerQuotient N) P0c cn
  have blocksum := sum_Ico_blocks (lowerQuotient N) (fun j => ⌈z ^ lowerExponent j⌉₊) mono 380
  simp only [c0, cK] at blocksum
  have zeroPart : ∑ p ∈ (Ico 0 P0).filter Nat.Prime, lowerQuotient N p = 0 :=
    sum_eq_zero fun p hp => hzero p (mem_Ico.mp (mem_filter.mp hp).1).2
  have bl : ∑ j ∈ range 380, ∑ p ∈ (Ico ⌈z ^ lowerExponent j⌉₊
      ⌈z ^ lowerExponent (j + 1)⌉₊).filter Nat.Prime, lowerQuotient N p ≤ 8 / 1000 * V := by
    refine (sum_le_sum hbl).trans ?_
    rw [← sum_mul]
    have V0 : 0 ≤ V := (sieveProduct_pos fun q hq => (mem_sieveSet.mp hq).2.1).le
    refine mul_le_mul_of_nonneg_right ?_ V0
    have each : ∀ j ∈ range 380, ((lowerRatio j : ℝ) / 10^12) *
        (1 / lowerExponent j ^ 2 - 1 / lowerExponent (j + 1) ^ 2 + 1 / 10^6) ≤
        ((lowerRatio j * lowerMass j : ℕ) : ℝ) / 10^18 := by
      intro j _
      have mass : 1 / lowerExponent j ^ 2 - 1 / lowerExponent (j + 1) ^ 2 + 1 / 10^6 ≤
          (lowerMass j : ℝ) / 10^6 := by
        have B0 : 0 < (j + 20) ^ 2 * (j + 21) ^ 2 := by positivity
        have nat := Nat.lt_div_mul_add (a := 160000 * 10^6 * (2*j+41)) B0
        have nat' : ((160000 * 10^6 * (2*j+41) : ℕ) : ℝ) <
            ((160000 * 10^6 * (2*j+41) / ((j + 20) ^ 2 * (j + 21) ^ 2) : ℕ) : ℝ) *
              (((j + 20) ^ 2 * (j + 21) ^ 2 : ℕ) : ℝ) +
                (((j + 20) ^ 2 * (j + 21) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast nat
        have lm : (lowerMass j : ℝ) =
            ((160000 * 10^6 * (2*j+41) / ((j + 20) ^ 2 * (j + 21) ^ 2) : ℕ) : ℝ) + 2 := by
          unfold lowerMass
          push_cast
          ring
        rw [lm]
        unfold lowerExponent
        push_cast at nat' ⊢
        set K := ((160000 * 10^6 * (2*j+41) / ((j + 20) ^ 2 * (j + 21) ^ 2) : ℕ) : ℝ)
        have a0 : (0:ℝ) < (j + 20) := by positivity
        have a1 : (0:ℝ) < (j + 1 + 20) := by positivity
        rw [div_pow, div_pow, one_div_div, one_div_div]
        have e : (400:ℝ) ^ 2 / (j + 20) ^ 2 - 400 ^ 2 / (j + 1 + 20) ^ 2 =
            160000 * (2 * j + 41) / ((j + 20) ^ 2 * (j + 21) ^ 2) := by
          field_simp
          ring
        rw [e, div_add_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity)
          (by norm_num)]
        linarith
      have C0 : (0:ℝ) ≤ (lowerRatio j : ℝ) / 10^12 := by positivity
      calc ((lowerRatio j : ℝ) / 10^12) *
            (1 / lowerExponent j ^ 2 - 1 / lowerExponent (j + 1) ^ 2 + 1 / 10^6)
          ≤ ((lowerRatio j : ℝ) / 10^12) * ((lowerMass j : ℝ) / 10^6) :=
            mul_le_mul_of_nonneg_left mass C0
        _ = ((lowerRatio j * lowerMass j : ℕ) : ℝ) / 10^18 := by push_cast; ring
    refine (sum_le_sum each).trans ?_
    rw [← sum_div]
    have cert := lower_certificate
    have cast : ((((List.range 380).map fun j => lowerRatio j * lowerMass j).sum : ℕ) : ℝ) ≤
        8 * 10^15 := by exact_mod_cast cert
    rw [list_sum_range] at cast
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have Qsum : ∑ p ∈ P, lowerQuotient N p ≤ 1 / 10 ^ 4 * V + 8 / 1000 * V := by
    rw [sumQ, split1, zeroPart, zero_add, split2, blocksum]
    have hm : ∑ p ∈ (Ico P0 ⌈z ^ ((1:ℝ) / 20)⌉₊).filter Nat.Prime, lowerQuotient N p ≤
        1 / 10 ^ 4 * V := hmidN
    linarith
  have total := sum_le_sum per
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sumV] at total
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hQ := mul_le_mul_of_nonneg_left Qsum N0
  rw [card]
  nlinarith

end
end B0141
