module

public import B0141.LocalDensity
public import B0141.SelbergMass
public import Mathlib.Analysis.Complex.ExponentialBounds
public import B0141.LargePrimeSum
public import Mathlib.Analysis.PSeries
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

theorem primes_Ico_eq {a b : ℕ} (ha : 1 ≤ a) :
    (Ico a b).filter Nat.Prime = primesIoc (a - 1) (b - 1) := by
  ext q
  simp only [mem_filter, mem_Ico, mem_primesIoc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h3, by omega, by omega⟩
  · rintro ⟨h3, h1, h2⟩
    have := h3.two_le
    exact ⟨⟨by omega, by omega⟩, h3⟩

theorem localDensity_eq_scaled {p : ℕ} (hp : p.Prime) (big : 3 < p) :
    localDensity p = scaled (rootWeight 1) p + scaled (rootWeight 3) p :=
  localDensity_eq hp big

theorem log_ratio_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 8) :
    Real.log (1 + 2 * ε) - Real.log (1 - 2 * ε) ≤ 5 * ε := by
  have a := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + 2 * ε)
  have pos : (0:ℝ) < 1 - 2 * ε := by linarith
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at b
  have c : (1 - 2 * ε)⁻¹ ≤ 1 + 3 * ε := by
    rw [inv_le_iff_one_le_mul₀ pos]
    nlinarith
  linarith

theorem sum_localDensity_bounds {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ y : ℕ in atTop, ∀ Y ≥ y,
    |∑ p ∈ primesIoc y Y, localDensity p -
      2 * (Real.log (Real.log Y) - Real.log (Real.log y))| ≤
      δ * (Real.log (Real.log Y) - Real.log (Real.log y) + 1) := by
  set ε := min (δ / 24) (1 / 8) with hε
  have e0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have e1 : ε ≤ 1 / 8 := min_le_right _ _
  have e2 : ε ≤ δ / 24 := min_le_left _ _
  have c5 := log_ratio_le e0 e1
  have reg1 := rootWeight_hasWeightedPNT (Or.inl rfl : (1:ℕ) = 1 ∨ (1:ℕ) = 3)
  have reg3 := rootWeight_hasWeightedPNT (Or.inr rfl : (3:ℕ) = 1 ∨ (3:ℕ) = 3)
  have law1 := reg1.eventually_mertens_bounds e0 (by linarith)
  have law3 := reg3.eventually_mertens_bounds e0 (by linarith)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (law1.and law3)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop 4,
    sum_scaled_le reg1 (law1.mono fun _ h => h.2), sum_scaled_le reg3 (law3.mono fun _ h => h.2),
    sum_scaled_ge reg1 (law1.mono fun _ h => h.1), sum_scaled_ge reg3 (law3.mono fun _ h => h.1)]
    with y hyA hy4 u1 u3 l1 l3 Y hY
  have split : ∑ p ∈ primesIoc y Y, localDensity p =
      ∑ p ∈ primesIoc y Y, scaled (rootWeight 1) p +
        ∑ p ∈ primesIoc y Y, scaled (rootWeight 3) p := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨pr, lt, _⟩ := mem_primesIoc.mp hp
    exact localDensity_eq_scaled pr (by omega)
  have logs : ∀ n : ℕ, A ≤ n → 4 ≤ n → ∀ f : ℕ → ℝ,
      ((1 - 2 * ε) * Real.log (↑(n + 1 : ℕ)) ≤ mertens f n ∧
        mertens f n ≤ (1 + 2 * ε) * Real.log n) →
      Real.log (1 - 2 * ε) + Real.log (Real.log n) ≤ Real.log (mertens f n) ∧
      Real.log (mertens f n) ≤ Real.log (1 + 2 * ε) + Real.log (Real.log n) := by
    intro n hn h4 f ⟨lo, hi⟩
    have ln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have mono : Real.log n ≤ Real.log (↑(n + 1 : ℕ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have pe : 0 < 1 - 2 * ε := by linarith
    have lo' : (1 - 2 * ε) * Real.log n ≤ mertens f n :=
      le_trans (mul_le_mul_of_nonneg_left mono pe.le) lo
    have mpos : 0 < (1 - 2 * ε) * Real.log n := mul_pos pe ln
    constructor
    · rw [← Real.log_mul pe.ne' ln.ne']
      exact Real.log_le_log mpos lo'
    · rw [← Real.log_mul (by linarith) ln.ne']
      exact Real.log_le_log (mpos.trans_le lo') hi
  have hYA : A ≤ Y := hyA.trans hY
  have hY4 : 4 ≤ Y := hy4.trans hY
  obtain ⟨a1, b1⟩ := logs y hyA hy4 _ (hA y hyA).1
  obtain ⟨a3, b3⟩ := logs y hyA hy4 _ (hA y hyA).2
  obtain ⟨c1, d1⟩ := logs Y hYA hY4 _ (hA Y hYA).1
  obtain ⟨c3, d3⟩ := logs Y hYA hY4 _ (hA Y hYA).2
  have U1 := u1 Y hY
  have U3 := u3 Y hY
  have L1 := l1 Y hY
  have L3 := l3 Y hY
  have Λ0 : 0 ≤ Real.log (Real.log Y) - Real.log (Real.log y) := by
    have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    have := Real.log_le_log ly (Real.log_le_log (by positivity) (Nat.cast_le.mpr hY))
    linarith
  set Λ := Real.log (Real.log Y) - Real.log (Real.log y)
  set c := Real.log (1 + 2 * ε) - Real.log (1 - 2 * ε)
  have up1 : Real.log (mertens (rootWeight 1) Y) - Real.log (mertens (rootWeight 1) y) ≤ Λ + c := by
    linarith
  have up3 : Real.log (mertens (rootWeight 3) Y) - Real.log (mertens (rootWeight 3) y) ≤ Λ + c := by
    linarith
  have lo1 : Λ - c ≤ Real.log (mertens (rootWeight 1) Y) - Real.log (mertens (rootWeight 1) y) := by
    linarith
  have lo3 : Λ - c ≤ Real.log (mertens (rootWeight 3) Y) - Real.log (mertens (rootWeight 3) y) := by
    linarith
  have pe : 0 ≤ 1 + 2 * ε := by linarith
  have me : 0 ≤ 1 - 2 * ε := by linarith
  have c0 : 0 ≤ c := by
    have := Real.log_le_log (by linarith : (0:ℝ) < 1 - 2 * ε) (by linarith : 1 - 2 * ε ≤ 1 + 2 * ε)
    linarith
  rw [split, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left lo1 me, mul_le_mul_of_nonneg_left lo3 me,
      mul_nonneg e0.le Λ0]
  · nlinarith [mul_le_mul_of_nonneg_left up1 pe, mul_le_mul_of_nonneg_left up3 pe,
      mul_nonneg e0.le Λ0, mul_nonneg e0.le c0]

theorem ceil_sub_one_bounds {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) ∧ ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := by
  have c1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    rw [Nat.ceil_eq_zero] at h
    linarith)
  rw [Nat.cast_sub c1, Nat.cast_one]
  have a := Nat.le_ceil x
  have b := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ x)
  constructor <;> linarith

theorem tendsto_log_ceil {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun w : ℝ => Real.log ((⌈w ^ β⌉₊ - 1 : ℕ) : ℝ) / Real.log w) atTop (𝓝 β) := by
  have big : ∀ᶠ w : ℝ in atTop, 2 ≤ w ^ β ∧ 1 < w := by
    have t := (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (2:ℝ))
    filter_upwards [t, eventually_gt_atTop 1] with w a b using ⟨a, b⟩
  have lower : Tendsto (fun w : ℝ => β - Real.log 2 / Real.log w) atTop (𝓝 β) := by
    have := (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul (Real.log 2)
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := β)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [big] with w ⟨h2, h1⟩
    have lw := Real.log_pos h1
    obtain ⟨a, _⟩ := ceil_sub_one_bounds h2
    have pos : 0 < w ^ β / 2 := by positivity
    have l := Real.log_le_log pos a
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by linarith)] at l
    rw [le_div_iff₀ lw, sub_mul, div_mul_cancel₀ _ lw.ne']
    linarith
  · filter_upwards [big] with w ⟨h2, h1⟩
    have lw := Real.log_pos h1
    obtain ⟨a, b⟩ := ceil_sub_one_bounds h2
    have l := Real.log_le_log (by linarith [show 0 < w ^ β / 2 by positivity]) b.le
    rw [Real.log_rpow (by linarith)] at l
    rw [div_le_iff₀ lw]
    linarith

theorem tendsto_loglog_ceil {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun w : ℝ => Real.log (Real.log ((⌈w ^ β⌉₊ - 1 : ℕ) : ℝ)) -
      Real.log (Real.log ((⌈w ^ α⌉₊ - 1 : ℕ) : ℝ))) atTop (𝓝 (Real.log (β / α))) := by
  have tb := (Real.continuousAt_log hβ.ne').tendsto.comp (tendsto_log_ceil hβ)
  have ta := (Real.continuousAt_log hα.ne').tendsto.comp (tendsto_log_ceil hα)
  rw [Real.log_div hβ.ne' hα.ne']
  refine (tb.sub ta).congr' ?_
  have big : ∀ᶠ w : ℝ in atTop, 4 ≤ w ^ β ∧ 4 ≤ w ^ α ∧ 1 < w := by
    have t1 := (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (4:ℝ))
    have t2 := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (4:ℝ))
    filter_upwards [t1, t2, eventually_gt_atTop 1] with w a b c using ⟨a, b, c⟩
  filter_upwards [big] with w ⟨h2, h3, h1⟩
  have lw := Real.log_pos h1
  have pb : 0 < Real.log ((⌈w ^ β⌉₊ - 1 : ℕ) : ℝ) := by
    obtain ⟨a, _⟩ := ceil_sub_one_bounds (by linarith : (2:ℝ) ≤ w ^ β)
    exact Real.log_pos (by linarith)
  have pa : 0 < Real.log ((⌈w ^ α⌉₊ - 1 : ℕ) : ℝ) := by
    obtain ⟨a, _⟩ := ceil_sub_one_bounds (by linarith : (2:ℝ) ≤ w ^ α)
    exact Real.log_pos (by linarith)
  simp only [Function.comp_apply]
  rw [Real.log_div pb.ne' lw.ne', Real.log_div pa.ne' lw.ne']
  ring

theorem tendsto_ceil_rpow {α : ℝ} (hα : 0 < α) :
    Tendsto (fun w : ℝ => ⌈w ^ α⌉₊ - 1) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have t := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop ((b : ℝ) + 2))
  filter_upwards [t] with w h
  have : (b : ℝ) + 2 ≤ ⌈w ^ α⌉₊ := h.trans (Nat.le_ceil _)
  have : b + 2 ≤ ⌈w ^ α⌉₊ := by exact_mod_cast this
  omega

theorem ceil_rpow_mono {α β w : ℝ} (hαβ : α ≤ β) (hw : 1 ≤ w) : ⌈w ^ α⌉₊ ≤ ⌈w ^ β⌉₊ :=
  Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hw hαβ)

theorem tendsto_sum_localDensity {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun w : ℝ => ∑ p ∈ (Ico ⌈w ^ α⌉₊ ⌈w ^ β⌉₊).filter Nat.Prime, localDensity p) atTop
      (𝓝 (2 * Real.log (β / α))) := by
  have hβ : 0 < β := hα.trans hαβ
  set ℓ := Real.log (β / α) with hℓ
  have ℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (4 * (ℓ + 2)) := by positivity
  have um := (tendsto_ceil_rpow hα).eventually (sum_localDensity_bounds hδ)
  have conv := (Metric.tendsto_nhds.mp (tendsto_loglog_ceil hα hβ)) (min 1 (ε / 8))
    (lt_min one_pos (by positivity))
  have big : ∀ᶠ w : ℝ in atTop, 2 ≤ w ^ α ∧ 1 ≤ w := by
    have t := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (2:ℝ))
    filter_upwards [t, eventually_ge_atTop 1] with w a b using ⟨a, b⟩
  filter_upwards [um, conv, big] with w hu hc ⟨h2, h1⟩
  have c1 : 1 ≤ ⌈w ^ α⌉₊ := by
    have := Nat.le_ceil (w ^ α)
    have : (1:ℝ) ≤ ⌈w ^ α⌉₊ := by linarith
    exact_mod_cast this
  have mono := ceil_rpow_mono hαβ.le h1
  rw [primes_Ico_eq c1]
  have b := hu (⌈w ^ β⌉₊ - 1) (by omega)
  rw [Real.dist_eq] at hc ⊢
  set Λ := Real.log (Real.log ((⌈w ^ β⌉₊ - 1 : ℕ) : ℝ)) -
    Real.log (Real.log ((⌈w ^ α⌉₊ - 1 : ℕ) : ℝ))
  have hc' : |Λ - ℓ| < min 1 (ε / 8) := hc
  have m1 : min 1 (ε / 8) ≤ 1 := min_le_left _ _
  have m2 : min 1 (ε / 8) ≤ ε / 8 := min_le_right _ _
  rw [abs_lt] at hc'
  rw [abs_le] at b
  have key : ε / (4 * (ℓ + 2)) * (Λ + 1) ≤ ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [abs_lt]
  constructor <;> nlinarith

theorem exp_neg_le_one_sub {t : ℝ} (_h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp (-t - 2 * t ^ 2) ≤ 1 - t := by
  have pos : 0 < 1 - t := by linarith
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at b
  have c : (1 - t)⁻¹ - 1 ≤ t + 2 * t ^ 2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ pos]
    nlinarith
  calc Real.exp (-t - 2 * t ^ 2) ≤ Real.exp (Real.log (1 - t)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 - t := Real.exp_log pos

theorem intervalProduct_bounds {a b : ℕ} :
    Real.exp (-(∑ p ∈ (Ico a b).filter Nat.Prime, localDensity p) -
        2 * ∑ p ∈ (Ico a b).filter Nat.Prime, localDensity p ^ 2) ≤
      intervalProduct localDensity a b ∧
    intervalProduct localDensity a b ≤
      Real.exp (-(∑ p ∈ (Ico a b).filter Nat.Prime, localDensity p)) := by
  unfold intervalProduct
  constructor
  · rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun q _ => (Real.exp_pos _).le) fun q hq => ?_
    have pr := (mem_filter.mp hq).2
    have := exp_neg_le_one_sub (localDensity_nonneg q) (localDensity_le_half pr)
    linarith
  · rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun q hq => ?_) fun q _ => ?_
    · linarith [localDensity_lt_one (mem_filter.mp hq).2]
    · linarith [Real.add_one_le_exp (-localDensity q)]

theorem sum_localDensity_sq_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ p ∈ (Ico a b).filter Nat.Prime, localDensity p ^ 2 ≤ 16 / (a - 1) := by
  have sub : (Ico a b).filter Nat.Prime ⊆ Ioc (a - 1) b := by
    intro q hq
    have := mem_Ico.mp (mem_filter.mp hq).1
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have a1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  calc ∑ p ∈ (Ico a b).filter Nat.Prime, localDensity p ^ 2
      ≤ ∑ p ∈ (Ico a b).filter Nat.Prime, 16 * ((p : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun q hq => ?_
        have pr := (mem_filter.mp hq).2
        have q0 : (0:ℝ) < q := by exact_mod_cast pr.pos
        have h := localDensity_le pr
        have h0 := localDensity_nonneg q
        calc localDensity q ^ 2 ≤ (4 / q) ^ 2 := by gcongr
          _ = 16 * ((q : ℝ) ^ 2)⁻¹ := by field_simp; norm_num
    _ ≤ ∑ p ∈ Ioc (a - 1) b, 16 * ((p : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ = 16 * ∑ p ∈ Ioc (a - 1) b, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
    _ ≤ 16 * ((a - 1 : ℕ) : ℝ)⁻¹ := by
        by_cases h : a - 1 ≤ b
        · gcongr
          refine (sum_Ioc_inv_sq_le_sub (by omega) h).trans ?_
          have : (0:ℝ) ≤ (b : ℝ)⁻¹ := by positivity
          linarith
        · rw [Ioc_eq_empty (by omega), sum_empty]
          have : (0:ℝ) ≤ ((a - 1 : ℕ) : ℝ)⁻¹ := by positivity
          linarith
    _ = 16 / (a - 1) := by
        rw [a1, div_eq_mul_inv]

theorem tendsto_intervalProduct {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun w : ℝ => intervalProduct localDensity ⌈w ^ α⌉₊ ⌈w ^ β⌉₊) atTop
      (𝓝 ((α / β) ^ 2)) := by
  have S := tendsto_sum_localDensity hα hαβ
  have sq : Tendsto (fun w : ℝ => ∑ p ∈ (Ico ⌈w ^ α⌉₊ ⌈w ^ β⌉₊).filter Nat.Prime,
      localDensity p ^ 2) atTop (𝓝 0) := by
    have up : Tendsto (fun w : ℝ => 16 / ((⌈w ^ α⌉₊ : ℝ) - 1)) atTop (𝓝 0) := by
      have t : Tendsto (fun w : ℝ => (⌈w ^ α⌉₊ : ℝ) - 1) atTop atTop := by
        refine tendsto_atTop_mono (fun w => ?_)
          (tendsto_atTop_add_const_right atTop (-1) (tendsto_rpow_atTop hα))
        linarith [Nat.le_ceil (w ^ α)]
      simpa [div_eq_mul_inv] using t.inv_tendsto_atTop.const_mul 16
    have big : ∀ᶠ w : ℝ in atTop, 2 ≤ ⌈w ^ α⌉₊ := by
      have t := (tendsto_ceil_rpow hα).eventually (eventually_ge_atTop 2)
      filter_upwards [t] with w h
      omega
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · exact Eventually.of_forall fun w => sum_nonneg fun _ _ => sq_nonneg _
    · filter_upwards [big] with w h
      exact sum_localDensity_sq_le h
  have target : (α / β) ^ 2 = Real.exp (-(2 * Real.log (β / α))) := by
    have pos : 0 < α / β := div_pos hα (hα.trans hαβ)
    rw [show -(2 * Real.log (β / α)) = ((2:ℕ):ℝ) * Real.log (α / β) by
      rw [show β / α = (α / β)⁻¹ by rw [inv_div], Real.log_inv]; push_cast; ring,
      ← Real.log_pow, Real.exp_log (pow_pos pos 2)]
  rw [target]
  have up := (Real.continuous_exp.tendsto _).comp S.neg
  have lo := (Real.continuous_exp.tendsto _).comp (S.neg.sub (sq.const_mul 2))
  rw [mul_zero, sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo up (fun w => ?_) fun w => ?_
  · exact intervalProduct_bounds.1
  · exact intervalProduct_bounds.2

theorem hasWeightedPNT_one : HasWeightedPNT (fun _ => 1) := by
  have t := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (Nat.coprime_one_left 1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [Nat.totient_one, Nat.cast_one, inv_one] at t
  refine ⟨fun p => by norm_num, t.congr ?_⟩
  intro n
  have eq : ((Ioc 0 n).filter fun p => p.Prime ∧ p ≡ 1 [MOD 1]) = Nat.primesLE n := by
    ext p
    simp only [mem_filter, mem_Ioc, Nat.mem_primesLE, Nat.modEq_one, and_true]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  simp only [Function.comp_apply, Nat.floor_natCast, eq, theta, one_mul]

theorem sum_log_div_le {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ (1 + η) * Real.log n := by
  have law := hasWeightedPNT_one.eventually_mertens_bounds (by positivity : 0 < min (η / 2) (1 / 2))
    (by have := min_le_right (η / 2) (1 / 2); linarith)
  filter_upwards [law] with n h
  have m : min (η / 2) (1 / 2) ≤ η / 2 := min_le_left _ _
  have e : mertens (fun _ => 1) n = 1 + ∑ p ∈ Nat.primesLE n, Real.log p / p := by
    simp [mertens]
  have ln := Real.log_natCast_nonneg n
  nlinarith [h.2]

theorem sum_localDensity_mul_log_le {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    ∑ p ∈ Nat.primesLE n, localDensity p * Real.log p ≤ (2 + η) * Real.log n := by
  set ε := min (η / 4) (1 / 4) with hε
  have e0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have e1 : ε ≤ η / 4 := min_le_left _ _
  have law1 :=
    (rootWeight_hasWeightedPNT (Or.inl rfl : (1:ℕ) = 1 ∨ (1:ℕ) = 3)).eventually_mertens_bounds e0
    (by have := min_le_right (η / 4) (1 / 4); linarith)
  have law3 :=
    (rootWeight_hasWeightedPNT (Or.inr rfl : (3:ℕ) = 1 ∨ (3:ℕ) = 3)).eventually_mertens_bounds e0
    (by have := min_le_right (η / 4) (1 / 4); linarith)
  filter_upwards [law1, law3] with n h1 h3
  have term : ∀ p ∈ Nat.primesLE n, localDensity p * Real.log p ≤
      (if p ≤ 3 then 1 else 0) +
        (rootWeight 1 p * Real.log p / p + rootWeight 3 p * Real.log p / p) := by
    intro p hp
    have pr := (Nat.mem_primesLE.mp hp).2
    have lp := Real.log_natCast_nonneg p
    have p0 : (0:ℝ) < p := by exact_mod_cast pr.pos
    have nn : 0 ≤ rootWeight 1 p * Real.log p / p + rootWeight 3 p * Real.log p / p := by
      have := rootWeight_nonneg 1 p
      have := rootWeight_nonneg 3 p
      positivity
    split_ifs with h
    · have half := localDensity_le_half pr
      have l2 : Real.log p ≤ 2 := by
        have := Real.log_le_sub_one_of_pos p0
        have : (p : ℝ) ≤ 3 := by exact_mod_cast h
        linarith
      nlinarith [localDensity_nonneg p]
    · rw [localDensity_eq pr (by omega)]
      apply le_of_eq
      ring
  have small : ∑ p ∈ Nat.primesLE n, (if p ≤ 3 then (1:ℝ) else 0) ≤ 2 := by
    rw [← sum_filter]
    have sub : (Nat.primesLE n).filter (· ≤ 3) ⊆ {2, 3} := by
      intro p hp
      obtain ⟨hp, h3⟩ := mem_filter.mp hp
      have pr := (Nat.mem_primesLE.mp hp).2
      have := pr.two_le
      simp only [mem_insert, mem_singleton]
      interval_cases p <;> simp_all
    calc ∑ p ∈ (Nat.primesLE n).filter (· ≤ 3), (1:ℝ) = ((Nat.primesLE n).filter (· ≤ 3)).card :=
          by simp
      _ ≤ ({2, 3} : Finset ℕ).card := by exact_mod_cast card_le_card sub
      _ = 2 := by simp
  have e1' : mertens (rootWeight 1) n =
      1 + ∑ p ∈ Nat.primesLE n, rootWeight 1 p * Real.log p / p := rfl
  have e3' : mertens (rootWeight 3) n =
      1 + ∑ p ∈ Nat.primesLE n, rootWeight 3 p * Real.log p / p := rfl
  have tot := sum_le_sum term
  rw [sum_add_distrib, sum_add_distrib] at tot
  have ln := Real.log_natCast_nonneg n
  nlinarith [h1.2, h3.2]

theorem log_sub_one_ge {p : ℕ} (hp : 3 ≤ p) : Real.log p / 2 ≤ Real.log ((p - 1 : ℕ) : ℝ) := by
  have c : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [c, div_le_iff₀ (by norm_num), mul_comm, ← Real.log_rpow (by
    have : (3:ℝ) ≤ p := by exact_mod_cast hp
    linarith)]
  have : (3:ℝ) ≤ p := by exact_mod_cast hp
  apply Real.log_le_log (by linarith)
  rw [show ((p:ℝ) - 1) ^ (2:ℝ) = ((p:ℝ) - 1) ^ 2 by norm_cast]
  nlinarith

theorem intervalProduct_ge : ∀ᶠ p : ℕ in atTop, ∀ n ≥ p,
    (Real.log p / Real.log n) ^ 3 ≤ 60 * intervalProduct localDensity p n := by
  have um := (tendsto_sub_atTop_nat 1).eventually (sum_localDensity_bounds one_pos)
  filter_upwards [um, eventually_ge_atTop 34] with p hu h34 n hn
  have e : (Ico p n).filter Nat.Prime = primesIoc (p - 1) (n - 1) := primes_Ico_eq (by omega)
  have b := hu (n - 1) (by omega)
  rw [abs_le] at b
  obtain ⟨lo, _⟩ := intervalProduct_bounds (a := p) (b := n)
  have sq := sum_localDensity_sq_le (a := p) (b := n) (by omega)
  rw [e] at lo sq
  have p33 : (33:ℝ) ≤ p := by exact_mod_cast (by omega : 33 ≤ p)
  have sq' : 16 / ((p:ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set Λ := Real.log (Real.log ((n - 1 : ℕ) : ℝ)) - Real.log (Real.log ((p - 1 : ℕ) : ℝ))
  have lp1 : 0 < Real.log ((p - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p - 1))
  have ln1 : 0 < Real.log ((n - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n - 1))
  have lnn : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1)) (by exact_mod_cast (by omega))
  have lp := log_sub_one_ge (p := p) (by omega)
  have lpn : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have step1 : Real.exp (-3 * Λ - 2) ≤ intervalProduct localDensity p n := by
    refine le_trans (Real.exp_le_exp.mpr ?_) lo
    linarith
  have step2 : Real.exp (-3 * Λ) =
      (Real.log ((p - 1 : ℕ) : ℝ) / Real.log ((n - 1 : ℕ) : ℝ)) ^ 3 := by
    rw [show -3 * Λ = ((3:ℕ):ℝ) * (Real.log (Real.log ((p - 1 : ℕ) : ℝ)) -
      Real.log (Real.log ((n - 1 : ℕ) : ℝ))) by push_cast; ring, Real.exp_nat_mul, Real.exp_sub,
      Real.exp_log lp1, Real.exp_log ln1]
  have step3 : Real.log p / Real.log n ≤
      2 * (Real.log ((p - 1 : ℕ) : ℝ) / Real.log ((n - 1 : ℕ) : ℝ)) := by
    calc Real.log p / Real.log n ≤ (2 * Real.log ((p - 1 : ℕ) : ℝ)) / Real.log n :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (2 * Real.log ((p - 1 : ℕ) : ℝ)) / Real.log ((n - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) ln1 lnn
      _ = 2 * (Real.log ((p - 1 : ℕ) : ℝ) / Real.log ((n - 1 : ℕ) : ℝ)) := by ring
  have e2 : Real.exp 2 ≤ 7.5 := by
    have := Real.exp_one_lt_d9
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have step4 : Real.exp (-3 * Λ) ≤ 7.5 * Real.exp (-3 * Λ - 2) := by
    rw [Real.exp_sub]
    rw [mul_div_assoc', le_div_iff₀ (Real.exp_pos 2)]
    nlinarith [Real.exp_pos (-3 * Λ)]
  have q0 : 0 ≤ Real.log p / Real.log n := div_nonneg lpn (by linarith)
  calc (Real.log p / Real.log n) ^ 3
      ≤ (2 * (Real.log ((p - 1 : ℕ) : ℝ) / Real.log ((n - 1 : ℕ) : ℝ))) ^ 3 :=
        pow_le_pow_left₀ q0 step3 3
    _ = 8 * Real.exp (-3 * Λ) := by rw [step2]; ring
    _ ≤ 60 * intervalProduct localDensity p n := by nlinarith

end
end B0141
