module

public import SelbergOrthogonality.ShortPrimes.Grid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

open Finset Real ArithmeticFunction MeasureTheory Chebyshev

namespace Selberg.ShortPrimes

theorem errPsi_measurable : Measurable errPsi :=
  psi_mono.measurable.sub measurable_id

theorem abs_errPsi_le {y R : ℝ} (hy : |y| ≤ R) : |errPsi y| ≤ ψ R + R := by
  have h1 := psi_nonneg y
  have h2 : ψ y ≤ ψ R := psi_mono (le_of_abs_le hy)
  have h3 := abs_le.mp hy
  rw [errPsi, abs_le]
  constructor <;> linarith

theorem intervalIntegrable_sq_inc (c u v : ℝ) :
    IntervalIntegrable (fun x => (errPsi (x + c) - errPsi x) ^ 2) volume u v := by
  rw [intervalIntegrable_iff]
  set R := |u| + |v| + |c|
  refine Measure.integrableOn_of_bounded (M := (2 * (ψ R + R)) ^ 2)
    ((measure_mono Set.uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
    ((((errPsi_measurable.comp (measurable_add_const c)).sub errPsi_measurable).pow_const
      2).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx' := Set.uIoc_subset_uIcc hx
  rw [Set.mem_uIcc] at hx'
  have hxR : |x| ≤ |u| + |v| := by
    rw [abs_le]
    rcases hx' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;>
      linarith [neg_abs_le u, le_abs_self u, neg_abs_le v, le_abs_self v]
  have hc := abs_nonneg c
  have e1 : |errPsi (x + c)| ≤ ψ R + R :=
    abs_errPsi_le ((abs_add_le x c).trans (by simp only [R]; linarith))
  have e2 : |errPsi x| ≤ ψ R + R := abs_errPsi_le (by simp only [R]; linarith)
  have e3 : |errPsi (x + c) - errPsi x| ≤ 2 * (ψ R + R) :=
    (abs_sub _ _).trans (by linarith)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) e3 2

theorem shift_sum_le {F : ℝ → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hFi : ∀ u v, IntervalIntegrable F volume u v) {e : ℕ → ℝ} (he : Monotone e) (n M : ℕ) :
    ∑ m ∈ range M, ∫ x in e m..e (m + n), F x ≤ n * ∫ x in e 0..e (M + n), F x := by
  have h1 : ∀ m, ∫ x in e m..e (m + n), F x =
      ∑ j ∈ range n, ∫ x in e (m + j)..e (m + j + 1), F x := fun m =>
    (intervalIntegral.sum_integral_adjacent_intervals (a := fun j => e (m + j))
      (fun k _ => hFi _ _)).symm
  have h3 : ∀ j, ∑ m ∈ range M, ∫ x in e (m + j)..e (m + j + 1), F x =
      ∫ x in e j..e (M + j), F x := by
    intro j
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F)
      (a := fun m => e (m + j)) (n := M) (fun k _ => hFi _ _)
    simp only [zero_add] at this
    rw [← this]
    refine sum_congr rfl fun m _ => ?_
    rw [Nat.add_right_comm]
  calc ∑ m ∈ range M, ∫ x in e m..e (m + n), F x
      = ∑ m ∈ range M, ∑ j ∈ range n, ∫ x in e (m + j)..e (m + j + 1), F x :=
        sum_congr rfl fun m _ => h1 m
    _ = ∑ j ∈ range n, ∑ m ∈ range M, ∫ x in e (m + j)..e (m + j + 1), F x := sum_comm
    _ = ∑ j ∈ range n, ∫ x in e j..e (M + j), F x := sum_congr rfl fun j _ => h3 j
    _ ≤ ∑ j ∈ range n, ∫ x in e 0..e (M + n), F x := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j < n := mem_range.mp hj
        exact intervalIntegral.integral_mono_interval (he (Nat.zero_le j)) (he (by omega))
          (he (by omega)) (Filter.Eventually.of_forall fun x => hF0 x) (hFi _ _)
    _ = n * ∫ x in e 0..e (M + n), F x := by rw [sum_const, card_range, nsmul_eq_mul]

theorem sum_blocks (f : ℕ → ℝ) (b K : ℕ) :
    ∑ k ∈ range K, ∑ m ∈ Ico (k * b) ((k + 1) * b), f m = ∑ m ∈ range (K * b), f m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, range_eq_Ico, range_eq_Ico,
      sum_Ico_consecutive _ (Nat.zero_le _) (Nat.mul_le_mul_right b (Nat.le_succ K))]

theorem sum_cellSq_le (g H : ℝ) (ℓ K : ℕ) :
    ∑ k ∈ range K, cellSq g H ℓ k ≤
      2 * ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g H ℓ m ^ 2 := by
  set f : ℕ → ℝ := fun m => cellErr g H ℓ m ^ 2
  set A : ℕ → ℝ := fun k => ∑ m ∈ Ico (k * 2 ^ ℓ) ((k + 1) * 2 ^ ℓ), f m
  have hA0 : ∀ k, 0 ≤ A k := fun k => sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : ∀ k, cellSq g H ℓ k = A k + A (k + 1) := by
    intro k
    simp only [cellSq, A, f]
    rw [sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (Nat.le_succ k))
      (Nat.mul_le_mul_right _ (by omega))]
  have hS := sum_blocks f (2 ^ ℓ) (K + 1)
  have h1 : ∑ k ∈ range K, A k ≤ ∑ k ∈ range (K + 1), A k := by
    rw [sum_range_succ]
    linarith [hA0 K]
  have h2 : ∑ k ∈ range K, A (k + 1) ≤ ∑ k ∈ range (K + 1), A k := by
    rw [sum_range_succ']
    linarith [hA0 0]
  simp only [hsplit, sum_add_distrib]
  have : ∑ k ∈ range (K + 1), A k = ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g H ℓ m ^ 2 := hS
  linarith

theorem delta_empty : Delta ∅ = 0 := by
  simp [Delta]

theorem delta_sq_le {J : Set ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hJ : J.OrdConnected)
    (hsub : J ⊆ Set.Icc s t) :
    ∃ u v, s ≤ u ∧ u ≤ v ∧ v ≤ t ∧
      Delta J ^ 2 ≤ 2 * (errPsi v - errPsi u) ^ 2 + 8 * Real.log (t + 1) ^ 2 := by
  rcases J.eq_empty_or_nonempty with hJe | hne
  · refine ⟨s, s, le_rfl, le_rfl, hst, ?_⟩
    rw [hJe, delta_empty]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  obtain ⟨h1, h2, h3, h4, h5⟩ := ordConnected_bounds hJ hne hsub
  refine ⟨sInf J, sSup J, h3, h4, h5, ?_⟩
  have hd := abs_delta_sub_le (hs.trans h3) h4 h5 h1 h2
  rw [delta_Ioc_eq_err (hs.trans h3) h4] at hd
  set D := errPsi (sSup J) - errPsi (sInf J)
  set E := Delta J - D
  have hE : E ^ 2 ≤ (2 * Real.log (t + 1)) ^ 2 := by
    rw [← sq_abs E]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have : Delta J = D + E := by simp only [E]; ring
  rw [this]
  nlinarith [sq_nonneg (D - E)]

theorem one_le_two_log {X : ℝ} (hX : 2 ≤ X) : 1 ≤ 2 * Real.log X := by
  have h1 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have h2 := Real.log_two_gt_d9
  linarith

theorem log_le_kappa {c X : ℝ} (hc : 0 ≤ c) (hX : 2 ≤ X) :
    Real.log (c * X + 2) ≤ (2 * Real.log (c + 1) + 1) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have h1 : Real.log (c * X + 2) ≤ Real.log ((c + 1) * X) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_mul (by positivity) hX0.ne'] at h1
  have h2 := one_le_two_log hX
  have h3 : 0 ≤ Real.log (c + 1) := Real.log_nonneg (by linarith)
  nlinarith

theorem cellErr_eq (g H : ℝ) (ℓ m : ℕ) :
    cellErr g H ℓ m = errPsi (g + m * (H / 2 ^ ℓ) + H / 2 ^ ℓ) - errPsi (g + m * (H / 2 ^ ℓ)) := by
  simp only [cellErr, gridPt]
  rw [show g + ((m + 1 : ℕ) : ℝ) * (H / 2 ^ ℓ) = g + m * (H / 2 ^ ℓ) + H / 2 ^ ℓ by push_cast; ring]

theorem intervalIntegrable_cellErr_sq (H : ℝ) (ℓ m : ℕ) (u v : ℝ) :
    IntervalIntegrable (fun g => cellErr g H ℓ m ^ 2) volume u v := by
  have := (intervalIntegrable_sq_inc (H / 2 ^ ℓ) (u + m * (H / 2 ^ ℓ))
    (v + m * (H / 2 ^ ℓ))).comp_add_right (m * (H / 2 ^ ℓ))
  rw [add_sub_cancel_right, add_sub_cancel_right] at this
  simp only [cellErr_eq]
  exact this

theorem integral_cellErr_le {a h : ℝ} (hh : 0 < h) (ℓ M : ℕ) :
    ∫ g in a - h..a, ∑ m ∈ range M, cellErr g h ℓ m ^ 2 ≤
      2 ^ ℓ * ∫ x in a - h..a - h + ((M + 2 ^ ℓ : ℕ) : ℝ) * (h / 2 ^ ℓ),
        (errPsi (x + h / 2 ^ ℓ) - errPsi x) ^ 2 := by
  have hmono : Monotone fun t : ℕ => a - h + (t : ℝ) * (h / 2 ^ ℓ) := fun s t hst => by
    simp only
    gcongr
  have key := shift_sum_le (F := fun x => (errPsi (x + h / 2 ^ ℓ) - errPsi x) ^ 2)
    (fun x => sq_nonneg _) (fun u v => intervalIntegrable_sq_inc _ u v) hmono (2 ^ ℓ) M
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_pow, Nat.cast_ofNat] at key
  rw [intervalIntegral.integral_finsetSum fun m _ => intervalIntegrable_cellErr_sq h ℓ m _ _]
  refine le_trans (le_of_eq ?_) key
  refine sum_congr rfl fun m _ => ?_
  have h2 := intervalIntegral.integral_comp_add_right (a := a - h) (b := a)
    (fun x => (errPsi (x + h / 2 ^ ℓ) - errPsi x) ^ 2) ((m : ℝ) * (h / 2 ^ ℓ))
  simp only [cellErr_eq]
  rw [h2]
  congr 1
  push_cast
  field_simp
  ring

theorem sq_err_block_le {g h a u v B : ℝ} {k L : ℕ} (hh : 0 < h) (hg1 : a - h ≤ g) (hg2 : g ≤ a)
    (hg0 : 0 ≤ g) (hL : h / 2 ^ L ≤ 2) (hu : a + k * h ≤ u) (huv : u ≤ v)
    (hv : v ≤ a + (k + 1) * h) (hvB : v ≤ B) :
    (errPsi v - errPsi u) ^ 2 ≤
      12 * ((L + 2) * ∑ ℓ ∈ range (L + 1), cellSq g h ℓ k + (2 * Real.log (B + 2) + 2) ^ 2) := by
  have hk0 : (0 : ℝ) ≤ k * h := by positivity
  have hw : ∀ w, a + k * h ≤ w → w ≤ a + (k + 1) * h → w ≤ B →
      (errPsi w - errPsi (g + k * h)) ^ 2 ≤
        3 * ((L + 2) * ∑ ℓ ∈ range (L + 1), cellSq g h ℓ k + (2 * Real.log (B + 2) + 2) ^ 2) := by
    intro w hw1 hw2 hwB
    have h1 := sq_errPsi_sub_le (L := L) hg0 hh hL (by linarith : g + k * h ≤ w)
      (by nlinarith : w ≤ g + (k + 2) * h)
    have hlog0 : 0 ≤ Real.log (w + 2) := Real.log_nonneg (by linarith)
    have hlog : Real.log (w + 2) ≤ Real.log (B + 2) := Real.log_le_log (by linarith) (by linarith)
    have hb : (2 * Real.log (w + 2) + 2) ^ 2 ≤ (2 * Real.log (B + 2) + 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hs : 2 * cellSq g h 0 k + L * ∑ ℓ ∈ range L, cellSq g h (ℓ + 1) k ≤
        (L + 2) * ∑ ℓ ∈ range (L + 1), cellSq g h ℓ k := by
      rw [sum_range_succ']
      have p1 := cellSq_nonneg g h 0 k
      have p2 : 0 ≤ ∑ ℓ ∈ range L, cellSq g h (ℓ + 1) k :=
        sum_nonneg fun _ _ => cellSq_nonneg _ _ _ _
      have p3 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith
    linarith
  have e1 := hw v (by linarith) hv hvB
  have e2 := hw u hu (by linarith) (by linarith)
  nlinarith [sq_nonneg (errPsi v - errPsi (g + k * h) + (errPsi u - errPsi (g + k * h)))]

theorem sq_le_four_mul_pow_four {l : ℝ} (hl : 1 ≤ 2 * l) : l ^ 2 ≤ 4 * l ^ 4 := by
  have h1 : 0 ≤ 4 * l ^ 2 - 1 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg l) h1]

private theorem integral_tiling_level_le {c₁ c₂ C₀ C₁ X h a : ℝ} {K ℓ : ℕ}
    (hC₀ : ∀ X h : ℝ, 2 ≤ X → 1 ≤ h → h ≤ X →
      ∫ x in c₁ / 2 * X..(c₂ + c₁) * X, Delta (Set.Ioc x (x + h)) ^ 2 ≤ C₀ * X * h * Real.log X ^ 2)
    (hC : C₀ ≤ C₁) (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (hX : 2 ≤ X) (hh0 : 0 < h) (hhX : h ≤ X) (hh4 : h ≤ c₁ * X / 4)
    (ha : c₁ * X ≤ a) (haK : a + K * h ≤ c₂ * X) (hpow : (2 : ℝ) ^ ℓ ≤ h) :
    ∫ g in a - h..a, ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g h ℓ m ^ 2 ≤
      C₁ * X * h * Real.log X ^ 2 := by
  have hX0 : 0 < X := by linarith only [hX]
  have hc₁X : 0 < c₁ * X := mul_pos hc₁ hX0
  have hcdX : c₁ * X < c₂ * X := mul_lt_mul_of_pos_right hc hX0
  have hp : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hH1 : 1 ≤ h / 2 ^ ℓ := by
    rw [le_div_iff₀ hp]
    simpa only [one_mul] using hpow
  have hH2 : h / 2 ^ ℓ ≤ X := (div_le_self hh0.le (one_le_pow₀ (by norm_num))).trans hhX
  have i1 := integral_cellErr_le (a := a) hh0 ℓ ((K + 1) * 2 ^ ℓ)
  have hend : a - h + (((K + 1) * 2 ^ ℓ + 2 ^ ℓ : ℕ) : ℝ) * (h / 2 ^ ℓ) = a + (K + 1) * h := by
    push_cast
    field_simp
    ring
  rw [hend] at i1
  have hKh : (0 : ℝ) ≤ K * h := by positivity
  have i2 : ∫ x in a - h..a + (K + 1) * h, (errPsi (x + h / 2 ^ ℓ) - errPsi x) ^ 2 ≤
      ∫ x in c₁ / 2 * X..(c₂ + c₁) * X, (errPsi (x + h / 2 ^ ℓ) - errPsi x) ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (intervalIntegrable_sq_inc _ _ _)
  have i3 : ∫ x in c₁ / 2 * X..(c₂ + c₁) * X, (errPsi (x + h / 2 ^ ℓ) - errPsi x) ^ 2 =
      ∫ x in c₁ / 2 * X..(c₂ + c₁) * X, Delta (Set.Ioc x (x + h / 2 ^ ℓ)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
    rw [delta_Ioc_eq_err hx0 (by linarith)]
  have i4 := hC₀ X (h / 2 ^ ℓ) hX hH1 hH2
  have i5 : C₀ * X * (h / 2 ^ ℓ) * Real.log X ^ 2 ≤ C₁ * X * (h / 2 ^ ℓ) * Real.log X ^ 2 := by
    have : 0 ≤ X * (h / 2 ^ ℓ) * Real.log X ^ 2 := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC this
  calc ∫ g in a - h..a, ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g h ℓ m ^ 2
      ≤ 2 ^ ℓ * ∫ x in a - h..a + (K + 1) * h, (errPsi (x + h / 2 ^ ℓ) - errPsi x) ^ 2 := i1
    _ ≤ 2 ^ ℓ * ∫ x in c₁ / 2 * X..(c₂ + c₁) * X, Delta (Set.Ioc x (x + h / 2 ^ ℓ)) ^ 2 := by
        rw [← i3]
        exact mul_le_mul_of_nonneg_left i2 hp.le
    _ ≤ 2 ^ ℓ * (C₁ * X * (h / 2 ^ ℓ) * Real.log X ^ 2) := mul_le_mul_of_nonneg_left (i4.trans i5) hp.le
    _ = C₁ * X * h * Real.log X ^ 2 := by field_simp

private theorem delta_sq_sum_le_cells {a B g h : ℝ} {K L : ℕ}
    (hh0 : 0 < h) (ha0 : 0 ≤ a) (haK : a + K * h ≤ B)
    (hg : g ∈ Set.Icc (a - h) a) (hg0 : 0 ≤ g) (hL2 : h / 2 ^ L ≤ 2)
    (J : ℕ → Set ℝ)
    (hJ : ∀ k < K, (J k).OrdConnected ∧ J k ⊆ Set.Icc (a + k * h) (a + (k + 1) * h)) :
    ∑ k ∈ range K, Delta (J k) ^ 2 ≤
      48 * (L + 2) * ∑ ℓ ∈ range (L + 1), ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g h ℓ m ^ 2 +
        K * (24 * (2 * Real.log (B + 2) + 2) ^ 2 + 8 * Real.log (B + 1) ^ 2) := by
  set c' := 24 * (2 * Real.log (B + 2) + 2) ^ 2 + 8 * Real.log (B + 1) ^ 2 with hc'
  have hblock : ∀ k ∈ range K, Delta (J k) ^ 2 ≤
      24 * (L + 2) * ∑ ℓ ∈ range (L + 1), cellSq g h ℓ k + c' := by
    intro k hk
    have hkK : k < K := mem_range.mp hk
    have hkK' : (k : ℝ) + 1 ≤ K := by exact_mod_cast hkK
    have hk0 : (0 : ℝ) ≤ k * h := by positivity
    have hs0 : 0 ≤ a + k * h := by positivity
    obtain ⟨u, v, hu, huv, hv, hD⟩ :=
      delta_sq_le hs0 (by nlinarith) (hJ k hkK).1 (hJ k hkK).2
    have htB : a + (k + 1) * h ≤ B := by nlinarith
    have hE := sq_err_block_le (L := L) (B := B) hh0 hg.1 hg.2 hg0 hL2 hu huv hv
      (hv.trans htB)
    have hlog : Real.log (a + (k + 1) * h + 1) ≤ Real.log (B + 1) :=
      Real.log_le_log (by nlinarith) (by linarith)
    have hlog0 : 0 ≤ Real.log (a + (k + 1) * h + 1) := Real.log_nonneg (by nlinarith)
    have hlsq : Real.log (a + (k + 1) * h + 1) ^ 2 ≤ Real.log (B + 1) ^ 2 :=
      pow_le_pow_left₀ hlog0 hlog 2
    rw [hc']
    nlinarith only [hD, hE, hlsq]
  calc ∑ k ∈ range K, Delta (J k) ^ 2
      ≤ ∑ k ∈ range K, (24 * (L + 2) * ∑ ℓ ∈ range (L + 1), cellSq g h ℓ k + c') :=
        sum_le_sum hblock
    _ = 24 * (L + 2) * ∑ ℓ ∈ range (L + 1), ∑ k ∈ range K, cellSq g h ℓ k + K * c' := by
        rw [sum_add_distrib, ← mul_sum, sum_comm, sum_const, card_range, nsmul_eq_mul]
    _ ≤ 24 * (L + 2) * ∑ ℓ ∈ range (L + 1),
          (2 * ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g h ℓ m ^ 2) + K * c' := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left
          (sum_le_sum fun ℓ _ => sum_cellSq_le g h ℓ K) (by positivity)) _
    _ = 48 * (L + 2) * ∑ ℓ ∈ range (L + 1), ∑ m ∈ range ((K + 1) * 2 ^ ℓ),
          cellErr g h ℓ m ^ 2 + K * c' := by
        rw [← mul_sum]
        ring

private theorem tiling_bound_of_level_sum {S C₁ X c₁ c₂ K L : ℝ}
    (hX : 2 ≤ X) (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (hL0 : 0 ≤ L) (hC₁0 : 0 ≤ C₁) (hLlam : L ≤ 2 * Real.log X)
    (hK : K ≤ (c₂ - c₁) * X)
    (hS : S ≤ 48 * (L + 2) * ((L + 1) * (C₁ * X * Real.log X ^ 2)) +
      K * (24 * (2 * Real.log (c₂ * X + 2) + 2) ^ 2 + 8 * Real.log (c₂ * X + 1) ^ 2)) :
    S ≤ (48 * 24 * C₁ + 4 * (c₂ - c₁) *
      (24 * (2 * (2 * Real.log (c₂ + 1) + 1) + 4) ^ 2 +
        8 * (2 * Real.log (c₂ + 1) + 1) ^ 2)) * X * Real.log X ^ 4 := by
  let lam := Real.log X
  let κ := 2 * Real.log (c₂ + 1) + 1
  let b := 24 * (2 * κ + 4) ^ 2 + 8 * κ ^ 2
  let c' := 24 * (2 * Real.log (c₂ * X + 2) + 2) ^ 2 + 8 * Real.log (c₂ * X + 1) ^ 2
  have hlam : 1 ≤ 2 * lam := one_le_two_log hX
  have hLL : (L + 2) * (L + 1) ≤ 24 * lam ^ 2 := by
    have e1 : L + 2 ≤ 6 * lam := by linarith only [hLlam, hlam]
    have e2 : L + 1 ≤ 4 * lam := by linarith only [hLlam, hlam]
    have hm := mul_le_mul e1 e2 (by linarith only [hL0]) (by linarith only [hlam])
    nlinarith only [hm]
  have hc₂0 : 0 ≤ c₂ := (hc₁.trans hc).le
  have hc₂X : 0 ≤ c₂ * X := mul_nonneg hc₂0 (by linarith only [hX])
  have hl1 : Real.log (c₂ * X + 2) ≤ κ * lam := log_le_kappa hc₂0 hX
  have hl0 : 0 ≤ Real.log (c₂ * X + 1) := Real.log_nonneg (by linarith only [hc₂X])
  have hl2 : Real.log (c₂ * X + 1) ≤ Real.log (c₂ * X + 2) :=
    Real.log_le_log (by linarith only [hc₂X]) (by linarith)
  have hl3 := hl0.trans hl2
  have hB : (2 * Real.log (c₂ * X + 2) + 2) ^ 2 ≤ ((2 * κ + 4) * lam) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hl3]) (by nlinarith only [hlam, hl1]) 2
  have hB2 : Real.log (c₂ * X + 1) ^ 2 ≤ (κ * lam) ^ 2 :=
    pow_le_pow_left₀ hl0 (hl2.trans hl1) 2
  have hc'le : c' ≤ b * lam ^ 2 := by
    dsimp only [b, c']
    nlinarith only [hB, hB2]
  have hc'0 : 0 ≤ c' := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hdX : 0 ≤ (c₂ - c₁) * X := mul_nonneg (sub_nonneg.mpr hc.le) (by linarith only [hX])
  have hmain : (L + 2) * (L + 1) * (48 * (C₁ * X * lam ^ 2)) ≤
      (24 * lam ^ 2) * (48 * (C₁ * X * lam ^ 2)) := by
    exact mul_le_mul_of_nonneg_right hLL (by positivity)
  have herr : K * c' ≤ ((c₂ - c₁) * X * b) * (4 * lam ^ 4) := by
    calc K * c' ≤ ((c₂ - c₁) * X) * (b * lam ^ 2) := mul_le_mul hK hc'le hc'0 hdX
      _ = ((c₂ - c₁) * X * b) * lam ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq_le_four_mul_pow_four hlam) (mul_nonneg hdX hb0)
  have hsum := add_le_add hmain herr
  change S ≤ (48 * 24 * C₁ + 4 * (c₂ - c₁) * b) * X * lam ^ 4
  change S ≤ 48 * (L + 2) * ((L + 1) * (C₁ * X * lam ^ 2)) + K * c' at hS
  nlinarith only [hS, hsum]

theorem tiling_small
    (hM : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, ∀ X h : ℝ, 2 ≤ X → 1 ≤ h → h ≤ X →
      ∫ x in c₁ * X..c₂ * X, Delta (Set.Ioc x (x + h)) ^ 2 ≤ C * X * h * Real.log X ^ 2)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ∃ C : ℝ, ∀ (X h a : ℝ) (K : ℕ), 2 ≤ X → 1 ≤ h → h ≤ X → h ≤ c₁ * X / 4 → c₁ * X ≤ a →
      a + K * h ≤ c₂ * X →
      ∀ J : ℕ → Set ℝ,
        (∀ k < K, (J k).OrdConnected ∧ J k ⊆ Set.Icc (a + k * h) (a + (k + 1) * h)) →
        ∑ k ∈ range K, Delta (J k) ^ 2 ≤ C * X * Real.log X ^ 4 := by
  obtain ⟨C₀, hC₀⟩ := hM (c₁ / 2) (c₂ + c₁) (by positivity) (by linarith)
  set C₁ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  set κ := 2 * Real.log (c₂ + 1) + 1 with hκ
  refine ⟨48 * 24 * C₁ + 4 * (c₂ - c₁) * (24 * (2 * κ + 4) ^ 2 + 8 * κ ^ 2), ?_⟩
  intro X h a K hX h1 hhX hh4 ha haK J hJ
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  have hc₁X : 0 < c₁ * X := by positivity
  have hlam := one_le_two_log hX
  set lam := Real.log X with hlam_def
  set L := Nat.log 2 ⌊h⌋₊ with hL_def
  have hfl : 1 ≤ ⌊h⌋₊ := (Nat.one_le_floor_iff h).mpr h1
  have hpowL : (2 : ℝ) ^ L ≤ h := by
    have := Nat.pow_log_le_self 2 (by omega : ⌊h⌋₊ ≠ 0)
    have h' : ((2 ^ L : ℕ) : ℝ) ≤ (⌊h⌋₊ : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'.trans (Nat.floor_le hh0.le)
  have hpowL' : h < 2 * 2 ^ L := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊h⌋₊
    have h' : h < ⌊h⌋₊ + 1 := Nat.lt_floor_add_one h
    have h'' : ((⌊h⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h''
    rw [pow_succ] at h''
    linarith
  have hL2 : h / 2 ^ L ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hLlam : (L : ℝ) ≤ 2 * lam := by
    have h2 : Real.log ((2 : ℝ) ^ L) ≤ lam := Real.log_le_log (by positivity) (hpowL.trans hhX)
    rw [Real.log_pow] at h2
    have := Real.log_two_gt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hlev : ∀ ℓ ∈ range (L + 1),
      ∫ g in a - h..a, ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g h ℓ m ^ 2 ≤
        C₁ * X * h * lam ^ 2 := by
    intro ℓ hℓ
    have hℓL : ℓ ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
    have hpow : (2 : ℝ) ^ ℓ ≤ h := (pow_le_pow_right₀ (by norm_num) hℓL).trans hpowL
    exact integral_tiling_level_le hC₀ (le_max_left _ _) hc₁ hc hX hh0 hhX hh4 ha haK hpow
  set c' := 24 * (2 * Real.log (c₂ * X + 2) + 2) ^ 2 + 8 * Real.log (c₂ * X + 1) ^ 2 with hc'
  have hpt : ∀ g ∈ Set.Icc (a - h) a, ∑ k ∈ range K, Delta (J k) ^ 2 ≤
      48 * (L + 2) * ∑ ℓ ∈ range (L + 1), ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g h ℓ m ^ 2 +
        K * c' := by
    intro g hg
    have hg0 : 0 ≤ g := by linarith only [hc₁X, hg.1, hh4, ha]
    exact delta_sq_sum_le_cells hh0 (hc₁X.le.trans ha) haK hg hg0 hL2 J hJ
  have hint_Q : ∀ ℓ, IntervalIntegrable
      (fun g => ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g h ℓ m ^ 2) volume (a - h) a := by
    intro ℓ
    have := IntervalIntegrable.sum (μ := volume) (a := a - h) (b := a) (range ((K + 1) * 2 ^ ℓ))
      (f := fun m g => cellErr g h ℓ m ^ 2) (fun m _ => intervalIntegrable_cellErr_sq h ℓ m _ _)
    convert this using 1
    ext g
    simp [Finset.sum_apply]
  have hQsum : IntervalIntegrable (fun g => ∑ ℓ ∈ range (L + 1),
      ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g h ℓ m ^ 2) volume (a - h) a := by
    have := IntervalIntegrable.sum (μ := volume) (a := a - h) (b := a) (range (L + 1))
      (f := fun ℓ g => ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g h ℓ m ^ 2) fun ℓ _ => hint_Q ℓ
    convert this using 1
    ext g
    simp [Finset.sum_apply]
  set S := ∑ k ∈ range K, Delta (J k) ^ 2 with hS_def
  have hR : IntervalIntegrable (fun g => 48 * (L + 2) * ∑ ℓ ∈ range (L + 1),
      ∑ m ∈ range ((K + 1) * 2 ^ ℓ), cellErr g h ℓ m ^ 2 + K * c') volume (a - h) a :=
    (hQsum.const_mul _).add intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on (by linarith : a - h ≤ a)
    (intervalIntegrable_const (c := S)) hR hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hQsum.const_mul _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, intervalIntegral.integral_finsetSum fun ℓ _ => hint_Q ℓ]
    at hle
  simp only [smul_eq_mul, sub_sub_cancel] at hle
  have hsumle := sum_le_sum hlev
  rw [sum_const, card_range, nsmul_eq_mul] at hsumle
  have hLpos : (0 : ℝ) ≤ 48 * (L + 2) := by positivity
  have hS : S ≤ 48 * (L + 2) * ((L + 1 : ℕ) * (C₁ * X * lam ^ 2)) + K * c' := by
    have h3 := mul_le_mul_of_nonneg_left hsumle hLpos
    refine le_of_mul_le_mul_left ?_ hh0
    have : h * (48 * (L + 2) * ((L + 1 : ℕ) * (C₁ * X * lam ^ 2)) + K * c') =
        48 * (L + 2) * ((L + 1 : ℕ) * (C₁ * X * h * lam ^ 2)) + h * (K * c') := by ring
    rw [this]
    linarith
  push_cast at hS
  have hK : (K : ℝ) ≤ (c₂ - c₁) * X := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith only [mul_le_mul_of_nonneg_left h1 hK0, ha, haK]
  exact tiling_bound_of_level_sum hX hc₁ hc (Nat.cast_nonneg L)
    hC₁0 hLlam hK hS

theorem tiling_large
    (hP : ∃ A : ℝ, ∀ y : ℝ, 0 ≤ y → |errPsi y| ≤ A * (√y * Real.log (y + 2) ^ 2 + 1))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ∃ C : ℝ, ∀ (X h a : ℝ) (K : ℕ), 2 ≤ X → 1 ≤ h → c₁ * X / 4 < h → c₁ * X ≤ a →
      a + K * h ≤ c₂ * X →
      ∀ J : ℕ → Set ℝ,
        (∀ k < K, (J k).OrdConnected ∧ J k ⊆ Set.Icc (a + k * h) (a + (k + 1) * h)) →
        ∑ k ∈ range K, Delta (J k) ^ 2 ≤ C * X * Real.log X ^ 4 := by
  obtain ⟨A, hA⟩ := hP
  set A' := max A 0 with hA'
  have hA'0 : 0 ≤ A' := le_max_right _ _
  set κ := 2 * Real.log (c₂ + 1) + 1 with hκ
  have hκ0 : 0 ≤ Real.log (c₂ + 1) := Real.log_nonneg (by linarith)
  set D := 8 * A' ^ 2 * (√c₂ * κ ^ 2 + 4) ^ 2 + 32 * κ ^ 2 with hD
  refine ⟨4 * (c₂ - c₁) / c₁ * D, ?_⟩
  intro X h a K hX h1 hh4 ha haK J hJ
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  have hc₁X : 0 < c₁ * X := by positivity
  have hc₂0 : 0 ≤ c₂ := by linarith
  have hlam := one_le_two_log hX
  set lam := Real.log X with hlam_def
  have hsX : 1 ≤ √X := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hl4 : lam ^ 2 ≤ 4 * lam ^ 4 := sq_le_four_mul_pow_four hlam
  have hl4' : 1 ≤ 4 * lam ^ 2 := by
    have := mul_le_mul hlam hlam (by norm_num) (by linarith)
    linarith
  have hbnd : ∀ w, 0 ≤ w → w ≤ c₂ * X →
      |errPsi w| ≤ A' * (√c₂ * κ ^ 2 + 4) * √X * lam ^ 2 := by
    intro w hw0 hwX
    have e1 := hA w hw0
    have hlw0 : 0 ≤ Real.log (w + 2) := Real.log_nonneg (by linarith)
    have hlw : Real.log (w + 2) ≤ κ * lam :=
      (Real.log_le_log (by linarith) (by linarith)).trans (log_le_kappa hc₂0 hX)
    have hlw2 : Real.log (w + 2) ^ 2 ≤ (κ * lam) ^ 2 := pow_le_pow_left₀ hlw0 hlw 2
    have hsw : √w ≤ √c₂ * √X := by
      rw [← Real.sqrt_mul hc₂0]
      exact Real.sqrt_le_sqrt hwX
    have hbr0 : 0 ≤ √w * Real.log (w + 2) ^ 2 + 1 := by positivity
    have e2 : A * (√w * Real.log (w + 2) ^ 2 + 1) ≤ A' * (√w * Real.log (w + 2) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hbr0
    have e3 : √w * Real.log (w + 2) ^ 2 ≤ √c₂ * √X * (κ * lam) ^ 2 :=
      mul_le_mul hsw hlw2 (sq_nonneg _) (by positivity)
    have e4 : (1 : ℝ) ≤ 4 * √X * lam ^ 2 := by
      have := mul_le_mul_of_nonneg_right hsX (by positivity : (0 : ℝ) ≤ 4 * lam ^ 2)
      linarith
    have e5 : √w * Real.log (w + 2) ^ 2 + 1 ≤ (√c₂ * κ ^ 2 + 4) * √X * lam ^ 2 := by
      linarith
    calc |errPsi w| ≤ A' * (√w * Real.log (w + 2) ^ 2 + 1) := e1.trans e2
      _ ≤ A' * ((√c₂ * κ ^ 2 + 4) * √X * lam ^ 2) := mul_le_mul_of_nonneg_left e5 hA'0
      _ = A' * (√c₂ * κ ^ 2 + 4) * √X * lam ^ 2 := by ring
  set β := A' * (√c₂ * κ ^ 2 + 4) * √X * lam ^ 2 with hβ
  have hβsq : β ^ 2 = A' ^ 2 * (√c₂ * κ ^ 2 + 4) ^ 2 * X * lam ^ 4 := by
    rw [hβ, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hX0.le]
    ring
  have hblock : ∀ k ∈ range K, Delta (J k) ^ 2 ≤ D * X * lam ^ 4 := by
    intro k hk
    have hkK : k < K := mem_range.mp hk
    have hkK' : (k : ℝ) + 1 ≤ K := by exact_mod_cast hkK
    have hk0 : (0 : ℝ) ≤ k * h := by positivity
    have hs0 : 0 ≤ a + k * h := by linarith
    obtain ⟨u, v, hu, huv, hv, hDl⟩ :=
      delta_sq_le hs0 (by linarith) (hJ k hkK).1 (hJ k hkK).2
    have htB : a + (k + 1) * h ≤ c₂ * X := by
      have := mul_le_mul_of_nonneg_right hkK' hh0.le
      linarith
    have bu := hbnd u (by linarith) (by linarith)
    have bv := hbnd v (by linarith) (by linarith)
    have hdiff : (errPsi v - errPsi u) ^ 2 ≤ (2 * β) ^ 2 := by
      have : |errPsi v - errPsi u| ≤ 2 * β := (abs_sub _ _).trans (by linarith)
      rw [← sq_abs (errPsi v - errPsi u)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hl0 : 0 ≤ Real.log (a + (k + 1) * h + 1) := Real.log_nonneg (by linarith)
    have hl1 : Real.log (a + (k + 1) * h + 1) ≤ κ * lam :=
      (Real.log_le_log (by linarith) (by linarith)).trans (log_le_kappa hc₂0 hX)
    have hl2 : Real.log (a + (k + 1) * h + 1) ^ 2 ≤ (κ * lam) ^ 2 := pow_le_pow_left₀ hl0 hl1 2
    have hκX : κ ^ 2 * lam ^ 2 ≤ 4 * κ ^ 2 * X * lam ^ 4 := by
      have e1 := mul_le_mul_of_nonneg_left hl4 (sq_nonneg κ)
      have h0 : 0 ≤ 4 * κ ^ 2 * lam ^ 4 := by positivity
      have e2 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ X) h0
      linarith
    rw [hD]
    linarith
  have hK : (K : ℝ) ≤ 4 * (c₂ - c₁) / c₁ := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    rw [le_div_iff₀ hc₁]
    have e1 : (K : ℝ) * (c₁ * X / 4) ≤ K * h := mul_le_mul_of_nonneg_left hh4.le hK0
    have e2 : (K : ℝ) * h ≤ (c₂ - c₁) * X := by linarith
    have e3 : (K : ℝ) * c₁ * X ≤ 4 * (c₂ - c₁) * X := by linarith
    exact le_of_mul_le_mul_right (by linarith) hX0
  have hD0 : 0 ≤ D := by positivity
  calc ∑ k ∈ range K, Delta (J k) ^ 2 ≤ ∑ k ∈ range K, D * X * lam ^ 4 := sum_le_sum hblock
    _ = K * (D * X * lam ^ 4) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 4 * (c₂ - c₁) / c₁ * (D * X * lam ^ 4) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ = 4 * (c₂ - c₁) / c₁ * D * X * lam ^ 4 := by ring

theorem tiling_of_meanSquare
    (hP : ∃ A : ℝ, ∀ y : ℝ, 0 ≤ y → |errPsi y| ≤ A * (√y * Real.log (y + 2) ^ 2 + 1))
    (hM : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, ∀ X h : ℝ, 2 ≤ X → 1 ≤ h → h ≤ X →
      ∫ x in c₁ * X..c₂ * X, Delta (Set.Ioc x (x + h)) ^ 2 ≤ C * X * h * Real.log X ^ 2)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ∃ C : ℝ, ∀ (X h a : ℝ) (K : ℕ), 2 ≤ X → 1 ≤ h → h ≤ X → c₁ * X ≤ a → a + K * h ≤ c₂ * X →
      ∀ J : ℕ → Set ℝ,
        (∀ k < K, (J k).OrdConnected ∧ J k ⊆ Set.Icc (a + k * h) (a + (k + 1) * h)) →
        ∑ k ∈ range K, Delta (J k) ^ 2 ≤ C * X * Real.log X ^ 4 := by
  obtain ⟨Cs, hs⟩ := tiling_small hM hc₁ hc
  obtain ⟨Cl, hl⟩ := tiling_large hP hc₁ hc
  refine ⟨max Cs Cl, fun X h a K hX h1 hhX ha haK J hJ => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hl4 : 0 ≤ Real.log X ^ 4 := by positivity
  rcases le_or_gt h (c₁ * X / 4) with hh | hh
  · exact (hs X h a K hX h1 hhX hh ha haK J hJ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0) hl4)
  · exact (hl X h a K hX h1 hh ha haK J hJ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hX0) hl4)

end Selberg.ShortPrimes
