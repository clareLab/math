module

public import SelbergOrthogonality.ShortPrimes.DeltaMeanSquare
public import SelbergOrthogonality.ShortPrimes.Averaging
public import SelbergOrthogonality.ShortPrimes.Tiling

@[expose] public section

noncomputable section

open Complex MeasureTheory

namespace Selberg.ShortPrimes

def DecompData (c d : ℝ) : Prop :=
  ∃ X₀ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, X₀ ≤ X →
    ∃ (W : Multiset ℂ) (m : ℂ → ℂ) (g : ℝ → ℂ) (R : ℝ → ℂ) (T : ℝ), 0 ≤ T ∧ T ≤ X ^ 2 + 1 ∧ (∀ ρ ∈ W, |ρ.im| ≤ T) ∧
      (∀ τ : ℝ, ((W.filter fun ρ => |ρ.im - τ| ≤ 1 / 2).card : ℝ) ≤ C * Real.log X) ∧
      (∀ ρ ∈ W, ρ.re = 1 / 2) ∧ (∀ ρ ∈ W, ‖m ρ‖ ≤ C / ‖ρ‖) ∧ Continuous g ∧
      (∀ t ∈ Set.Icc (-T) T, ‖g t‖ ≤ C * Real.log X / ‖((1 / 4 : ℝ) : ℂ) + t * I‖) ∧
      (∀ x ∈ Set.Icc (c * X) (d * X), ‖R x‖ ≤ C * Real.log X) ∧
      ∀ x ∈ Set.Icc (c * X) (d * X), (errPsi x : ℂ) =
        (W.map fun ρ => m ρ * (x : ℂ) ^ ρ).sum +
          (∫ t in -T..T, g t * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)) + R x

theorem sq_sub_errPsi_le {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |(errPsi u - errPsi v) ^ 2| ≤ (2 * (Chebyshev.psi R + R)) ^ 2 := by
  have h1 := abs_errPsi_le hu
  have h2 := abs_errPsi_le hv
  rw [abs_of_nonneg (sq_nonneg _)]
  have h3 : |errPsi u - errPsi v| ≤ 2 * (Chebyshev.psi R + R) := by
    have := abs_sub (errPsi u) (errPsi v)
    linarith
  have := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rwa [sq_abs] at this

theorem intervalIntegrable_errPsi_mul_sq (η : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun x => (errPsi ((1 + η) * x) - errPsi x) ^ 2) volume a b := by
  set R := (|1 + η| + 1) * (|a| + |b|)
  refine intervalIntegrable_of_bdd (f := fun x => (errPsi ((1 + η) * x) - errPsi x) ^ 2)
    (K := (2 * (Chebyshev.psi R + R)) ^ 2)
    (((errPsi_measurable.comp (measurable_id.const_mul (1 + η))).sub
      errPsi_measurable).pow_const 2) hab fun x hx => ?_
  have hx' : |x| ≤ |a| + |b| := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, neg_abs_le a, le_abs_self b, abs_nonneg a,
      abs_nonneg b]
  have h0 : 0 ≤ |a| + |b| := by positivity
  refine sq_sub_errPsi_le ?_ ?_
  · rw [abs_mul]
    calc |1 + η| * |x| ≤ |1 + η| * (|a| + |b|) := by gcongr
      _ ≤ R := by nlinarith [abs_nonneg (1 + η)]
  · calc |x| ≤ |a| + |b| := hx'
      _ ≤ R := by nlinarith [abs_nonneg (1 + η)]

theorem errPsi_bdd (R : ℝ) : ∃ K : ℝ, ∀ y, |y| ≤ R → |errPsi y| ≤ K :=
  ⟨Chebyshev.psi R + R, fun _ hy => abs_errPsi_le hy⟩

theorem J_le_of_decomp {c₁ c₂ X h C : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hX : 2 ≤ X) (hh : 1 ≤ h)
    (hhX : h ≤ X) (hC : 0 ≤ C) {W : Multiset ℂ} {m : ℂ → ℂ} {g : ℝ → ℂ} {R : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T)
    (hN : ∀ τ : ℝ, ((W.filter fun ρ => |ρ.im - τ| ≤ 1 / 2).card : ℝ) ≤ C * Real.log X)
    (hre : ∀ ρ ∈ W, ρ.re = 1 / 2) (hm : ∀ ρ ∈ W, ‖m ρ‖ ≤ C / ‖ρ‖) (hgc : Continuous g)
    (hg : ∀ t ∈ Set.Icc (-T) T, ‖g t‖ ≤ C * Real.log X / ‖((1 / 4 : ℝ) : ℂ) + t * I‖)
    (hR : ∀ x ∈ Set.Icc (c₁ * X) ((1 + 3 / c₁) * (c₂ + 1) * X), ‖R x‖ ≤ C * Real.log X)
    (hdec : ∀ x ∈ Set.Icc (c₁ * X) ((1 + 3 / c₁) * (c₂ + 1) * X), (errPsi x : ℂ) =
      (W.map fun ρ => m ρ * (x : ℂ) ^ ρ).sum +
        (∫ t in -T..T, g t * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)) + R x)
    {η : ℝ} (hη : η ∈ Set.Icc 0 (3 * h / (c₁ * X))) :
    ∫ y in c₁ * X..(c₂ + 1) * X, (errPsi ((1 + η) * y) - errPsi y) ^ 2 ≤
      ((864 * C ^ 4 * (2 + 3 / c₁) ^ 2 * (9 + 3 / c₁) +
        48 * Real.pi ^ 2 * C ^ 2 * (2 + 3 / c₁) ^ 2) * (3 * (c₂ + 1) ^ 2 / c₁) +
          12 * C ^ 2 * (c₂ + 1)) * X * h * Real.log X ^ 2 := by
  set D := 3 / c₁ with hD
  set l := Real.log X with hl
  set b := (c₂ + 1) * X with hb
  set a := c₁ * X with ha
  have hX0 : 0 < X := by linarith
  have hl0 : 0 ≤ l := Real.log_nonneg (by linarith)
  have hD0 : 0 ≤ D := by positivity
  have hab : a ≤ b := by rw [ha, hb]; nlinarith
  have ha0 : 0 < a := mul_pos hc₁ hX0
  have hb1 : 1 ≤ b := by rw [hb]; nlinarith
  have hκ : 0 ≤ 3 * (c₂ + 1) ^ 2 / c₁ := by positivity
  set K₀ := (864 * C ^ 4 * (2 + D) ^ 2 * (9 + D) + 48 * Real.pi ^ 2 * C ^ 2 * (2 + D) ^ 2) *
    (3 * (c₂ + 1) ^ 2 / c₁) + 12 * C ^ 2 * (c₂ + 1) with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have := pow_nonneg hC 4
    have hc₂0 : 0 < c₂ := by linarith
    rw [hK₀]
    positivity
  rcases eq_or_lt_of_le hη.1 with h0 | hηpos
  · subst h0
    simp only [add_zero, one_mul, sub_self]
    norm_num
    positivity
  have hηD : η ≤ D := by
    have := hη.2
    rw [hD]
    calc η ≤ 3 * h / (c₁ * X) := this
      _ ≤ 3 * X / (c₁ * X) := by gcongr
      _ = 3 / c₁ := by field_simp
  have hη2 : η ^ 2 ≤ D * η := by nlinarith
  have hbη : b ^ 2 * η ≤ 3 * (c₂ + 1) ^ 2 / c₁ * (X * h) := by
    calc b ^ 2 * η ≤ b ^ 2 * (3 * h / (c₁ * X)) := by gcongr; exact hη.2
      _ = 3 * (c₂ + 1) ^ 2 / c₁ * (X * h) := by rw [hb]; field_simp
  have hdec' : ∀ x ∈ Set.Icc a ((1 + D) * b), (errPsi x : ℂ) =
      (W.map fun ρ => m ρ * (x : ℂ) ^ ρ).sum +
        (∫ t in -T..T, g t * (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)) + R x := by
    intro x hx
    refine hdec x ⟨hx.1, ?_⟩
    have := hx.2
    rw [hb] at this
    linarith
  have hR' : ∀ x ∈ Set.Icc a ((1 + D) * b), ‖R x‖ ≤ C * l := by
    intro x hx
    refine hR x ⟨hx.1, ?_⟩
    have := hx.2
    rw [hb] at this
    linarith
  have hmain := integral_delta_sq_le ha0 hab hηpos hηD hT hN hre hm hgc hg hR' hdec' (intervalIntegrable_errPsi_mul_sq η hab)
  refine hmain.trans ?_
  have hbpow : b ^ (2 * (1 / 4 : ℝ)) ≤ b := by
    calc b ^ (2 * (1 / 4 : ℝ)) ≤ b ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
      _ = b := Real.rpow_one b
  have t1 : 3 * (8 * b * b * (18 * (C * l)) * (C ^ 2 * (2 + D) ^ 2 *
      (2 * (C * l) * (9 * η + η ^ 2)))) ≤
      864 * C ^ 4 * (2 + D) ^ 2 * (9 + D) * l ^ 2 * (b ^ 2 * η) := by
    have e : 3 * (8 * b * b * (18 * (C * l)) * (C ^ 2 * (2 + D) ^ 2 *
        (2 * (C * l) * (9 * η + η ^ 2)))) =
        864 * C ^ 4 * (2 + D) ^ 2 * l ^ 2 * b ^ 2 * (9 * η + η ^ 2) := by ring
    have e2 : 864 * C ^ 4 * (2 + D) ^ 2 * (9 + D) * l ^ 2 * (b ^ 2 * η) =
        864 * C ^ 4 * (2 + D) ^ 2 * l ^ 2 * b ^ 2 * ((9 + D) * η) := by ring
    rw [e, e2]
    gcongr
    linarith
  have t2 : 3 * (8 * b ^ (2 * (1 / 4 : ℝ)) * b * Real.pi * ((C * l) ^ 2 * (2 + D) ^ 2 *
      (2 * Real.pi * η))) ≤ 48 * Real.pi ^ 2 * C ^ 2 * (2 + D) ^ 2 * l ^ 2 * (b ^ 2 * η) := by
    have e : 48 * Real.pi ^ 2 * C ^ 2 * (2 + D) ^ 2 * l ^ 2 * (b ^ 2 * η) =
        3 * (8 * b * b * Real.pi * ((C * l) ^ 2 * (2 + D) ^ 2 * (2 * Real.pi * η))) := by ring
    rw [e]
    have : 0 ≤ (C * l) ^ 2 * (2 + D) ^ 2 * (2 * Real.pi * η) := by positivity
    gcongr
  have t3 : 3 * ((b - a) * (2 * (C * l)) ^ 2) ≤ 12 * C ^ 2 * (c₂ + 1) * (X * h) * l ^ 2 := by
    have e : 12 * C ^ 2 * (c₂ + 1) * (X * h) * l ^ 2 = 12 * C ^ 2 * l ^ 2 * ((c₂ + 1) * X * h) := by
      ring
    have e2 : 3 * ((b - a) * (2 * (C * l)) ^ 2) = 12 * C ^ 2 * l ^ 2 * (b - a) := by ring
    rw [e, e2]
    have : b - a ≤ (c₂ + 1) * X * h := by
      rw [hb]
      nlinarith
    gcongr
  have t1' := t1.trans (mul_le_mul_of_nonneg_left hbη (by positivity))
  have t2' := t2.trans (mul_le_mul_of_nonneg_left hbη (by positivity))
  have hfin : K₀ * X * h * l ^ 2 =
      864 * C ^ 4 * (2 + D) ^ 2 * (9 + D) * l ^ 2 * (3 * (c₂ + 1) ^ 2 / c₁ * (X * h)) +
      48 * Real.pi ^ 2 * C ^ 2 * (2 + D) ^ 2 * l ^ 2 * (3 * (c₂ + 1) ^ 2 / c₁ * (X * h)) +
      12 * C ^ 2 * (c₂ + 1) * (X * h) * l ^ 2 := by
    rw [hK₀]
    ring
  rw [hfin]
  linarith

theorem meanSquare_of_decomp (hD : ∀ c d : ℝ, 0 < c → c < d → DecompData c d) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ∃ C : ℝ, ∀ X h : ℝ, 2 ≤ X → 1 ≤ h → h ≤ X →
      ∫ x in c₁ * X..c₂ * X, Delta (Set.Ioc x (x + h)) ^ 2 ≤ C * X * h * Real.log X ^ 2 := by
  have hcd : c₁ < (1 + 3 / c₁) * (c₂ + 1) := by
    have : 0 ≤ 3 / c₁ := by positivity
    nlinarith
  obtain ⟨X₀, C, hC0, hdec⟩ := hD c₁ ((1 + 3 / c₁) * (c₂ + 1)) hc₁ hcd
  set X₁ := max X₀ 2 with hX₁
  set K₀ := (864 * C ^ 4 * (2 + 3 / c₁) ^ 2 * (9 + 3 / c₁) +
      48 * Real.pi ^ 2 * C ^ 2 * (2 + 3 / c₁) ^ 2) * (3 * (c₂ + 1) ^ 2 / c₁) +
        12 * C ^ 2 * (c₂ + 1) with hK₀
  set R₀ := (c₂ + 1) * X₁ with hR₀
  set B₀ := (2 * (Chebyshev.psi R₀ + R₀)) ^ 2 with hB₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Ks := (c₂ - c₁) * B₀ / Real.log 2 ^ 2 with hKs
  refine ⟨max ((2 + 6 * (1 + 1 / c₁)) * K₀) Ks, fun X h hX hh hhX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  have hl : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hpq : c₁ * X ≤ c₂ * X := by nlinarith
  have hcongr : ∫ x in c₁ * X..c₂ * X, Delta (Set.Ioc x (x + h)) ^ 2 =
      ∫ x in c₁ * X..c₂ * X, (errPsi (x + h) - errPsi x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hpq] at hx
    have hx0 : 0 ≤ x := by nlinarith [hx.1]
    rw [delta_Ioc_eq_err hx0 (by linarith)]
  rw [hcongr]
  have hXhl : 0 ≤ X * h * Real.log X ^ 2 := by positivity
  by_cases hbig : X₁ ≤ X
  · obtain ⟨W, m, g, R, T, hT, -, -, hN, hre, hm, hgc, hg, hR, hdecX⟩ :=
      hdec X ((le_max_left _ _).trans hbig)
    have hJ : ∀ η ∈ Set.Icc 0 (3 * h / (c₁ * X)),
        ∫ y in c₁ * X..(c₂ + 1) * X, (errPsi ((1 + η) * y) - errPsi y) ^ 2 ≤
          K₀ * X * h * Real.log X ^ 2 :=
      fun η hη => J_le_of_decomp hc₁ hc hX hh hhX hC0 hT hN hre hm hgc hg hR hdecX hη
    have := meanSquare_shift_of_delta errPsi_measurable errPsi_bdd hc₁ hc hX0 hh0 hhX hJ
    refine this.trans ?_
    calc (2 + 6 * (1 + 1 / c₁)) * (K₀ * X * h * Real.log X ^ 2)
        = ((2 + 6 * (1 + 1 / c₁)) * K₀) * (X * h * Real.log X ^ 2) := by ring
      _ ≤ max ((2 + 6 * (1 + 1 / c₁)) * K₀) Ks * (X * h * Real.log X ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hXhl
      _ = _ := by ring
  · push Not at hbig
    have hbnd : ∀ x ∈ Set.Icc (c₁ * X) (c₂ * X), (errPsi (x + h) - errPsi x) ^ 2 ≤ B₀ := by
      intro x hx
      have hx0 : 0 ≤ x := by nlinarith [hx.1]
      have hxR : x + h ≤ R₀ := by
        rw [hR₀]
        have : (c₂ + 1) * X ≤ (c₂ + 1) * X₁ := by
          have : 0 ≤ c₂ + 1 := by linarith
          nlinarith
        nlinarith [hx.2]
      have := sq_sub_errPsi_le (R := R₀) (u := x + h) (v := x)
        (abs_le.mpr ⟨by linarith, hxR⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      rw [abs_of_nonneg (sq_nonneg _)] at this
      exact this
    have hint := intervalIntegral.integral_mono_on hpq (intervalIntegrable_sq_inc h _ _)
      (intervalIntegrable_const (c := B₀)) hbnd
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    refine hint.trans ?_
    have hB0 : 0 ≤ B₀ := by positivity
    have e1 : (c₂ * X - c₁ * X) * B₀ = (c₂ - c₁) * B₀ * X := by ring
    rw [e1]
    have hhl : Real.log 2 ^ 2 ≤ h * Real.log X ^ 2 := by
      have := pow_le_pow_left₀ hlog2.le hl 2
      nlinarith
    have hcc : 0 ≤ (c₂ - c₁) * B₀ := by
      have : 0 ≤ c₂ - c₁ := by linarith
      positivity
    calc (c₂ - c₁) * B₀ * X = Ks * Real.log 2 ^ 2 * X := by
          rw [hKs]
          field_simp
      _ ≤ Ks * (h * Real.log X ^ 2) * X := by
          have : 0 ≤ Ks := by positivity
          gcongr
      _ = Ks * (X * h * Real.log X ^ 2) := by ring
      _ ≤ max ((2 + 6 * (1 + 1 / c₁)) * K₀) Ks * (X * h * Real.log X ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hXhl
      _ = _ := by ring

end Selberg.ShortPrimes
