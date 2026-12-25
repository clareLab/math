module

public import B0122.Analysis.ProjectiveCoordinates
public import B0122.Statements.Main
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace B0122

open B0077

noncomputable def weightExponent (κ : ℝ) (g : ℝ × ℝ) : ℝ :=
  κ * (1 / 10 + ((g.1 / (1 + g.1 + g.2)) ^ 2 + (g.2 / (1 + g.1 + g.2)) ^ 2) / 20)

noncomputable def leftBondFraction (κ : ℝ) (g : ℝ × ℝ) : ℝ :=
  κ * (1 / 5 - g.1 / (1 + g.1 + g.2) / 10)

noncomputable def rightBondFraction (κ : ℝ) (g : ℝ × ℝ) : ℝ :=
  κ * (1 / 5 - g.2 / (1 + g.1 + g.2) / 10)

noncomputable def branchCoefficient (κ : ℝ) (L : ℕ) (g x : ℝ × ℝ) : ℝ :=
  ((2 : ℝ) ^ (-(L * weightExponent κ g))) ^ (1 + x.1 + x.2) *
    (2 : ℝ) ^ (-(x.1 * ⌊L * leftBondFraction κ g⌋₊ + x.2 * ⌊L * rightBondFraction κ g⌋₊))

noncomputable def branchTotal (κ : ℝ) (L : ℕ) (G : Finset (ℝ × ℝ)) : ℝ :=
  ∑ g ∈ G, (2 : ℝ) ^ (-(L * weightExponent κ g))

noncomputable def referenceCoefficient (κ : ℝ) (L : ℕ) (G : Finset (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  (1 - branchTotal κ L G) ^ (1 + x.1 + x.2) * (2 : ℝ) ^ (-((x.1 + x.2) * L))

noncomputable def branchSum (κ : ℝ) (L : ℕ) (G : Finset (ℝ × ℝ)) (W : ℝ × ℝ → ℝ × ℝ → ℂ)
    (x : ℝ × ℝ) : ℂ :=
  (referenceCoefficient κ L G x : ℂ) + ∑ g ∈ G, (branchCoefficient κ L g x : ℂ) * W g x

noncomputable def exponentProfile (κ : ℝ) (p₁ p₂ : ℝ) : ℝ :=
  κ * (1 / 10 + (p₁ + p₂) / 5 - (p₁ ^ 2 + p₂ ^ 2) / 20)

theorem projective_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / (1 + a + b) :=
  div_nonneg ha (by linarith)

theorem projective_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a / (1 + a + b) ≤ 1 :=
  (div_le_one (by linarith)).mpr (by linarith)

theorem leftBondFraction_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {g : ℝ × ℝ} (h1 : 0 ≤ g.1) (h2 : 0 ≤ g.2) :
    0 ≤ leftBondFraction κ g := by
  have := projective_le_one h1 h2
  unfold leftBondFraction
  exact mul_nonneg hκ (by linarith)

theorem rightBondFraction_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {g : ℝ × ℝ} (h1 : 0 ≤ g.1)
    (h2 : 0 ≤ g.2) : 0 ≤ rightBondFraction κ g := by
  have := projective_le_one h2 h1
  unfold rightBondFraction
  rw [show 1 + g.1 + g.2 = 1 + g.2 + g.1 by ring]
  exact mul_nonneg hκ (by linarith)

theorem weightExponent_ge {κ : ℝ} (hκ : 0 ≤ κ) (g : ℝ × ℝ) : κ / 10 ≤ weightExponent κ g := by
  unfold weightExponent
  have : 0 ≤ ((g.1 / (1 + g.1 + g.2)) ^ 2 + (g.2 / (1 + g.1 + g.2)) ^ 2) / 20 := by positivity
  nlinarith

theorem branchCoefficient_eq (κ : ℝ) (L : ℕ) (g x : ℝ × ℝ) :
    branchCoefficient κ L g x = (2 : ℝ) ^ (-(L * (1 + x.1 + x.2) * weightExponent κ g +
      (x.1 * ⌊L * leftBondFraction κ g⌋₊ + x.2 * ⌊L * rightBondFraction κ g⌋₊))) := by
  unfold branchCoefficient
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  ring

theorem exponent_le {κ : ℝ} (hκ : 0 ≤ κ) (L : ℕ) {g : ℝ × ℝ} (hg1 : 0 ≤ g.1) (hg2 : 0 ≤ g.2)
    {x : ℝ × ℝ} (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2) :
    L * (1 + x.1 + x.2) * weightExponent κ g +
        (x.1 * ⌊L * leftBondFraction κ g⌋₊ + x.2 * ⌊L * rightBondFraction κ g⌋₊) ≤
      L * (1 + x.1 + x.2) * (exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)) +
        κ * ((x.1 / (1 + x.1 + x.2) - g.1 / (1 + g.1 + g.2)) ^ 2 +
          (x.2 / (1 + x.1 + x.2) - g.2 / (1 + g.1 + g.2)) ^ 2) / 20) ∧
    L * (1 + x.1 + x.2) * (exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)) +
        κ * ((x.1 / (1 + x.1 + x.2) - g.1 / (1 + g.1 + g.2)) ^ 2 +
          (x.2 / (1 + x.1 + x.2) - g.2 / (1 + g.1 + g.2)) ^ 2) / 20) - (x.1 + x.2) ≤
      L * (1 + x.1 + x.2) * weightExponent κ g +
        (x.1 * ⌊L * leftBondFraction κ g⌋₊ + x.2 * ⌊L * rightBondFraction κ g⌋₊) := by
  have hd : 0 < 1 + x.1 + x.2 := by linarith
  have hv := leftBondFraction_nonneg hκ hg1 hg2
  have hw := rightBondFraction_nonneg hκ hg1 hg2
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hLv : 0 ≤ (L : ℝ) * leftBondFraction κ g := mul_nonneg hL hv
  have hLw : 0 ≤ (L : ℝ) * rightBondFraction κ g := mul_nonneg hL hw
  have f1 := Nat.floor_le hLv
  have f2 := Nat.floor_le hLw
  have f3 := Nat.lt_floor_add_one ((L : ℝ) * leftBondFraction κ g)
  have f4 := Nat.lt_floor_add_one ((L : ℝ) * rightBondFraction κ g)
  have key : L * (1 + x.1 + x.2) *
      (exponentProfile κ (x.1 / (1 + x.1 + x.2)) (x.2 / (1 + x.1 + x.2)) +
        κ * ((x.1 / (1 + x.1 + x.2) - g.1 / (1 + g.1 + g.2)) ^ 2 +
          (x.2 / (1 + x.1 + x.2) - g.2 / (1 + g.1 + g.2)) ^ 2) / 20) =
      L * (1 + x.1 + x.2) * weightExponent κ g +
        (x.1 * (L * leftBondFraction κ g) + x.2 * (L * rightBondFraction κ g)) := by
    unfold exponentProfile weightExponent leftBondFraction rightBondFraction
    have hdg : 0 < 1 + g.1 + g.2 := by linarith
    field_simp
    ring
  rw [key]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left f1 hx1, mul_le_mul_of_nonneg_left f2 hx2]
  · nlinarith [mul_le_mul_of_nonneg_left f3.le hx1, mul_le_mul_of_nonneg_left f4.le hx2]

theorem phase_ofReal_mul {r : ℝ} (hr : 0 < r) (w : ℂ) : phase ((r : ℂ) * w) = phase w := by
  unfold phase
  rcases eq_or_ne w 0 with h | h
  · simp [h]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hw : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  push_cast
  field_simp

theorem norm_phase_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ‖phase z‖ = 1 := by
  unfold phase
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.mpr hz)

theorem eventually_mul_two_rpow_le {c : ℝ} (hc : 0 < c) (C ε : ℝ) (hε : 0 < ε) :
    ∃ L₂ : ℕ, ∀ L ≥ L₂, (1 + L * C) * (2 : ℝ) ^ (-(c * L)) ≤ ε := by
  set r := (2 : ℝ) ^ (-c) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by rw [abs_of_pos hr0]; exact hr1)
  have h2 : Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  have h3 : Filter.Tendsto (fun n : ℕ => r ^ n + C * ((n : ℝ) ^ 1 * r ^ n)) Filter.atTop
      (nhds 0) := by
    simpa using h2.add (h1.const_mul C)
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp (h3.eventually (ge_mem_nhds hε))
  refine ⟨L₂, fun L hL => ?_⟩
  have e : (2 : ℝ) ^ (-(c * L)) = r ^ L := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [e]
  have := hL₂ L hL
  simp only [pow_one] at this
  nlinarith

end B0122
