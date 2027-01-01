module

public import B0198.Moment.Means.CandidateCount
public import B0198.Moment.Means.AxisReciprocals

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube

def cellNorm (X : ℕ) (c : ℤ) : ℝ :=
  Real.exp (Real.log (Real.log X) ^ 8) * (1 + Real.exp (-Real.log (Real.log X))) ^ c

theorem cellNorm_pos (X : ℕ) (c : ℤ) : 0 < cellNorm X c :=
  mul_pos (Real.exp_pos _) (zpow_pos (by linarith [Real.exp_pos (-Real.log (Real.log X))]) _)

theorem cellNorm_mono (X : ℕ) {c c' : ℤ} (h : c ≤ c') : cellNorm X c ≤ cellNorm X c' :=
  mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀
    (by linarith [Real.exp_pos (-Real.log (Real.log X))]) h) (Real.exp_pos _).le

theorem cellNorm_succ_le {X : ℕ} (hb : 0 ≤ Real.log (Real.log X)) (c : ℤ) :
    cellNorm X (c + 1) ≤ 2 * cellNorm X c := by
  unfold cellNorm
  have hρ : 0 < 1 + Real.exp (-Real.log (Real.log X)) := by
    linarith [Real.exp_pos (-Real.log (Real.log X))]
  have hρ2 : 1 + Real.exp (-Real.log (Real.log X)) ≤ 2 := by
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
    linarith
  rw [zpow_add_one₀ hρ.ne']
  have hm := mul_pos (Real.exp_pos (Real.log (Real.log X) ^ 8)) (zpow_pos hρ c)
  nlinarith

theorem cell_bounds {D : Datum} {k X : ℕ} {e : GridRecord D k} {p : PrimeIdeal D.F}
    (hp : p ∈ candidates D k X e) :
    cellNorm X e.1 ≤ primeNorm p ∧ primeNorm p < cellNorm X (e.1 + 1) := by
  obtain ⟨-, hZ', hc', -⟩ := hp
  have hZ : Real.exp (Real.log (Real.log X) ^ 8) < primeNorm p := hZ'
  have hc : ⌊Real.log (primeNorm p / Real.exp (Real.log (Real.log X) ^ 8)) /
      Real.log (1 + Real.exp (-Real.log (Real.log X)))⌋ = e.1 := hc'
  set Z := Real.exp (Real.log (Real.log X) ^ 8) with hZdef
  set ρ := 1 + Real.exp (-Real.log (Real.log X)) with hρdef
  have hρ : 1 < ρ := by linarith [Real.exp_pos (-Real.log (Real.log X))]
  have hZ0 : 0 < Z := Real.exp_pos _
  refine ⟨?_, norm_lt_of_cell hZ0 hρ hZ hc⟩
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have h1 : (e.1 : ℝ) ≤ Real.log (primeNorm p / Z) / Real.log ρ := by
    have := Int.floor_le (Real.log (primeNorm p / Z) / Real.log ρ)
    rw [hc] at this
    exact this
  have h2 : Real.log (ρ ^ e.1) ≤ Real.log (primeNorm p / Z) := by
    rw [Real.log_zpow]
    rwa [le_div_iff₀ hl] at h1
  have hyZ : 0 < primeNorm p / Z := div_pos (hZ0.trans hZ) hZ0
  have h3 := (Real.log_le_log_iff (zpow_pos (by linarith) _) hyZ).mp h2
  unfold cellNorm
  rw [le_div_iff₀ hZ0, mul_comm] at h3
  exact h3

theorem le_paddedLength (D : Datum) (X : ℕ) (c : ℤ) :
    2 * (Module.finrank ℚ D.F : ℝ) * cellNorm X (c + 1) ≤ paddedLength D X c := by
  set x := 2 * (Module.finrank ℚ D.F : ℝ) * Real.exp (Real.log (Real.log X) ^ 8) *
    (1 + Real.exp (-Real.log (Real.log X))) ^ (c + 1) with hx
  have e : 2 * (Module.finrank ℚ D.F : ℝ) * cellNorm X (c + 1) = x := by
    unfold cellNorm
    rw [hx]
    ring
  rw [e]
  show x ≤ ((max 1 (⌈x⌉).toNat : ℕ) : ℝ)
  have h1 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
  have h2 : (⌈x⌉ : ℝ) ≤ (((⌈x⌉).toNat : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat ⌈x⌉
  have h3 : (((⌈x⌉).toNat : ℕ) : ℝ) ≤ ((max 1 (⌈x⌉).toNat : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  linarith

theorem paddedLength_le (D : Datum) (X : ℕ) (c : ℤ) :
    (paddedLength D X c : ℝ) ≤ 2 * (Module.finrank ℚ D.F : ℝ) * cellNorm X (c + 1) + 1 := by
  set x := 2 * (Module.finrank ℚ D.F : ℝ) * Real.exp (Real.log (Real.log X) ^ 8) *
    (1 + Real.exp (-Real.log (Real.log X))) ^ (c + 1) with hx
  have hx0 : 0 ≤ x := by
    rw [hx]
    have := cellNorm_pos X (c + 1)
    unfold cellNorm at this
    have h2 : (0 : ℝ) ≤ 2 * (Module.finrank ℚ D.F : ℝ) := by positivity
    nlinarith
  have e : 2 * (Module.finrank ℚ D.F : ℝ) * cellNorm X (c + 1) = x := by
    unfold cellNorm
    rw [hx]
    ring
  rw [e]
  show ((max 1 (⌈x⌉).toNat : ℕ) : ℝ) ≤ x + 1
  have hc0 : 0 ≤ ⌈x⌉ := Int.ceil_nonneg hx0
  have h1 : (((⌈x⌉).toNat : ℕ) : ℝ) = (⌈x⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hc0
  have h2 : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
  rcases le_total 1 (⌈x⌉).toNat with h | h
  · rw [max_eq_right h, h1]
    exact h2.le
  · rw [max_eq_left h]
    push_cast
    linarith

end B0198.Moment.Means
