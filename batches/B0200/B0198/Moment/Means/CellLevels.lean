module

public import B0198.Moment.Means.CellNorms
public import B0198.Moment.Means.Limits
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube Filter Topology

variable {D : Datum}

theorem eventually_le_exp_rpow {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, C * (1 + b + Real.exp (b ^ α)) ≤ Real.exp (b ^ β) := by
  have h1 := (isLittleO_log_rpow_atTop hα).bound one_pos
  have h2 := (tendsto_rpow_atTop (sub_pos.mpr hαβ)).eventually_ge_atTop 2
  have h3 := (tendsto_rpow_atTop hα).eventually_ge_atTop (Real.log (3 * |C| + 1))
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with b hb1 hb2 hb3 hb
  have hb0 : 0 < b := by linarith
  have hαn : 0 ≤ b ^ α := Real.rpow_nonneg hb0.le _
  have hlog : Real.log b ≤ b ^ α := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.log_nonneg hb),
      abs_of_nonneg hαn] at hb1
    exact hb1
  have hbexp : b ≤ Real.exp (b ^ α) := by
    calc b = Real.exp (Real.log b) := (Real.exp_log hb0).symm
      _ ≤ Real.exp (b ^ α) := Real.exp_le_exp.mpr hlog
  have hone : 1 ≤ Real.exp (b ^ α) := Real.one_le_exp hαn
  have hsplit : b ^ β = b ^ α * b ^ (β - α) := by
    rw [← Real.rpow_add hb0]
    congr 1
    ring
  have hβ : b ^ α + Real.log (3 * |C| + 1) ≤ b ^ β := by
    have := mul_le_mul_of_nonneg_left hb2 hαn
    rw [hsplit]
    linarith
  have hexp : (3 * |C| + 1) * Real.exp (b ^ α) ≤ Real.exp (b ^ β) := by
    calc (3 * |C| + 1) * Real.exp (b ^ α) = Real.exp (Real.log (3 * |C| + 1) + b ^ α) := by
          rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ Real.exp (b ^ β) := Real.exp_le_exp.mpr (by linarith)
  have hC := abs_nonneg C
  calc C * (1 + b + Real.exp (b ^ α)) ≤ |C| * (1 + b + Real.exp (b ^ α)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (3 * Real.exp (b ^ α)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ (3 * |C| + 1) * Real.exp (b ^ α) := by nlinarith [Real.exp_pos (b ^ α)]
    _ ≤ Real.exp (b ^ β) := hexp

theorem eventually_loglog_le_exp_rpow {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * (1 + bOf X + Real.exp (bOf X ^ α)) ≤ Real.exp (bOf X ^ β) :=
  tendsto_loglog_atTop.eventually (eventually_le_exp_rpow hα hαβ C)

theorem one_lt_cellNorm {X : ℕ} (hb : 0 < bOf X) {c : ℤ} (hc : 0 ≤ c) : 1 < cellNorm X c := by
  unfold cellNorm
  have hZ : 1 < Real.exp (Real.log (Real.log X) ^ 8) := by
    have h8 := pow_pos (show 0 < Real.log (Real.log X) from hb) 8
    have := Real.add_one_lt_exp h8.ne'
    linarith
  have hρ : 1 ≤ (1 + Real.exp (-Real.log (Real.log X))) ^ c :=
    one_le_zpow₀ (by linarith [Real.exp_pos (-Real.log (Real.log X))]) hc
  nlinarith

theorem cellLevel_eq (X : ℕ) (c : ℤ) : cellLevel X c = Real.log (Real.log (cellNorm X c)) :=
  rfl

theorem cellNorm_eq_exp {X : ℕ} (hb : 0 < bOf X) {c : ℤ} (hc : 0 ≤ c) :
    cellNorm X c = Real.exp (Real.exp (cellLevel X c)) := by
  have h1 := one_lt_cellNorm hb hc
  rw [cellLevel_eq, Real.exp_log (Real.log_pos h1), Real.exp_log (by linarith)]

theorem cellLevel_mono {X : ℕ} (hb : 0 < bOf X) {c c' : ℤ} (hc : 0 ≤ c) (h : c ≤ c') :
    cellLevel X c ≤ cellLevel X c' := by
  have h1 := one_lt_cellNorm hb hc
  have h2 := cellNorm_mono X h
  rw [cellLevel_eq, cellLevel_eq]
  exact Real.log_le_log (Real.log_pos h1) (Real.log_le_log (by linarith) h2)

theorem lt_of_cellLevel_lt {X : ℕ} (hb : 0 < bOf X) {c c' : ℤ} (hc' : 0 ≤ c')
    (h : cellLevel X c < cellLevel X c') : c < c' := by
  by_contra hn
  exact absurd (cellLevel_mono hb hc' (not_lt.mp hn)) (not_le.mpr h)

theorem candidate_norm_le {k X : ℕ} {e : GridRecord D k} {p : PrimeIdeal D.F}
    (hp : p ∈ candidates D k X e) (hb : 0 < bOf X) (he : 0 ≤ e.1) :
    primeNorm p ≤ 2 * Real.exp (Real.exp (cellLevel X e.1)) := by
  have h1 := (cell_bounds hp).2
  have h2 := cellNorm_succ_le (X := X) (show 0 ≤ Real.log (Real.log X) from hb.le) e.1
  rw [cellNorm_eq_exp hb he] at h2
  linarith

theorem firstEligible_levels {fr : CubeFrame D} {ℓ : fr.StrictLabel 2}
    (hfirst : fr.IsFirstEligible ℓ) (hb : 1 ≤ bOf fr.X) :
    (∀ i, bOf fr.X ^ (0.35 : ℝ) ≤ cellLevel fr.X (fr.prefixRecords i).1 ∧
      cellLevel fr.X (fr.prefixRecords i).1 ≤ bOf fr.X ^ (0.45 : ℝ)) ∧
    bOf fr.X ^ (0.72 : ℝ) ≤ cellLevel fr.X fr.recordA.1 ∧
    cellLevel fr.X fr.recordA.1 ≤ bOf fr.X ^ (0.76 : ℝ) ∧
    bOf fr.X ^ (0.84 : ℝ) ≤ cellLevel fr.X fr.recordB.1 ∧
    cellLevel fr.X fr.recordB.1 ≤ bOf fr.X ^ (0.9 : ℝ) := by
  obtain ⟨hpre, hend, -⟩ := hfirst
  have h3545 : bOf fr.X ^ (0.35 : ℝ) ≤ bOf fr.X ^ (0.45 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  refine ⟨fun i => ?_, hend.2.2.1, hend.2.2.2.1, hend.2.2.2.2.1, hend.2.2.2.2.2.1⟩
  obtain ⟨⟨-, -, hlo, hhi⟩, -⟩ := hpre i
  simp only [CubeFrame.prefixBounds] at hlo hhi
  have hk : (0 : ℝ) < fr.k := by exact_mod_cast Fin.pos i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ fr.k := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hu : 0 ≤ bOf fr.X ^ (0.45 : ℝ) - bOf fr.X ^ (0.35 : ℝ) := sub_nonneg.mpr h3545
  constructor
  · refine le_trans ?_ hlo
    have : 0 ≤ ((i : ℕ) : ℝ) * (bOf fr.X ^ (0.45 : ℝ) - bOf fr.X ^ (0.35 : ℝ)) / fr.k :=
      div_nonneg (mul_nonneg hi0 hu) hk.le
    exact le_add_of_nonneg_right this
  · refine hhi.trans ?_
    have : (((i : ℕ) : ℝ) + 1) * (bOf fr.X ^ (0.45 : ℝ) - bOf fr.X ^ (0.35 : ℝ)) / fr.k ≤
        bOf fr.X ^ (0.45 : ℝ) - bOf fr.X ^ (0.35 : ℝ) := by
      rw [div_le_iff₀ hk]
      nlinarith
    linarith

end B0198.Moment.Means
