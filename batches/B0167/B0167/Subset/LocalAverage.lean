module

public import B0167.Subset.LocalBound
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ} {v : Fin n → Pt n}

theorem one_add_min_log_ge {K : ℕ} (hK2 : 2 ≤ K) (hKn : 2 * K ≤ n) (hKsq : K ^ 2 ≤ n) {M : ℝ}
    (hM1 : 1 ≤ M) (hMn : M ≤ n) :
    (1 + log M) / 2 ≤ 1 + min (log (1 / (((K : ℝ) - 1) / n))) (log M) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    linarith
  have hlM : 0 ≤ log M := Real.log_nonneg hM1
  have e : 1 / (((K : ℝ) - 1) / n) = n / ((K : ℝ) - 1) := by field_simp
  rw [e]
  have hq : log M ≤ 2 * log (n / ((K : ℝ) - 1)) := by
    rw [← Real.log_rpow (div_pos hn0 (by linarith)), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    refine Real.log_le_log (by linarith) ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h1 : ((K : ℝ) - 1) ^ 2 ≤ n := by
      have : ((K : ℝ)) ^ 2 ≤ n := by exact_mod_cast hKsq
      nlinarith
    have h2 : M * ((K : ℝ) - 1) ^ 2 ≤ M * n := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : M * (n : ℝ) ≤ n * n := mul_le_mul_of_nonneg_right hMn hn0.le
    nlinarith
  have h4 : log M / 2 ≤ min (log (n / ((K : ℝ) - 1))) (log M) :=
    le_min (by linarith) (by linarith)
  linarith

theorem truncatedBound_cells {K : ℕ} (hK2 : 2 ≤ K) (hKn : 2 * K ≤ n) (hKsq : K ^ 2 ≤ n)
    {M H : ℝ} (hM1 : 1 ≤ M) (hMn : M ≤ n) (hH : IsTruncatedBound M v H) {β : ℝ} (hβ1 : β ≤ 1)
    (ρ : Equiv.Perm (Fin n)) :
    (1 + log M) / 200 * ((n : ℝ)⁻¹ * ∑ y, ∑ z, cellDist v (cell v K β ρ y) z ^ 2) ≤ H := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set c : ℝ := (√2)⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (Real.sqrt_nonneg 2)
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [hc, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  set G : Fin n → Fin n → ℝ := fun z y => c * cellDist v (cell v K β ρ y) z with hG
  have hG0 : ∀ z y, 0 ≤ G z y := fun z y => mul_nonneg hc0 (cellDist_nonneg _ _)
  have hGL : ∀ z z', ∑ y, (G z y - G z' y) ^ 2 ≤ ‖v z - v z'‖ ^ 2 := fun z z' => by
    have h := sum_sq_cellDist_sub_le (v := v) K β ρ z z'
    have e : ∑ y, (G z y - G z' y) ^ 2 =
        c ^ 2 * ∑ y, (cellDist v (cell v K β ρ y) z - cellDist v (cell v K β ρ y) z') ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by simp only [hG]; ring
    rw [e, hc2]
    linarith
  have hsum := hH (Fin n) G hG0 hGL
  have hp : ∀ z : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ => inv_nonneg.2 hn0.le
  have hp1 : ∑ _z : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn0.ne'
  have hK1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    linarith
  have hq0 : 0 < ((K : ℝ) - 1) / n := div_pos (by linarith) hn0
  have hq : ((K : ℝ) - 1) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    have : (2 : ℝ) * K ≤ n := by exact_mod_cast hKn
    linarith
  have hmin := one_add_min_log_ge hK2 hKn hKsq hM1 hMn
  have hterm : ∀ y, (1 + log M) / 200 * ((n : ℝ)⁻¹ * ∑ z, cellDist v (cell v K β ρ y) z ^ 2) ≤
      truncatedEnergy M (fun _ => (n : ℝ)⁻¹) (fun z => G z y) := fun y => by
    have e1 : truncatedEnergy M (fun _ => (n : ℝ)⁻¹) (fun z => G z y) =
        c ^ 2 * truncatedEnergy M (fun _ => (n : ℝ)⁻¹) (fun z => cellDist v (cell v K β ρ y) z) :=
      truncatedEnergy_smul hM1 hp _ hc0
    have hsupp : ∑ z, (if 0 < cellDist v (cell v K β ρ y) z then (n : ℝ)⁻¹ else 0) ≤
        ((K : ℝ) - 1) / n := by
      calc ∑ z, (if 0 < cellDist v (cell v K β ρ y) z then (n : ℝ)⁻¹ else 0)
          ≤ ∑ z, (if z ∈ cell v K β ρ y then (n : ℝ)⁻¹ else 0) := by
            refine Finset.sum_le_sum fun z _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · rw [cellDist_eq_zero h2] at h1
              exact absurd h1 (lt_irrefl 0)
            · exact inv_nonneg.2 hn0.le
            · exact le_rfl
        _ = (cell v K β ρ y).card * (n : ℝ)⁻¹ := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
        _ ≤ ((K : ℝ) - 1) / n := by
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hn0.le)
            have h := card_cell_le (v := v) (by omega : 1 ≤ K) hβ1 ρ y
            have h' : ((cell v K β ρ y).card : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast h
            rw [Nat.cast_sub (by omega)] at h'
            simpa using h'
    have hge := truncatedEnergy_ge_of_support hM1 hp hp1 (fun z => cellDist_nonneg _ z) hq0 hq
      hsupp
    rw [l2Norm_sq hp, ← Finset.mul_sum] at hge
    rw [e1, hc2]
    have hS0 : 0 ≤ (n : ℝ)⁻¹ * ∑ z, cellDist v (cell v K β ρ y) z ^ 2 :=
      mul_nonneg (inv_nonneg.2 hn0.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left hmin hS0
    linarith
  calc (1 + log M) / 200 * ((n : ℝ)⁻¹ * ∑ y, ∑ z, cellDist v (cell v K β ρ y) z ^ 2)
      = ∑ y, (1 + log M) / 200 * ((n : ℝ)⁻¹ * ∑ z, cellDist v (cell v K β ρ y) z ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ y, truncatedEnergy M (fun _ => (n : ℝ)⁻¹) (fun z => G z y) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ ≤ H := hsum

end

end B0167
