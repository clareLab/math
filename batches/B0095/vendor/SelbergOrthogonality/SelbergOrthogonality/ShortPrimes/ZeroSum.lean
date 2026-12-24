module

public import SelbergOrthogonality.ShortPrimes.MeanSquare
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

noncomputable section

open Complex MeasureTheory Finset

namespace Selberg.ShortPrimes

theorem natAbs_round_cast (y : ℝ) : ((round y).natAbs : ℝ) = |((round y : ℤ) : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem multiset_sum_le_window {W : Multiset ℂ} {N : ℝ}
    (hN : ∀ τ : ℝ, ((W.filter fun ρ => |ρ.im - τ| ≤ 1 / 2).card : ℝ) ≤ N) (c : ℝ)
    {φ : ℂ → ℝ} {β : ℕ → ℝ} (hβ0 : ∀ k, 0 ≤ β k)
    (hφ : ∀ ρ ∈ W, φ ρ ≤ β (round (ρ.im - c)).natAbs) {Bβ : ℝ}
    (hB : ∀ n, ∑ k ∈ range n, β k ≤ Bβ) :
    (W.map φ).sum ≤ 2 * N * Bβ := by
  classical
  set κ : ℂ → ℕ := fun ρ => (round (ρ.im - c)).natAbs with hκ
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) (hN 0)
  have h1 : (W.map φ).sum ≤ (W.map fun ρ => β (κ ρ)).sum := Multiset.sum_map_le_sum_map _ _ hφ
  have h2 : (W.map fun ρ => β (κ ρ)).sum =
      ∑ k ∈ (W.map κ).toFinset, ((W.map κ).count k : ℝ) * β k := by
    rw [show (fun ρ => β (κ ρ)) = β ∘ κ from rfl, ← Multiset.map_map β κ,
      Finset.sum_multiset_map_count]
    simp [nsmul_eq_mul]
  have hwin : ∀ ρ : ℂ, |ρ.im - (c + κ ρ)| ≤ 1 / 2 ∨ |ρ.im - (c - κ ρ)| ≤ 1 / 2 := by
    intro ρ
    have hr := abs_sub_round (ρ.im - c)
    have hk : (κ ρ : ℝ) = |((round (ρ.im - c) : ℤ) : ℝ)| := natAbs_round_cast _
    rcases abs_cases ((round (ρ.im - c) : ℤ) : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · left
      rw [hk, h]
      convert hr using 2
      ring
    · right
      rw [hk, h]
      convert hr using 2
      ring
  have h3 : ∀ k, ((W.map κ).count k : ℝ) ≤ 2 * N := by
    intro k
    rw [Multiset.count_map]
    have hle : W.filter (fun a => k = κ a) ≤
        W.filter (fun ρ => |ρ.im - (c + k)| ≤ 1 / 2) +
          W.filter (fun ρ => |ρ.im - (c - k)| ≤ 1 / 2) := by
      rw [Multiset.le_iff_count]
      intro ρ
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
        Multiset.count_filter]
      by_cases hk : k = κ ρ
      · rw [ite_eq_left hk]
        subst hk
        rcases hwin ρ with h | h
        · rw [ite_eq_left h]
          omega
        · rw [ite_eq_left h]
          omega
      · rw [ite_eq_right hk]
        omega
    have hc := Multiset.card_le_card hle
    rw [Multiset.card_add] at hc
    have hc' : ((W.filter (fun a => k = κ a)).card : ℝ) ≤
        ((W.filter (fun ρ => |ρ.im - (c + k)| ≤ 1 / 2)).card : ℝ) +
          ((W.filter (fun ρ => |ρ.im - (c - k)| ≤ 1 / 2)).card : ℝ) := by
      exact_mod_cast hc
    linarith [hN (c + k), hN (c - k)]
  set S := (W.map κ).toFinset with hS
  have hsub : S ⊆ range (S.sup id + 1) := by
    intro k hk
    rw [mem_range, Nat.lt_succ_iff]
    exact Finset.le_sup (f := id) hk
  rw [h2] at h1
  calc (W.map φ).sum ≤ ∑ k ∈ S, ((W.map κ).count k : ℝ) * β k := h1
    _ ≤ ∑ k ∈ S, 2 * N * β k := sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h3 k) (hβ0 k)
    _ = 2 * N * ∑ k ∈ S, β k := by rw [mul_sum]
    _ ≤ 2 * N * ∑ k ∈ range (S.sup id + 1), β k :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hβ0 k)
          (by positivity)
    _ ≤ 2 * N * Bβ := by gcongr; exact hB _

def kernBeta (k : ℕ) : ℝ := (if k = 0 then 1 else 0) + 4 / (k : ℝ) ^ 2

theorem kernBeta_nonneg (k : ℕ) : 0 ≤ kernBeta k := by
  unfold kernBeta
  split_ifs <;> positivity

theorem sum_kernBeta_le (n : ℕ) : ∑ k ∈ range n, kernBeta k ≤ 9 := by
  unfold kernBeta
  rw [sum_add_distrib, sum_ite_eq' (range n) 0]
  have h1 : (if 0 ∈ range n then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h2 : ∑ k ∈ range n, 4 / (k : ℝ) ^ 2 ≤ 4 * (Real.pi ^ 2 / 6) := by
    have hs := sum_le_hasSum (range n) (fun i _ => by positivity) hasSum_zeta_two
    calc ∑ k ∈ range n, 4 / (k : ℝ) ^ 2 = 4 * ∑ k ∈ range n, 1 / (k : ℝ) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by ring
      _ ≤ _ := by gcongr
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  nlinarith

theorem sum_kern_window_le {W : Multiset ℂ} {N : ℝ}
    (hN : ∀ τ : ℝ, ((W.filter fun ρ => |ρ.im - τ| ≤ 1 / 2).card : ℝ) ≤ N) (γ₀ : ℝ) :
    (W.map fun ρ => (1 + (γ₀ - ρ.im) ^ 2)⁻¹).sum ≤ 18 * N := by
  have := multiset_sum_le_window hN γ₀ kernBeta_nonneg (φ := fun ρ => (1 + (γ₀ - ρ.im) ^ 2)⁻¹)
    (fun ρ _ => ?_) sum_kernBeta_le
  · linarith
  have hr := abs_sub_round (ρ.im - γ₀)
  have hk := natAbs_round_cast (ρ.im - γ₀)
  set k := (round (ρ.im - γ₀)).natAbs
  unfold kernBeta
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [ite_eq_left h0]
    have : (1 + (γ₀ - ρ.im) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have : (0 : ℝ) ≤ 4 / (k : ℝ) ^ 2 := by positivity
    linarith
  · rw [ite_eq_right h0.ne', zero_add]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
    have hd : (k : ℝ) / 2 ≤ |γ₀ - ρ.im| := by
      rw [abs_sub_comm]
      have := abs_sub_abs_le_abs_sub ((round (ρ.im - γ₀) : ℤ) : ℝ) (ρ.im - γ₀)
      rw [abs_sub_comm] at hr
      linarith
    have hsq : (k : ℝ) ^ 2 / 4 ≤ (γ₀ - ρ.im) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hd 2
      rw [sq_abs] at this
      linarith
    rw [div_eq_mul_inv 4, ← inv_inv (4 : ℝ), ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    nlinarith

def minBeta (δ : ℝ) (k : ℕ) : ℝ := if k = 0 then δ ^ 2 else min (δ ^ 2) (4 / (k : ℝ) ^ 2)

theorem minBeta_nonneg (δ : ℝ) (k : ℕ) : 0 ≤ minBeta δ k := by
  unfold minBeta
  split_ifs
  · positivity
  · exact le_min (by positivity) (by positivity)

theorem sum_minBeta_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∑ k ∈ range n, minBeta δ k ≤ 9 * δ + δ ^ 2 := by
  classical
  set m : ℕ := ⌊δ⁻¹⌋₊ with hm
  have hm1 : (m : ℝ) ≤ δ⁻¹ := Nat.floor_le (by positivity)
  have hm2 : δ⁻¹ < m + 1 := Nat.lt_floor_add_one _
  have hpt : ∀ k ∈ range n, minBeta δ k ≤
      (if k ≤ m then δ ^ 2 else 0) + (if m < k then 4 * ((k : ℝ) ^ 2)⁻¹ else 0) := by
    intro k _
    unfold minBeta
    by_cases hk : k ≤ m
    · have h' : ¬ m < k := by omega
      rw [ite_eq_left hk, ite_eq_right h', add_zero]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    · have h' : m < k := by omega
      have h0 : k ≠ 0 := by omega
      rw [ite_eq_right hk, ite_eq_left h', zero_add, ite_eq_right h0]
      exact (min_le_right _ _).trans (le_of_eq (div_eq_mul_inv _ _))
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero, add_zero, add_zero,
    sum_const, nsmul_eq_mul, ← mul_sum]
  have hc : ((filter (fun k => k ≤ m) (range n)).card : ℝ) ≤ m + 1 := by
    have : filter (fun k => k ≤ m) (range n) ⊆ range (m + 1) := by
      intro k hk
      rw [mem_filter] at hk
      rw [mem_range]
      omega
    have := card_le_card this
    rw [card_range] at this
    exact_mod_cast this
  have hI : filter (fun k => m < k) (range n) = Ioo m n := by
    ext k
    simp only [mem_filter, mem_range, mem_Ioo]
    omega
  rw [hI]
  have hs := sum_Ioo_inv_sq_le (α := ℝ) m n
  have e1 : ((m : ℝ) + 1) * δ ^ 2 ≤ δ + δ ^ 2 := by
    have : (m : ℝ) * δ ≤ 1 := by
      calc (m : ℝ) * δ ≤ δ⁻¹ * δ := by gcongr
        _ = 1 := inv_mul_cancel₀ hδ.ne'
    nlinarith
  have e2 : 2 / ((m : ℝ) + 1) ≤ 2 * δ := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 < ((m : ℝ) + 1) * δ := by
      calc (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
        _ < ((m : ℝ) + 1) * δ := by gcongr
    linarith
  have hδ2 : 0 ≤ δ ^ 2 := by positivity
  calc ((filter (fun k => k ≤ m) (range n)).card : ℝ) * δ ^ 2 +
        4 * ∑ x ∈ Ioo m n, ((x : ℝ) ^ 2)⁻¹
      ≤ ((m : ℝ) + 1) * δ ^ 2 + 4 * (2 / ((m : ℝ) + 1)) := by
        gcongr
    _ ≤ (δ + δ ^ 2) + 4 * (2 * δ) := by gcongr
    _ = 9 * δ + δ ^ 2 := by ring

theorem sum_min_window_le {W : Multiset ℂ} {N : ℝ}
    (hN : ∀ τ : ℝ, ((W.filter fun ρ => |ρ.im - τ| ≤ 1 / 2).card : ℝ) ≤ N)
    {δ : ℝ} (hδ : 0 < δ) :
    (W.map fun ρ => min (δ ^ 2) (‖ρ‖ ^ 2)⁻¹).sum ≤ 2 * N * (9 * δ + δ ^ 2) := by
  refine multiset_sum_le_window hN 0 (minBeta_nonneg δ) (fun ρ hρ => ?_) (sum_minBeta_le hδ)
  have hr := abs_sub_round (ρ.im - 0)
  have hk := natAbs_round_cast (ρ.im - 0)
  set k := (round (ρ.im - 0)).natAbs
  unfold minBeta
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [ite_eq_left h0]
    exact min_le_left _ _
  · rw [ite_eq_right h0.ne']
    refine min_le_min le_rfl ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
    have hd : (k : ℝ) / 2 ≤ ‖ρ‖ := by
      have h1 := abs_im_le_norm ρ
      have := abs_sub_abs_le_abs_sub ((round (ρ.im - 0) : ℤ) : ℝ) (ρ.im - 0)
      rw [abs_sub_comm] at hr
      rw [sub_zero] at this hr hk
      linarith
    have hsq : (k : ℝ) ^ 2 / 4 ≤ ‖ρ‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hd 2
      linarith
    rw [div_eq_mul_inv 4, ← inv_inv (4 : ℝ), ← mul_inv]
    exact inv_anti₀ (by positivity) (by linarith)

theorem norm_exp_sub_one_le {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp w.re := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => Complex.exp (t * w))
    (f' := fun t : ℝ => w * Complex.exp (t * w)) (C := ‖w‖ * Real.exp w.re) (fun t _ => ?_)
    (fun t ht => ?_)
  · simpa using key
  · have := ((hasDerivAt_id (t : ℂ)).mul_const w).cexp
    have h2 := this.comp_ofReal
    refine (h2.hasDerivWithinAt).congr_deriv ?_
    simp only [id, one_mul]
    ring
  · rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have : (t * w).re = t * w.re := by simp
    rw [this]
    nlinarith [ht.1, ht.2]

theorem norm_cpow_sub_one_le {δ : ℝ} (hδ : 0 ≤ δ) {s : ℂ} (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) :
    ‖((1 + δ : ℝ) : ℂ) ^ s - 1‖ ≤ (2 + δ) * min (‖s‖ * δ) 1 := by
  have hy : (0 : ℝ) < 1 + δ := by linarith
  have hy0 : ((1 + δ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hlog0 : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hlogδ : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos hy
    linarith
  have hpow : ‖((1 + δ : ℝ) : ℂ) ^ s‖ ≤ 1 + δ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    calc (1 + δ) ^ s.re ≤ (1 + δ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs1
      _ = 1 + δ := Real.rpow_one _
  have hA : ‖((1 + δ : ℝ) : ℂ) ^ s - 1‖ ≤ 2 + δ := by
    have := norm_sub_le (((1 + δ : ℝ) : ℂ) ^ s) 1
    rw [norm_one] at this
    linarith
  have hB : ‖((1 + δ : ℝ) : ℂ) ^ s - 1‖ ≤ ‖s‖ * δ * (1 + δ) := by
    rw [cpow_def_of_ne_zero hy0, ← ofReal_log hy.le]
    set w : ℂ := (Real.log (1 + δ) : ℂ) * s with hw
    have hwre : w.re = Real.log (1 + δ) * s.re := by simp [hw]
    have hwre0 : 0 ≤ w.re := by rw [hwre]; positivity
    refine (norm_exp_sub_one_le hwre0).trans ?_
    have hn : ‖w‖ = Real.log (1 + δ) * ‖s‖ := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog0]
    have he : Real.exp w.re ≤ 1 + δ := by
      rw [hwre]
      calc Real.exp (Real.log (1 + δ) * s.re) ≤ Real.exp (Real.log (1 + δ)) := by
            gcongr
            exact mul_le_of_le_one_right hlog0 hs1
        _ = 1 + δ := Real.exp_log hy
    rw [hn]
    calc Real.log (1 + δ) * ‖s‖ * Real.exp w.re ≤ δ * ‖s‖ * (1 + δ) := by gcongr
      _ = ‖s‖ * δ * (1 + δ) := by ring
  rcases le_total (‖s‖ * δ) 1 with h | h
  · rw [min_eq_left h]
    refine hB.trans ?_
    have : 0 ≤ ‖s‖ * δ := by positivity
    nlinarith
  · rw [min_eq_right h, mul_one]
    exact hA

end Selberg.ShortPrimes
