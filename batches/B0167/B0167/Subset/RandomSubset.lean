module

public import B0167.Subset.TransportMain
public import B0167.Metric.Kirszbraun

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ}

def unifOn (m : ℕ) (B : Finset (Fin n)) (x : Fin n) : ℝ := if x ∈ B then (m : ℝ)⁻¹ else 0

theorem unifOn_nonneg (m : ℕ) (B : Finset (Fin n)) (x : Fin n) : 0 ≤ unifOn m B x := by
  unfold unifOn
  split_ifs
  · positivity
  · exact le_rfl

theorem sum_unifOn {m : ℕ} (hm : 1 ≤ m) {B : Finset (Fin n)} (hB : B.card = m) :
    ∑ x, unifOn m B x = 1 := by
  unfold unifOn
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, hB,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (show m ≠ 0 by omega))

theorem sum_truncatedEnergy_unifOn_le {v : Fin n → Pt n} (_hn : 2 ≤ n) {M H : ℝ} (hM1 : 1 ≤ M)
    (_hMn : M ≤ n) (hH : IsTruncatedBound M v H) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {B : Finset (Fin n)} (hB : B.card = m) {ι : Type} [Fintype ι] (F : Fin n → ι → ℝ)
    (hF0 : ∀ x j, 0 ≤ F x j)
    (hFL : ∀ x ∈ B, ∀ y ∈ B, ∑ j, (F x j - F y j) ^ 2 ≤ ‖v x - v y‖ ^ 2) :
    ∑ j, truncatedEnergy M (unifOn m B) (fun x => F x j) ≤
      360 * H + 72 * (1 + log M) *
        transportCost v (topLevel n m hm1 hmn) (chainKernel v m hm1 hmn) m B := by
  obtain ⟨G, hGF, hG0, hGL⟩ := exists_nonneg_extension v B F (fun x _ j => hF0 x j) hFL
  have hlM : 0 ≤ log M := Real.log_nonneg hM1
  set a : ι → ℝ := fun j => l2Norm (fun _ : Fin n => (n : ℝ)⁻¹) (fun y => G y j) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => l2Norm_nonneg _ _
  have hp := unifOn_nonneg (n := n) m B
  have hp1 := sum_unifOn (n := n) hm1 hB
  have hstep1 : ∀ j, truncatedEnergy M (unifOn m B) (fun x => F x j) ≤
      (m : ℝ)⁻¹ * ∑ x ∈ B, 18 * truncWeight M (a j) (G x j) := fun j => by
    refine (truncatedEnergy_le hM1 hp hp1 (fun x => hF0 x j) (ha0 j)).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ
      (fun x => x ∈ B)]
    rw [Finset.sum_eq_zero (s := univ.filter fun x => ¬ x ∈ B) fun x hx => by
      unfold unifOn; rw [ite_eq_right (mem_filter.1 hx).2]; ring, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold unifOn
    rw [ite_eq_left hx, hGF x hx]
    ring
  set ψ : Fin n → ℝ := fun y => ∑ j, 18 * truncWeight M (a j) (G y j) with hψ
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y =>
    Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (truncWeight_nonneg hM1 _ _)
  have hc0 : (0 : ℝ) ≤ 72 * (1 + log M) := by linarith
  have hφψ : ∀ x y, ψ x ≤ 10 * ψ y + 72 * (1 + log M) * ‖v x - v y‖ ^ 2 := fun x y => by
    have h1 : ∀ j, 18 * truncWeight M (a j) (G x j) ≤
        10 * (18 * truncWeight M (a j) (G y j)) + 72 * (1 + log M) * (G x j - G y j) ^ 2 :=
      fun j => by
        have h18 := mul_le_mul_of_nonneg_left (truncWeight_le_add hM1 (ha0 j) (hG0 x j) (hG0 y j))
          (by norm_num : (0 : ℝ) ≤ 18)
        calc 18 * truncWeight M (a j) (G x j) ≤ 18 * (10 * truncWeight M (a j) (G y j) +
            4 * (1 + log M) * (G x j - G y j) ^ 2) := h18
          _ = _ := by ring
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ univ) => h1 j
    have e1 : ∑ j ∈ univ, (10 * (18 * truncWeight M (a j) (G y j)) +
        72 * (1 + log M) * (G x j - G y j) ^ 2) =
        10 * ψ y + 72 * (1 + log M) * ∑ j, (G x j - G y j) ^ 2 := by
      simp only [hψ, Finset.sum_add_distrib, Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left (hGL x y) hc0
    calc ψ x = ∑ j, 18 * truncWeight M (a j) (G x j) := rfl
      _ ≤ _ := h2
      _ = _ := e1
      _ ≤ _ := by linarith
  obtain ⟨hJ1, -⟩ := topLevel_spec (n := n) hm1 hmn
  have hT := isStochasticFrom_chainKernel v hm1 hmn (topLevel n m hm1 hmn)
  have htop := chainKernel_top v hm1 hmn
  have hTI := transport_inequality hJ1 hT htop hm1 hB v hψ0 hc0 hφψ
  have hψsum : (n : ℝ)⁻¹ * ∑ y, ψ y = 18 * ∑ j, truncatedEnergy M (fun _ => (n : ℝ)⁻¹)
      (fun y => G y j) := by
    simp only [hψ]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold truncatedEnergy
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hHG := hH ι G hG0 hGL
  have hsum1 : ∑ j, truncatedEnergy M (unifOn m B) (fun x => F x j) ≤
      (m : ℝ)⁻¹ * ∑ x ∈ B, ψ x := by
    refine (Finset.sum_le_sum fun j _ => hstep1 j).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hψsum] at hTI
  linarith

end

end B0167
