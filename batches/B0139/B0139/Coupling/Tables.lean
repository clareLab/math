module

public import Mathlib.Analysis.Convex.Birkhoff

@[expose] public section

namespace B0139

open Finset

variable {q : ℕ}

theorem sum_div_max_le_one (r : Fin q → Fin q → ℝ) (hr : ∀ u v, 0 ≤ r u v) (u : Fin q) :
    ∑ v, r u v / max (∑ v', r u v') (∑ u', r u' v) ≤ 1 := by
  rcases (sum_nonneg fun v (_ : v ∈ univ) => hr u v).eq_or_lt with h0 | h0
  · have hz : ∀ v, r u v = 0 := fun v =>
      (sum_eq_zero_iff_of_nonneg fun v _ => hr u v).mp h0.symm v (mem_univ v)
    simp [hz]
  · calc ∑ v, r u v / max (∑ v', r u v') (∑ u', r u' v) ≤ ∑ v, r u v / ∑ v', r u v' :=
          sum_le_sum fun v _ => div_le_div_of_nonneg_left (hr u v) h0 (le_max_left _ _)
      _ = 1 := by rw [← sum_div, div_self h0.ne']

theorem sum_div_max_le_one' (r : Fin q → Fin q → ℝ) (hr : ∀ u v, 0 ≤ r u v) (v : Fin q) :
    ∑ u, r u v / max (∑ v', r u v') (∑ u', r u' v) ≤ 1 := by
  rcases (sum_nonneg fun u (_ : u ∈ univ) => hr u v).eq_or_lt with h0 | h0
  · have hz : ∀ u, r u v = 0 := fun u =>
      (sum_eq_zero_iff_of_nonneg fun u _ => hr u v).mp h0.symm u (mem_univ u)
    simp [hz]
  · calc ∑ u, r u v / max (∑ v', r u v') (∑ u', r u' v) ≤ ∑ u, r u v / ∑ u', r u' v :=
          sum_le_sum fun u _ => div_le_div_of_nonneg_left (hr u v) h0 (le_max_right _ _)
      _ = 1 := by rw [← sum_div, div_self h0.ne']

theorem exists_perm_law (r : Fin q → Fin q → ℝ) (hr : ∀ u v, 0 ≤ r u v) :
    ∃ ν : Equiv.Perm (Fin q) → ℝ, (∀ τ, 0 ≤ ν τ) ∧ ∑ τ, ν τ = 1 ∧
      ∀ u v, r u v / max (∑ v', r u v') (∑ u', r u' v) ≤
        ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin q) => τ u = v), ν τ := by
  set R0 : Fin q → Fin q → ℝ := fun u v => r u v / max (∑ v', r u v') (∑ u', r u' v)
  have hR0 : ∀ u v, 0 ≤ R0 u v := fun u v =>
    div_nonneg (hr u v) (le_trans (sum_nonneg fun v' _ => hr u v') (le_max_left _ _))
  set α : Fin q → ℝ := fun u => 1 - ∑ v, R0 u v
  set β : Fin q → ℝ := fun v => 1 - ∑ u, R0 u v
  have hα : ∀ u, 0 ≤ α u := fun u => sub_nonneg.mpr (sum_div_max_le_one r hr u)
  have hβ : ∀ v, 0 ≤ β v := fun v => sub_nonneg.mpr (sum_div_max_le_one' r hr v)
  set m : ℝ := ∑ u, α u
  have hm : ∑ v, β v = m := by
    simp only [α, β, m, sum_sub_distrib]
    rw [sum_comm]
  have hm0 : 0 ≤ m := sum_nonneg fun u _ => hα u
  set R : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun u v => R0 u v + α u * β v / m
  have hrow : ∀ u, ∑ v, R u v = 1 := by
    intro u
    simp only [R, Matrix.of_apply, sum_add_distrib, mul_div_assoc, ← mul_sum, ← sum_div, hm]
    rcases hm0.eq_or_lt with h | h
    · have : α u = 0 := (sum_eq_zero_iff_of_nonneg fun u _ => hα u).mp h.symm u (mem_univ u)
      have h1 : ∑ v, R0 u v = 1 := by linarith [show α u = 1 - ∑ v, R0 u v from rfl]
      rw [this, h1]
      ring
    · rw [div_self h.ne']
      simp only [α]
      ring
  have hcol : ∀ v, ∑ u, R u v = 1 := by
    intro v
    simp only [R, Matrix.of_apply, sum_add_distrib, div_eq_mul_inv, ← sum_mul]
    rcases hm0.eq_or_lt with h | h
    · have : β v = 0 := (sum_eq_zero_iff_of_nonneg fun v _ => hβ v).mp (hm.trans h.symm) v
        (mem_univ v)
      have h1 : ∑ u, R0 u v = 1 := by linarith [show β v = 1 - ∑ u, R0 u v from rfl]
      rw [this, h1]
      ring
    · rw [mul_comm (∑ u, α u) (β v), mul_assoc, show ∑ u, α u = m from rfl,
        mul_inv_cancel₀ h.ne']
      simp only [β]
      ring
  have hR : R ∈ doublyStochastic ℝ (Fin q) := by
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun u v => add_nonneg (hR0 u v) (div_nonneg (mul_nonneg (hα u) (hβ v)) hm0),
      hrow, hcol⟩
  obtain ⟨ν, hν0, hν1, hνR⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hR
  refine ⟨ν, hν0, hν1, fun u v => ?_⟩
  have hentry : R u v = ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin q) => τ u = v), ν τ := by
    rw [← hνR, Matrix.sum_apply, sum_filter]
    refine sum_congr rfl fun τ _ => ?_
    simp [Matrix.smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [← hentry]
  change R0 u v ≤ R0 u v + α u * β v / m
  have : 0 ≤ α u * β v / m := div_nonneg (mul_nonneg (hα u) (hβ v)) hm0
  linarith

theorem sq_div_mul_le_div_max {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    c ^ 2 / (a * b) ≤ c / max a b := by
  have ha0 : 0 < a := lt_of_lt_of_le hc ha
  have hb0 : 0 < b := lt_of_lt_of_le hc hb
  rw [div_le_div_iff₀ (mul_pos ha0 hb0) (lt_max_of_lt_left ha0)]
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    nlinarith [mul_nonneg (mul_nonneg hc.le hb0.le) (sub_nonneg.mpr ha)]
  · rw [max_eq_left h]
    nlinarith [mul_nonneg (mul_nonneg hc.le ha0.le) (sub_nonneg.mpr hb)]

end B0139
