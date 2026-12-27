module

public import B0156.Graph.Conductance

@[expose] public section

namespace B0156

open Finset

variable {n : ℕ} {F : Finset (Fin n × Fin n)}

lemma edgeSum_add (a b : Fin n → ℝ) : edgeSum F (a + b) = edgeSum F a + edgeSum F b := by
  unfold edgeSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  simp only [Pi.add_apply]
  ring

lemma sq_sub_le_of_pos_neg (a b c : ℝ) :
    (max (a - c) 0 - max (b - c) 0) ^ 2 + (max (c - a) 0 - max (c - b) 0) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b c with h2 | h2
  · rw [max_eq_right (by linarith : a - c ≤ 0), max_eq_right (by linarith : b - c ≤ 0),
      max_eq_left (by linarith : 0 ≤ c - a), max_eq_left (by linarith : 0 ≤ c - b)]
    nlinarith
  · rw [max_eq_right (by linarith : a - c ≤ 0), max_eq_left (by linarith : 0 ≤ b - c),
      max_eq_left (by linarith : 0 ≤ c - a), max_eq_right (by linarith : c - b ≤ 0)]
    nlinarith
  · rw [max_eq_left (by linarith : 0 ≤ a - c), max_eq_right (by linarith : b - c ≤ 0),
      max_eq_right (by linarith : c - a ≤ 0), max_eq_left (by linarith : 0 ≤ c - b)]
    nlinarith
  · rw [max_eq_left (by linarith : 0 ≤ a - c), max_eq_left (by linarith : 0 ≤ b - c),
      max_eq_right (by linarith : c - a ≤ 0), max_eq_right (by linarith : c - b ≤ 0)]
    nlinarith

lemma max_zero_ne_zero_iff (r : ℝ) : max r 0 ≠ 0 ↔ 0 < r := by
  constructor
  · intro h
    by_contra h'
    exact h (max_eq_right (not_lt.mp h'))
  · intro h
    rw [max_eq_left h.le]
    exact h.ne'

theorem exists_center_energy_bound {φ : ℝ} (hφ : 0 ≤ φ)
    (hcut : ∀ S, 2 * volume F S ≤ edgeSum F 1 → φ * volume F S ≤ cutSize F S)
    (f : Fin n → ℝ) : ∃ c : ℝ, φ ^ 2 * edgeSum F (fun x => (f x - c) ^ 2) ≤ 2 * edgeEnergy F f := by
  obtain ⟨c, hc1, hc2⟩ := exists_median (F := F) f
  refine ⟨c, ?_⟩
  set hp : Fin n → ℝ := fun x => max (f x - c) 0 with hpdef
  set hm : Fin n → ℝ := fun x => max (c - f x) 0 with hmdef
  have hvp : 2 * volume F (univ.filter fun x => hp x ≠ 0) ≤ edgeSum F 1 := by
    have : (univ.filter fun x => hp x ≠ 0) = univ.filter fun x => c < f x := by
      ext x
      simp only [mem_filter, mem_univ, true_and, hpdef, max_zero_ne_zero_iff, sub_pos]
    rw [this]
    exact hc1
  have hvm : 2 * volume F (univ.filter fun x => hm x ≠ 0) ≤ edgeSum F 1 := by
    have : (univ.filter fun x => hm x ≠ 0) = univ.filter fun x => f x < c := by
      ext x
      simp only [mem_filter, mem_univ, true_and, hmdef, max_zero_ne_zero_iff, sub_pos]
    rw [this]
    exact hc2
  have bp := energy_bound hφ hcut (h := hp) (fun x => le_max_right _ _) hvp
  have bm := energy_bound hφ hcut (h := hm) (fun x => le_max_right _ _) hvm
  have hsq : (fun x => (f x - c) ^ 2) = (fun x => hp x ^ 2) + fun x => hm x ^ 2 := by
    ext x
    simp only [Pi.add_apply, hpdef, hmdef]
    rcases le_total (f x) c with h | h
    · rw [max_eq_right (by linarith : f x - c ≤ 0), max_eq_left (by linarith : 0 ≤ c - f x)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ f x - c), max_eq_right (by linarith : c - f x ≤ 0)]
      ring
  have hE : edgeEnergy F hp + edgeEnergy F hm ≤ edgeEnergy F f := by
    unfold edgeEnergy
    rw [← sum_add_distrib]
    exact sum_le_sum fun T _ => sq_sub_le_of_pos_neg (f T.1) (f T.2) c
  rw [hsq, edgeSum_add, mul_add]
  linarith

theorem exists_center_vertex_bound {φ d : ℝ} (hφ : 0 ≤ φ)
    (hcut : ∀ S, 2 * volume F S ≤ edgeSum F 1 → φ * volume F S ≤ cutSize F S)
    {W : Finset (Fin n)} (hdeg : ∀ x ∈ W, d ≤ vertexDegree F x) (f : Fin n → ℝ) :
    ∃ c : ℝ, d * φ ^ 2 * ∑ x ∈ W, (f x - c) ^ 2 ≤ 2 * edgeEnergy F f := by
  obtain ⟨c, hc⟩ := exists_center_energy_bound hφ hcut f
  refine ⟨c, ?_⟩
  have h := le_edgeSum_of_degree hdeg (a := fun x => (f x - c) ^ 2) fun x => sq_nonneg _
  have h2 : 0 ≤ φ ^ 2 := sq_nonneg φ
  calc d * φ ^ 2 * ∑ x ∈ W, (f x - c) ^ 2 = φ ^ 2 * (d * ∑ x ∈ W, (f x - c) ^ 2) := by ring
    _ ≤ φ ^ 2 * edgeSum F (fun x => (f x - c) ^ 2) := mul_le_mul_of_nonneg_left h h2
    _ ≤ _ := hc

end B0156
