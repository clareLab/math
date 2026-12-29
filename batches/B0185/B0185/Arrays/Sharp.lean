module

public import B0185.Arrays.Variance
public import B0185.Arrays.Tests

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B} {k : ℕ}

theorem mean_line_defect (hk : 0 < k) {w : Grid A B k → ℝ}
    (f : Fin k → Grid A B k → Fin k → A × B) (hf : ∀ i, LineBound w (f i)) :
    ∑ g, w g * ((∑ i, productDefect (empirical (f i g))) / k) ≤ 1 / k := by
  have hh := sum_le_sum fun i (_ : i ∈ univ) =>
    hf i (fun u => productDefect (empirical u)) (1 / k) (sampleMean_defect hk)
  rw [sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  simp only [mul_div_assoc', mul_sum, ← sum_div]
  rw [div_le_iff₀ (by positivity : 0 < (k : ℝ)), mul_comm (1 / (k : ℝ))]
  exact hh

theorem sharpArrayTests_of_zero (hP : IsLaw P) (h : T P = 0) : SharpArrayTests P := by
  intro k hk
  obtain ⟨w, hw, hs, he, hp, hr, hc⟩ := sampling_law (fun _ => label_approximation hP h) k
  have h1 := cell_bound hk hP hw he hp
  have h2 := mean_line_defect hk (fun i g => g i) hr
  have h3 := mean_line_defect hk (fun j g i => g i j) hc
  have hmean : ∑ g, w g * arrayDistance P g ≤ 4 / k := by
    unfold arrayDistance
    simp only [mul_add, sum_add_distrib]
    refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
    ring
  by_contra hn
  unfold ArrayPasses at hn
  simp only [not_exists, not_and, not_le] at hn
  have hlt : ∀ g, 0 < w g → w g * (4 / k) < w g * arrayDistance P g :=
    fun g hg => mul_lt_mul_of_pos_left (hn g (hs g hg)) hg
  obtain ⟨g, hg⟩ := exists_pos_of_isLaw hw
  have hu : ∑ g, w g * (4 / k) < ∑ g, w g * arrayDistance P g := by
    refine sum_lt_sum (fun a _ => ?_) ⟨g, mem_univ _, hlt g hg⟩
    rcases (hw.1 a).eq_or_lt with ha | ha
    · simp [← ha]
    exact (hlt a ha).le
  rw [← sum_mul, hw.2, one_mul] at hu
  exact hu.not_ge hmean

end B0185
