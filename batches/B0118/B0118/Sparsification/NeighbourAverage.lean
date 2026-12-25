module

public import B0118.Sparsification.BilinearBound
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0118

open Finset

noncomputable section

variable {n : ℕ}

theorem sq_sum_le_card_mul {ι : Type} (s : Finset ι) (a : ι → ℝ) :
    (∑ k ∈ s, a k) ^ 2 ≤ s.card * ∑ k ∈ s, a k ^ 2 := by
  have key : ∀ t : ℝ, 2 * t * (∑ k ∈ s, a k) ≤ 1 * (∑ k ∈ s, a k ^ 2 + t ^ 2 * s.card) := by
    intro t
    have h1 : ∀ k ∈ s, 2 * t * a k ≤ a k ^ 2 + t ^ 2 := fun k _ => by
      nlinarith [sq_nonneg (a k - t)]
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have h := sq_le_of_forall_two_mul_le (by positivity) key
  calc (∑ k ∈ s, a k) ^ 2 ≤ 1 ^ 2 * (∑ k ∈ s, a k ^ 2) * s.card := h
    _ = _ := by ring

theorem two_mul_mul_le_abs_mul (h b c : ℝ) : 2 * b * c * h ≤ |h| * (b ^ 2 + c ^ 2) := by
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]
    nlinarith [mul_nonneg hh (sq_nonneg (b - c))]
  · rw [abs_of_neg hh]
    nlinarith [mul_nonneg (neg_nonneg.2 hh.le) (sq_nonneg (b + c))]

theorem sq_sum_mul_le (h u v : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, ∑ j, h i j * u i j * v i j) ^ 2 ≤
      (∑ i, ∑ j, |h i j| * u i j ^ 2) * ∑ i, ∑ j, |h i j| * v i j ^ 2 := by
  have key : ∀ t : ℝ, 2 * t * (∑ i, ∑ j, h i j * u i j * v i j) ≤
      1 * (∑ i, ∑ j, |h i j| * v i j ^ 2 + t ^ 2 * ∑ i, ∑ j, |h i j| * u i j ^ 2) := by
    intro t
    have h1 : ∀ i j, 2 * t * (h i j * u i j * v i j) ≤
        |h i j| * v i j ^ 2 + t ^ 2 * (|h i j| * u i j ^ 2) := by
      intro i j
      have := two_mul_mul_le_abs_mul (h i j) (t * u i j) (v i j)
      nlinarith [this]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ univ) => Finset.sum_le_sum fun j
      (_ : j ∈ univ) => h1 i j
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h2
    linarith
  have hQ : 0 ≤ 1 * ∑ i, ∑ j, |h i j| * u i j ^ 2 :=
    mul_nonneg zero_le_one (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hs := sq_le_of_forall_two_mul_le hQ key
  calc _ ≤ 1 ^ 2 * (∑ i, ∑ j, |h i j| * v i j ^ 2) * ∑ i, ∑ j, |h i j| * u i j ^ 2 := hs
    _ = _ := by ring

def rowEnergy (w X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * ∑ k, (X i k - X j k) ^ 2

def neighbourMean (N : Fin n → Finset (Fin n)) (K : ℕ) (X : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : ℝ :=
  (∑ k ∈ N i, X k i) / K

theorem rowEnergy_nonneg {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ rowEnergy w X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw.2.2 i j) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem mul_sq_sub_neighbourMean_le {w X : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hX : ∀ i j, X j i = -X i j) {K : ℕ} (hK : 0 < K) {N : Fin n → Finset (Fin n)}
    {i j : Fin n} (hcard : (N i).card = K) (hle : ∀ k ∈ N i, w i j ≤ w i k) :
    w i j * (X i j - neighbourMean N K X i) ^ 2 ≤
      2 / K * (∑ k ∈ N i, w i k * (X i j - X k j) ^ 2 +
        ∑ k ∈ N i, w i j * (X i k - X j k) ^ 2) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hw0 : 0 ≤ w i j := hw.2.2 i j
  have hK0 : (K : ℝ) ≠ 0 := hKr.ne'
  have e : X i j - neighbourMean N K X i = (∑ k ∈ N i, (X i j - X k i)) / K := by
    rw [neighbourMean, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hK0]
  have hcs := sq_sum_le_card_mul (N i) (fun k => X i j - X k i)
  rw [hcard] at hcs
  have hterm : ∀ k ∈ N i, w i j * (X i j - X k i) ^ 2 ≤
      2 * (w i k * (X i j - X k j) ^ 2 + w i j * (X i k - X j k) ^ 2) := by
    intro k hk
    have h1 : X i j - X k i = (X i j - X k j) + (X i k - X j k) := by
      rw [hX i k, hX j k]
      ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_right (hle k hk) (sq_nonneg (X i j - X k j))
    nlinarith [mul_nonneg hw0 (sq_nonneg (X i j - X k j - (X i k - X j k)))]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  rw [e, div_pow]
  calc w i j * ((∑ k ∈ N i, (X i j - X k i)) ^ 2 / (K : ℝ) ^ 2)
      ≤ w i j * ((K : ℝ) * (∑ k ∈ N i, (X i j - X k i) ^ 2) / (K : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs (by positivity)) hw0
    _ = (w i j * ∑ k ∈ N i, (X i j - X k i) ^ 2) / K := by
        rw [sq, mul_div_mul_left _ _ hK0, mul_div_assoc]
    _ ≤ (2 * (∑ k ∈ N i, w i k * (X i j - X k j) ^ 2 +
          ∑ k ∈ N i, w i j * (X i k - X j k) ^ 2)) / K :=
        div_le_div_of_nonneg_right hsum hKr.le
    _ = _ := by ring

theorem sum_ite_sq_sub_neighbourMean_le {w X : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hX : ∀ i j, X j i = -X i j) {K : ℕ} (hK : 0 < K) {N : Fin n → Finset (Fin n)}
    {A : Fin n → Fin n → Prop} [∀ i j, Decidable (A i j)]
    (hN : ∀ i j, A i j → (N i).card = K ∧ ∀ k ∈ N i, w i j ≤ w i k) :
    ∑ i, ∑ j, (if A i j then w i j * (X i j - neighbourMean N K X i) ^ 2 else 0) ≤
      4 / K * rowEnergy w X := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hF1 : ∀ i j, 0 ≤ ∑ k ∈ N i, w i k * (X i j - X k j) ^ 2 := fun i j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hw.2.2 i k) (sq_nonneg _)
  have hF2 : ∀ i j, 0 ≤ ∑ k ∈ N i, w i j * (X i k - X j k) ^ 2 := fun i j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hw.2.2 i j) (sq_nonneg _)
  have step : ∀ i j, (if A i j then w i j * (X i j - neighbourMean N K X i) ^ 2 else 0) ≤
      2 / K * (∑ k ∈ N i, w i k * (X i j - X k j) ^ 2 +
        ∑ k ∈ N i, w i j * (X i k - X j k) ^ 2) := by
    intro i j
    split_ifs with hA
    · exact mul_sq_sub_neighbourMean_le hw hX hK (hN i j hA).1 (hN i j hA).2
    · exact mul_nonneg (by positivity) (add_nonneg (hF1 i j) (hF2 i j))
  have S1 : ∑ i, ∑ j, ∑ k ∈ N i, w i k * (X i j - X k j) ^ 2 ≤ rowEnergy w X := by
    unfold rowEnergy
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    calc ∑ k ∈ N i, ∑ j, w i k * (X i j - X k j) ^ 2
        = ∑ k ∈ N i, w i k * ∑ j, (X i j - X k j) ^ 2 := by simp only [Finset.mul_sum]
      _ ≤ ∑ k, w i k * ∑ j, (X i j - X k j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
          mul_nonneg (hw.2.2 i k) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have S2 : ∑ i, ∑ j, ∑ k ∈ N i, w i j * (X i k - X j k) ^ 2 ≤ rowEnergy w X := by
    unfold rowEnergy
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => sq_nonneg _)
      (hw.2.2 i j)
  calc _ ≤ ∑ i, ∑ j, 2 / (K : ℝ) * (∑ k ∈ N i, w i k * (X i j - X k j) ^ 2 +
        ∑ k ∈ N i, w i j * (X i k - X j k) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => step i j
    _ = 2 / (K : ℝ) * (∑ i, ∑ j, ∑ k ∈ N i, w i k * (X i j - X k j) ^ 2 +
        ∑ i, ∑ j, ∑ k ∈ N i, w i j * (X i k - X j k) ^ 2) := by
        simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    _ ≤ 2 / (K : ℝ) * (rowEnergy w X + rowEnergy w X) :=
        mul_le_mul_of_nonneg_left (add_le_add S1 S2) (by positivity)
    _ = _ := by ring

theorem sum_ite_sq_sub_half_le {w X : Matrix (Fin n) (Fin n) ℝ} (hws : w.IsSymm)
    (hX : ∀ i j, X j i = -X i j) {A : Fin n → Fin n → Prop} [∀ i j, Decidable (A i j)]
    (hA : ∀ i j, A i j → A j i) (hw0 : ∀ i j, 0 ≤ w i j) (m : Fin n → ℝ) :
    ∑ i, ∑ j, (if A i j then w i j * (X i j - (m i / 2 - m j / 2)) ^ 2 else 0) ≤
      ∑ i, ∑ j, (if A i j then w i j * (X i j - m i) ^ 2 else 0) := by
  have step : ∀ i j, (if A i j then w i j * (X i j - (m i / 2 - m j / 2)) ^ 2 else 0) ≤
      (if A i j then w i j * (X i j - m i) ^ 2 else 0) / 2 +
        (if A j i then w j i * (X j i - m j) ^ 2 else 0) / 2 := by
    intro i j
    by_cases h : A i j
    · simp only [h, hA i j h, ite_true]
      rw [hws.apply i j, hX i j]
      nlinarith [mul_nonneg (hw0 i j) (sq_nonneg (X i j - m i - (X i j + m j)))]
    · have h' : ¬ A j i := fun h' => h (hA j i h')
      simp [h, h']
  have swap : ∑ i, ∑ j, (if A j i then w j i * (X j i - m j) ^ 2 else 0) =
      ∑ i, ∑ j, (if A i j then w i j * (X i j - m i) ^ 2 else 0) := Finset.sum_comm
  calc _ ≤ ∑ i, ∑ j, ((if A i j then w i j * (X i j - m i) ^ 2 else 0) / 2 +
        (if A j i then w j i * (X j i - m j) ^ 2 else 0) / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => step i j
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, swap]
        ring

theorem sum_mul_sq_le_half_rowEnergy {w X : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hX : ∀ i j, X j i = -X i j) :
    ∑ i, ∑ j, w i j * X i j ^ 2 ≤ rowEnergy w X / 2 := by
  have hX0 : ∀ i, X i i = 0 := fun i => by linarith [hX i i]
  unfold rowEnergy
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [hw.2.1 i]
    simp
  · have h2 : (X i i - X j i) ^ 2 + (X i j - X j j) ^ 2 ≤ ∑ k, (X i k - X j k) ^ 2 := by
      have h4 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
        fun k _ _ => sq_nonneg (X i k - X j k)
      rwa [Finset.sum_pair hij] at h4
    rw [hX0 i, hX0 j, hX i j] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (hw.2.2 i j)
    nlinarith [h3]

end

end B0118
