module

public import B0172.Propeller.CellBounds
public import B0172.Propeller.FiveCells
public import B0172.Propeller.Gram
public import B0172.Propeller.SmallestCell
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem div_mul_div_le_of_le {X₀ X₁ X₂ Xₗ F : ℝ} (hF : 9 / (8 * π) ≤ F) (hXₗ : 0 ≤ Xₗ)
    (h : (X₂ - Xₗ) * (X₀ + X₁ - 2 * Xₗ) ≤ 99 / π ^ 3 * Xₗ) :
    (X₂ / F - Xₗ / F) * (X₀ / F + X₁ / F - 2 * (Xₗ / F)) ≤ 88 * (Xₗ / F) / π ^ 2 := by
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have e : (X₂ / F - Xₗ / F) * (X₀ / F + X₁ / F - 2 * (Xₗ / F)) =
      (X₂ - Xₗ) * (X₀ + X₁ - 2 * Xₗ) / F ^ 2 := by
    field_simp
  have e' : 88 * (Xₗ / F) / π ^ 2 = 88 * Xₗ * F / π ^ 2 / F ^ 2 := by
    field_simp
  rw [e, e']
  refine div_le_div_of_nonneg_right (h.trans ?_) (by positivity)
  have h98 : 9 ≤ F * (8 * π) := (div_le_iff₀ (by positivity)).1 hF
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h98 (by positivity : 0 ≤ 11 * Xₗ * π ^ 2)
  nlinarith

theorem sum_measureReal_eq_one {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) : ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (A i) = 1 := by
  have h := sum_setIntegral hA (integrable_const (1 : ℝ))
  simpa using h

theorem sum_norm_sq_lt_of_five_le
    (hfive : ∀ B : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)), IsPartition B →
      (∀ i, stdGaussian (EuclideanSpace ℝ (Fin 4)) (B i) ≠ 0) →
      (∀ B' : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)), IsPartition B' →
        ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2) →
      9 / (8 * π) ≤ ∑ m, ‖moment (B m)‖ ^ 2 → ∀ i,
        929 / 1000 * ‖moment (B i)‖ ^ 2 ≤
          (∑ m, ‖moment (B m)‖ ^ 2) * (stdGaussian (EuclideanSpace ℝ (Fin 4))).real (B i))
    (hlin : ∀ d c : ℕ, d + 1 = c → 5 ≤ c → ∀ B : Fin c → Set (EuclideanSpace ℝ (Fin d)),
      IsPartition B → (∀ i, stdGaussian (EuclideanSpace ℝ (Fin d)) (B i) ≠ 0) →
      (∀ B' : Fin c → Set (EuclideanSpace ℝ (Fin d)), IsPartition B' →
        ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2) →
      9 / (8 * π) ≤ ∑ m, ‖moment (B m)‖ ^ 2 → ∀ i,
        415 / 1000 * (‖moment (B i)‖ / √(∑ m, ‖moment (B m)‖ ^ 2)) +
          15 / 100 * (‖moment (B i)‖ / √(∑ m, ‖moment (B m)‖ ^ 2)) ^ 2 ≤
            (stdGaussian (EuclideanSpace ℝ (Fin d))).real (B i))
    (d c : ℕ) (hdc : d + 1 = c) (hc : 5 ≤ c) (B : Fin c → Set (EuclideanSpace ℝ (Fin d)))
    (hB : IsPartition B) (hnn : ∀ i, stdGaussian (EuclideanSpace ℝ (Fin d)) (B i) ≠ 0)
    (hmax : ∀ B' : Fin c → Set (EuclideanSpace ℝ (Fin d)), IsPartition B' →
      ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2) :
    ∑ m, ‖moment (B m)‖ ^ 2 < 9 / (8 * π) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 5 := ⟨c - 5, by omega⟩
  set F := ∑ m, ‖moment (B m)‖ ^ 2 with hFdef
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hlt
  have hsF : 0 < √F := Real.sqrt_pos.2 hF0
  set σ := Tuple.sortDesc (fun i ↦ ‖moment (B i)‖) with hσ
  have hanti : Antitone ((fun i ↦ ‖moment (B i)‖) ∘ σ) := Tuple.antitone_sortDesc _
  set r : Fin (m + 5) → ℝ := fun i ↦ ‖moment (B (σ i))‖ / √F with hr
  set p : Fin (m + 5) → ℝ := fun i ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (B (σ i))
    with hp
  have hr2 : ∀ i, r i ^ 2 = ‖moment (B (σ i))‖ ^ 2 / F := fun i ↦ by
    simp only [hr, div_pow, Real.sq_sqrt hF0.le]
  have hra : Antitone r := fun i j hij ↦ div_le_div_of_nonneg_right (hanti hij) hsF.le
  have hne : ∀ i, moment (B i) ≠ 0 := fun i ↦ moment_ne_zero_of_maximal hB hmax hF0 (hnn i)
  have ht : 0 < r (Fin.last (m + 4)) := div_pos (norm_pos_iff.2 (hne _)) hsF
  have hr₀ : ∀ i, r i ≤ 2 / 3 := fun i ↦ by
    have h1 := sq_norm_moment_le (hB.1 (σ i)) hlt
    have h2 : r i ^ 2 ≤ 4 / 9 := by
      rw [hr2, div_le_iff₀ hF0]
      linarith
    have h3 : 0 ≤ r i := div_nonneg (norm_nonneg _) hsF.le
    nlinarith
  have hsr : ∑ i, r i ^ 2 = 1 := by
    simp_rw [hr2]
    rw [← Finset.sum_div, Equiv.sum_comp σ (fun i ↦ ‖moment (B i)‖ ^ 2), ← hFdef, div_self hF0.ne']
  have hsp : ∑ i, p i = 1 := by
    simp only [hp]
    rw [Equiv.sum_comp σ (fun i ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (B i))]
    exact sum_measureReal_eq_one hB
  have hconv : ∀ (a : ℝ) i, a * ‖moment (B (σ i))‖ ^ 2 ≤ F * p i → a * r i ^ 2 ≤ p i := by
    intro a i h
    rw [hr2, mul_div_assoc', div_le_iff₀ hF0]
    linarith
  have hap : ∀ i, (if m = 0 then 929 / 1000 else 884 / 1000 : ℝ) * r i ^ 2 ≤ p i := by
    intro i
    split_ifs with hm
    · subst hm
      obtain rfl : d = 4 := by omega
      exact hconv _ i (hfive B hB hnn hmax hlt (σ i))
    · exact hconv _ i (mul_sq_norm_moment_le (hB.1 (σ i)) hlt)
  have hbp : ∀ i, 415 / 1000 * r i + 15 / 100 * r i ^ 2 ≤ p i := fun i ↦
    hlin d (m + 5) hdc hc B hB hnn hmax hlt (σ i)
  have hfin : ∀ {i j : Fin (m + 5)}, i.val ≠ j.val → σ i ≠ σ j := fun h e ↦
    h (congrArg Fin.val (σ.injective e))
  have v1 : (1 : Fin (m + 5)).val = 1 := Fin.val_one (m + 3)
  have v2 : (2 : Fin (m + 5)).val = 2 := Fin.val_two (n := m + 2)
  have key := sub_mul_sub_le_of_score_cell hB
    (fun i j hij ↦ inner_moment_neg_of_maximal hB hmax hF0 hij (hnn i) (hnn j))
    (a := σ 0) (b := σ 1) (c := σ 2) (m := σ (Fin.last (m + 4)))
    (hfin (by simp only [Fin.val_zero, v1]; omega)) (hfin (by simp only [Fin.val_zero, v2]; omega))
    (hfin (by simp only [v1, v2]; omega)) (hfin (by simp only [Fin.val_zero, Fin.val_last]; omega))
    (hfin (by simp only [v1, Fin.val_last]; omega)) (hfin (by simp only [v2, Fin.val_last]; omega))
    (hne _) (fun j ↦ ae_inner_le_of_maximal hB hmax _ j)
    (hanti (Fin.zero_le 2)) (hanti (Fin.le_iff_val_le_val.2 (by simp only [v1, v2]; omega)))
    (hanti (Fin.le_last 2))
  have hc' := div_mul_div_le_of_le hlt (sq_nonneg _) key
  rw [← hr2, ← hr2, ← hr2, ← hr2] at hc'
  exact false_of_antitone_cell_bounds rfl hra ht hr₀ hsr hsp hap hbp hc'

end B0172
