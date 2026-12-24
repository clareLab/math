module

public import B0104.Selection

@[expose] public section

namespace B0104

open Finset
open scoped Classical

theorem exists_rescaling {J : Type*} [Fintype J] (x : J → ℝ) (Q : J → Prop) (w : ℝ)
    (hw : 0 ≤ w) :
    ∃ (y : J → ℝ) (α : ℝ), (∀ j, ¬ Q j → y j = 0) ∧ ∑ j, y j ^ 2 ≤ w * ∑ j, x j ^ 2 ∧
      w * ∑ j, (if Q j then x j ^ 2 else 0) + ∑ j, (y j - α * x j) ^ 2 ≤ ∑ j, y j ^ 2 := by
  set G := ∑ j, (if Q j then x j ^ 2 else 0) with hG
  set L := ∑ j, x j ^ 2 with hL
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hGL : G ≤ L := Finset.sum_le_sum fun j _ => by split_ifs <;> simp [sq_nonneg]
  rcases hG0.eq_or_lt with hG0 | hGpos
  · refine ⟨fun _ => 0, 0, fun _ _ => rfl, ?_, ?_⟩
    · have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => sq_nonneg _
      calc ∑ j : J, ((fun _ => (0 : ℝ)) j) ^ 2 = 0 := by simp
        _ ≤ w * L := mul_nonneg hw hL0
    · rw [← hG0]
      simp
  have hLpos : 0 < L := hGpos.trans_le hGL
  set c := Real.sqrt (w * L / G) with hc
  have hc2 : c ^ 2 * G = w * L := by
    rw [hc, Real.sq_sqrt (div_nonneg (mul_nonneg hw hLpos.le) hGpos.le)]
    rw [div_mul_cancel₀ _ hGpos.ne']
  set α := c * G / L with hα
  refine ⟨fun j => if Q j then c * x j else 0, α, fun j hj => ite_eq_right hj, ?_, ?_⟩
  · beta_reduce
    have hm : ∑ j, (if Q j then c * x j else 0) ^ 2 = c ^ 2 * G := by
      rw [hG, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hm, hc2]
  · beta_reduce
    have hm : ∑ j, (if Q j then c * x j else 0) ^ 2 = c ^ 2 * G := by
      rw [hG, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have he : ∑ j, ((if Q j then c * x j else 0) - α * x j) ^ 2 =
        ((c - α) ^ 2 - α ^ 2) * G + α ^ 2 * L := by
      rw [hG, hL, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hm, he]
    have hαL : α * L = c * G := by
      rw [hα]
      rw [div_mul_cancel₀ _ hLpos.ne']
    have h3 : α * c * G = w * G := by
      have : α * c * G * L = w * L * G := by
        rw [show α * c * G * L = c * G * (α * L) by ring, hαL, ← hc2]
        ring
      have := mul_right_cancel₀ hLpos.ne' (this.trans (by ring : w * L * G = w * G * L))
      exact this
    apply le_of_eq
    linear_combination α * hαL - h3

theorem exists_weighted_cover {I J : Type*} [Fintype I] [Fintype J] (N : Matrix I J ℝ)
    (Q : I → J → Prop) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ B : Finset J, B.card ≤ N.rank ∧
      ∑ i, w i * ∑ j, (if Q i j then N i j ^ 2 else 0) ≤
        ∑ i, if (∃ j ∈ B, Q i j) then w i * ∑ j, N i j ^ 2 else 0 := by
  choose y α hy0 hmass hkey using fun i => exists_rescaling (N i) (Q i) (w i) (hw i)
  obtain ⟨B, hB, hsum⟩ := uncoveredMassBound (y : Matrix I J ℝ) (Matrix.diagonal α * N)
  refine ⟨B, hB.trans (Matrix.rank_mul_le_right _ _), ?_⟩
  rw [Finset.sum_filter] at hsum
  simp only [Matrix.diagonal_mul] at hsum
  have hper : ∀ i, ∑ j, y i j ^ 2 ≤
      (if ∃ j ∈ B, Q i j then w i * ∑ j, N i j ^ 2 else 0) +
        (if ∀ j ∈ B, y i j = 0 then ∑ j, y i j ^ 2 else 0) := by
    intro i
    by_cases hh : ∃ j ∈ B, Q i j
    · rw [ite_eq_left hh]
      have : 0 ≤ (if ∀ j ∈ B, y i j = 0 then ∑ j, y i j ^ 2 else 0) := by
        split_ifs
        · exact Finset.sum_nonneg fun j _ => sq_nonneg _
        · exact le_refl _
      linarith [hmass i]
    · have hU : ∀ j ∈ B, y i j = 0 := fun j hj => hy0 i j fun hq => hh ⟨j, hj, hq⟩
      rw [ite_eq_right hh, ite_eq_left hU, zero_add]
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ univ) => hper i
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ univ) => hkey i
  rw [Finset.sum_add_distrib] at h1 h2
  linarith

theorem exists_comparison {J : Type*} [Fintype J] (x y : J → ℝ) (Q : J → Prop)
    (hx : ∀ j, ¬ Q j → x j = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t * ∑ j, y j ^ 2 ≤ ∑ j, x j ^ 2 ∧
      ∑ j, x j ^ 2 ≤ t * ∑ j, (if Q j then y j ^ 2 else 0) + ∑ j, (x j - y j) ^ 2 := by
  set X := ∑ j, x j ^ 2 with hXdef
  set Y := ∑ j, y j ^ 2 with hYdef
  set P := ∑ j, (if Q j then y j ^ 2 else 0) with hPdef
  set E := ∑ j, (x j - y j) ^ 2 with hEdef
  have hX : 0 ≤ X := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hP : 0 ≤ P := Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hE : 0 ≤ E := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases hY.eq_or_lt with hY0 | hYpos
  · have hy : ∀ j, y j = 0 := by
      intro j
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (y j)).mp hY0.symm j
        (mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.mp h
    refine ⟨0, le_refl _, by rw [zero_mul]; exact hX, ?_⟩
    rw [zero_mul, zero_add, hEdef, hXdef]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [hy j, sub_zero])
  set t := X / Y with ht
  have htY : t * Y = X := div_mul_cancel₀ _ hYpos.ne'
  have ht0 : 0 ≤ t := div_nonneg hX hYpos.le
  refine ⟨t, ht0, htY.le, ?_⟩
  have hper : ∀ j, t * x j ^ 2 + t * y j ^ 2 ≤
      t ^ 2 * (if Q j then y j ^ 2 else 0) + t * (x j - y j) ^ 2 + x j ^ 2 := by
    intro j
    by_cases hq : Q j
    · rw [ite_eq_left hq]
      nlinarith [sq_nonneg (x j - t * y j)]
    · rw [ite_eq_right hq, hx j hq]
      exact le_of_eq (by ring)
  have hsum : t * X + t * Y ≤ t ^ 2 * P + t * E + X := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ univ) => hper j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  rcases hX.eq_or_lt with hX0 | hXpos
  · rw [← hX0]
    exact add_nonneg (mul_nonneg ht0 hP) hE
  have htpos : 0 < t := div_pos hXpos hYpos
  have key : t * X ≤ t * (t * P + E) := by nlinarith
  exact le_of_mul_le_mul_left key htpos

end B0104
