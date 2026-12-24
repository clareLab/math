module

public import B0104.Projection
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0104

open Finset Module
open scoped Classical

theorem exists_pivot {I J : Type*} [Fintype J] [DecidableEq J]
    (V : Submodule ℝ (EuclideanSpace ℝ J)) (hV : V ≠ ⊥) (x : I → EuclideanSpace ℝ J)
    (S : Finset I) :
    ∃ j, 0 < leverage V j ∧
      ∑ i ∈ S.filter (fun i => x i j = 0),
          ‖x i - (V ⊓ coordinateHyperplane j).starProjection (x i)‖ ^ 2 ≤
        ∑ i ∈ S, ‖x i - V.starProjection (x i)‖ ^ 2 := by
  set r : J → I → ℝ := fun j i =>
    ‖x i - (V ⊓ coordinateHyperplane j).starProjection (x i)‖ ^ 2 with hr
  set b : ℝ := ∑ i ∈ S, ‖x i - V.starProjection (x i)‖ ^ 2 with hb
  have hsum : ∑ j, leverage V j * ∑ i ∈ S.filter (fun i => x i j = 0), r j i ≤
      ∑ j, leverage V j * b := by
    have h1 : ∑ j, leverage V j * ∑ i ∈ S.filter (fun i => x i j = 0), r j i =
        ∑ i ∈ S, ∑ j ∈ univ.filter (fun j => x i j = 0), leverage V j * r j i := by
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_comm
    have h2 : ∑ j, leverage V j * b =
        ∑ i ∈ S, ∑ j, leverage V j * ‖x i - V.starProjection (x i)‖ ^ 2 := by
      rw [hb]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1, h2]
    exact Finset.sum_le_sum fun i _ => sum_leverage_mul_le V (x i)
  by_contra hcon
  push Not at hcon
  obtain ⟨j₀, hj₀⟩ := exists_leverage_pos V hV
  have hlt : ∑ j, leverage V j * b <
      ∑ j, leverage V j * ∑ i ∈ S.filter (fun i => x i j = 0), r j i := by
    apply Finset.sum_lt_sum
    · intro j _
      rcases (leverage_nonneg V j).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hcon j h).le h.le
    · exact ⟨j₀, mem_univ _, mul_lt_mul_of_pos_left (hcon j₀ hj₀) hj₀⟩
  exact absurd hsum (not_le.mpr hlt)

theorem exists_uncovered_le {I J : Type*} [Fintype J] [DecidableEq J]
    (x : I → EuclideanSpace ℝ J) :
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ J)) (S : Finset I), ∃ B : Finset J,
      B.card ≤ finrank ℝ V ∧
        ∑ i ∈ S.filter (fun i => ∀ j ∈ B, x i j = 0), ‖x i‖ ^ 2 ≤
          ∑ i ∈ S, ‖x i - V.starProjection (x i)‖ ^ 2 := by
  intro V
  induction hn : finrank ℝ V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  intro S
  by_cases hV : V = ⊥
  · subst hV
    refine ⟨∅, by simp, ?_⟩
    simp [Submodule.starProjection_bot]
  obtain ⟨j, hj, hle⟩ := exists_pivot V hV x S
  have hlt := finrank_inf_lt V hj
  obtain ⟨B, hB, hsum⟩ :=
    ih _ (by rw [← hn]; exact hlt) (V ⊓ coordinateHyperplane j) rfl
      (S.filter (fun i => x i j = 0))
  refine ⟨insert j B, ?_, ?_⟩
  · have := card_insert_le j B
    omega
  · have hf : S.filter (fun i => ∀ k ∈ insert j B, x i k = 0) =
        (S.filter (fun i => x i j = 0)).filter (fun i => ∀ k ∈ B, x i k = 0) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun i _ => by simp
    rw [hf]
    exact hsum.trans hle

theorem norm_toLp_sq {J : Type*} [Fintype J] (v : J → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ J)‖ ^ 2 = ∑ j, v j ^ 2 := by
  rw [norm_sq_eq_sum]

theorem uncoveredMassBound {I J : Type*} [Fintype I] [Fintype J] (W M : Matrix I J ℝ) :
    ∃ B : Finset J, B.card ≤ M.rank ∧
      ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, W i j = 0), ∑ j, W i j ^ 2 ≤
        ∑ i, ∑ j, (W i j - M i j) ^ 2 := by
  classical
  set V : Submodule ℝ (EuclideanSpace ℝ J) := (Submodule.span ℝ (Set.range M.row)).map
    ((WithLp.linearEquiv 2 ℝ (J → ℝ)).symm : (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ J) with hVdef
  have hV : finrank ℝ V = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row, hVdef]
    exact LinearEquiv.finrank_map_eq _ _
  have hmem : ∀ i, (WithLp.toLp 2 (M i) : EuclideanSpace ℝ J) ∈ V := fun i =>
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨B, hB, hsum⟩ :=
    exists_uncovered_le (fun i => (WithLp.toLp 2 (W i) : EuclideanSpace ℝ J)) V univ
  refine ⟨B, hV ▸ hB, ?_⟩
  calc ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, W i j = 0), ∑ j, W i j ^ 2
      = ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, (WithLp.toLp 2 (W i) : EuclideanSpace ℝ J) j = 0),
          ‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ J)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => (norm_toLp_sq (W i)).symm
    _ ≤ ∑ i, ‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ J) -
          V.starProjection (WithLp.toLp 2 (W i))‖ ^ 2 := hsum
    _ ≤ ∑ i, ‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ J) - WithLp.toLp 2 (M i)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => norm_sub_starProjection_sq_le V _ (hmem i)
    _ = ∑ i, ∑ j, (W i j - M i j) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [← WithLp.toLp_sub, norm_toLp_sq]; rfl

theorem projectedMassBound {I J : Type*} [Fintype I] [Fintype J] (W : Matrix I J ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ J)) :
    ∃ B : Finset J, B.card ≤ finrank ℝ V ∧
      ∑ i, ‖V.starProjection (WithLp.toLp 2 (W i))‖ ^ 2 ≤
        ∑ i ∈ univ.filter (fun i => ∃ j ∈ B, W i j ≠ 0), ∑ j, W i j ^ 2 := by
  classical
  obtain ⟨B, hB, hsum⟩ :=
    exists_uncovered_le (fun i => (WithLp.toLp 2 (W i) : EuclideanSpace ℝ J)) V univ
  refine ⟨B, hB, ?_⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not univ
    (fun i => ∀ j ∈ B, W i j = 0) (fun i => ∑ j, W i j ^ 2)
  have hnot : univ.filter (fun i => ¬ ∀ j ∈ B, W i j = 0) =
      univ.filter (fun i => ∃ j ∈ B, W i j ≠ 0) :=
    Finset.filter_congr fun i _ => by simp
  rw [hnot] at hsplit
  have htot : ∑ i, ∑ j, W i j ^ 2 =
      ∑ i, ‖V.starProjection (WithLp.toLp 2 (W i))‖ ^ 2 +
        ∑ i, ‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ J) -
          V.starProjection (WithLp.toLp 2 (W i))‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← norm_sq_eq_add, norm_toLp_sq]
  have h1 : ∑ i ∈ univ.filter (fun i => ∀ j ∈ B, W i j = 0), ∑ j, W i j ^ 2 ≤
      ∑ i, ‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ J) -
        V.starProjection (WithLp.toLp 2 (W i))‖ ^ 2 :=
    le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => (norm_toLp_sq (W i)).symm)) hsum
  linarith

end B0104
