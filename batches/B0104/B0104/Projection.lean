module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0104

open Finset Module

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def basisVector (j : J) : EuclideanSpace ℝ J := EuclideanSpace.single j 1

noncomputable def leverage (V : Submodule ℝ (EuclideanSpace ℝ J)) (j : J) : ℝ :=
  ‖V.starProjection (basisVector j)‖ ^ 2

noncomputable def coordinateHyperplane (j : J) : Submodule ℝ (EuclideanSpace ℝ J) :=
  (ℝ ∙ basisVector j)ᗮ

theorem inner_basisVector (j : J) (y : EuclideanSpace ℝ J) :
    inner ℝ (basisVector j) y = y j := by
  simp [basisVector, EuclideanSpace.inner_single_left]

theorem mem_coordinateHyperplane {j : J} {y : EuclideanSpace ℝ J} :
    y ∈ coordinateHyperplane j ↔ y j = 0 := by
  rw [coordinateHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_right,
    inner_basisVector]

omit [DecidableEq J] in
theorem norm_sq_eq_sum (x : EuclideanSpace ℝ J) : ‖x‖ ^ 2 = ∑ j, x j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

omit [DecidableEq J] in
theorem real_inner_eq_sum (x y : EuclideanSpace ℝ J) : inner ℝ x y = ∑ j, x j * y j := by
  simp [PiLp.inner_apply, mul_comm]

variable (V : Submodule ℝ (EuclideanSpace ℝ J))

theorem leverage_nonneg (j : J) : 0 ≤ leverage V j := by
  unfold leverage
  positivity

theorem inner_starProjection_basisVector {y : EuclideanSpace ℝ J} (hy : y ∈ V) (j : J) :
    inner ℝ (V.starProjection (basisVector j)) y = y j := by
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hy,
    inner_basisVector]

theorem starProjection_basisVector_apply (j : J) :
    V.starProjection (basisVector j) j = leverage V j := by
  rw [← inner_starProjection_basisVector V (V.starProjection_apply_mem _) j, leverage,
    real_inner_self_eq_norm_sq]

theorem sq_apply_le {y : EuclideanSpace ℝ J} (hy : y ∈ V) (j : J) :
    y j ^ 2 ≤ leverage V j * ‖y‖ ^ 2 := by
  rw [← inner_starProjection_basisVector V hy j, leverage, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem finrank_inf_lt {j : J} (h : 0 < leverage V j) :
    finrank ℝ ↥(V ⊓ coordinateHyperplane j) < finrank ℝ V := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left fun heq => ?_
  have hmem : V.starProjection (basisVector j) ∈ V ⊓ coordinateHyperplane j := by
    rw [heq]
    exact V.starProjection_apply_mem _
  have h0 := mem_coordinateHyperplane.mp (Submodule.mem_inf.mp hmem).2
  rw [starProjection_basisVector_apply] at h0
  exact h.ne' h0

theorem exists_leverage_pos (hV : V ≠ ⊥) : ∃ j, 0 < leverage V j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  apply hy0
  ext j
  have h1 := sq_apply_le V hy j
  have h2 : leverage V j * ‖y‖ ^ 2 ≤ 0 := by nlinarith [hcon j, sq_nonneg ‖y‖]
  have h3 : y j ^ 2 = 0 := le_antisymm (h1.trans h2) (sq_nonneg _)
  simpa using h3

omit [DecidableEq J] in
theorem norm_sub_starProjection_sq_le (x : EuclideanSpace ℝ J) {y : EuclideanSpace ℝ J}
    (hy : y ∈ V) : ‖x - V.starProjection x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have h0 : inner ℝ (x - V.starProjection x) (V.starProjection x - y) = 0 :=
    V.starProjection_inner_eq_zero x _ (V.sub_mem (V.starProjection_apply_mem x) hy)
  have h1 : x - y = (x - V.starProjection x) + (V.starProjection x - y) := by abel
  rw [h1, norm_add_sq_real, h0]
  nlinarith [sq_nonneg ‖V.starProjection x - y‖]

omit [DecidableEq J] in
theorem norm_sq_eq_add (x : EuclideanSpace ℝ J) :
    ‖x‖ ^ 2 = ‖V.starProjection x‖ ^ 2 + ‖x - V.starProjection x‖ ^ 2 := by
  have h0 : inner ℝ (V.starProjection x) (x - V.starProjection x) = 0 := by
    rw [real_inner_comm]
    exact V.starProjection_inner_eq_zero x _ (V.starProjection_apply_mem x)
  have h1 : x = V.starProjection x + (x - V.starProjection x) := by abel
  conv_lhs => rw [h1]
  rw [norm_add_sq_real, h0]
  ring

theorem leverage_mul_le (x : EuclideanSpace ℝ J) (j : J) :
    leverage V j * ‖x - (V ⊓ coordinateHyperplane j).starProjection x‖ ^ 2 ≤
      leverage V j * ‖x - V.starProjection x‖ ^ 2 + V.starProjection x j ^ 2 := by
  rcases (leverage_nonneg V j).eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul, zero_add]
    exact sq_nonneg _
  set ℓ := leverage V j
  set u := V.starProjection x
  set a := V.starProjection (basisVector j)
  have haV : a ∈ V := V.starProjection_apply_mem _
  have huV : u ∈ V := V.starProjection_apply_mem _
  have hy : u - (u j / ℓ) • a ∈ V ⊓ coordinateHyperplane j := by
    refine Submodule.mem_inf.mpr ⟨V.sub_mem huV (V.smul_mem _ haV), ?_⟩
    rw [mem_coordinateHyperplane]
    have ha : a j = ℓ := starProjection_basisVector_apply V j
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ha, div_mul_cancel₀ _ h.ne', sub_self]
  have hle := norm_sub_starProjection_sq_le (V ⊓ coordinateHyperplane j) x hy
  have horth : inner ℝ (x - u) a = 0 := V.starProjection_inner_eq_zero x a haV
  have heq : x - (u - (u j / ℓ) • a) = (x - u) + (u j / ℓ) • a := by abel
  rw [heq, norm_add_sq_real, real_inner_smul_right, horth, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at hle
  have hℓ : ‖a‖ ^ 2 = ℓ := rfl
  rw [hℓ] at hle
  have hc : ℓ * ((u j / ℓ) ^ 2 * ℓ) = u j ^ 2 := by
    rw [div_pow]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hle h.le]

theorem norm_starProjection_sq_le_sum (x : EuclideanSpace ℝ J) :
    ‖V.starProjection x‖ ^ 2 ≤ ∑ j ∈ univ.filter (fun j => ¬ x j = 0),
      (leverage V j * ‖x - V.starProjection x‖ ^ 2 + V.starProjection x j ^ 2) := by
  set u := V.starProjection x
  set e := ‖x - u‖ ^ 2
  set T := univ.filter (fun j => ¬ x j = 0)
  have huV : u ∈ V := V.starProjection_apply_mem _
  have ha : inner ℝ x u = ‖u‖ ^ 2 := by
    have h0 : inner ℝ (x - u) u = 0 := V.starProjection_inner_eq_zero x u huV
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h0
    linarith
  have hb : inner ℝ x u = ∑ j ∈ T, x j * u j := by
    rw [real_inner_eq_sum]
    refine (Finset.sum_filter_of_ne fun j _ hj => ?_).symm
    intro hx
    exact hj (by rw [hx, zero_mul])
  have hb' : ∑ j ∈ T, x j ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    refine Finset.sum_filter_of_ne fun j _ hj => ?_
    intro hx
    exact hj (by rw [hx]; ring)
  have hc : ‖x‖ ^ 2 = ‖u‖ ^ 2 + e := norm_sq_eq_add V x
  have hd : ∑ j ∈ T, u j ^ 2 ≤ (∑ j ∈ T, leverage V j) * ‖u‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => sq_apply_le V huV j
  have he : 0 ≤ e := by positivity
  have hl : 0 ≤ ∑ j ∈ T, leverage V j := Finset.sum_nonneg fun j _ => leverage_nonneg V j
  have hcs : (∑ j ∈ T, x j * u j) ^ 2 ≤ (∑ j ∈ T, x j ^ 2) * ∑ j ∈ T, u j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq T _ _
  rw [← hb, ha, hb', hc] at hcs
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  set U := ‖u‖ ^ 2
  set s := ∑ j ∈ T, u j ^ 2
  set l := ∑ j ∈ T, leverage V j
  have hs : 0 ≤ s := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases (show 0 ≤ U by positivity).eq_or_lt with hU | hU
  · rw [← hU]
    exact add_nonneg (mul_nonneg hl he) hs
  have key : U * U ≤ U * (l * e + s) := by nlinarith [mul_le_mul_of_nonneg_left hd he]
  exact le_of_mul_le_mul_left key hU

theorem sum_leverage_mul_le (x : EuclideanSpace ℝ J) :
    ∑ j ∈ univ.filter (fun j => x j = 0),
        leverage V j * ‖x - (V ⊓ coordinateHyperplane j).starProjection x‖ ^ 2 ≤
      ∑ j, leverage V j * ‖x - V.starProjection x‖ ^ 2 := by
  set c : J → ℝ := fun j => leverage V j * ‖x - V.starProjection x‖ ^ 2 +
    V.starProjection x j ^ 2
  have h1 : ∑ j ∈ univ.filter (fun j => x j = 0),
      leverage V j * ‖x - (V ⊓ coordinateHyperplane j).starProjection x‖ ^ 2 ≤
        ∑ j ∈ univ.filter (fun j => x j = 0), c j :=
    Finset.sum_le_sum fun j _ => leverage_mul_le V x j
  have h2 := Finset.sum_filter_add_sum_filter_not univ (fun j => x j = 0) c
  have h3 : ∑ j, c j = ∑ j, leverage V j * ‖x - V.starProjection x‖ ^ 2 +
      ‖V.starProjection x‖ ^ 2 := by
    simp only [c]
    rw [Finset.sum_add_distrib, norm_sq_eq_sum (V.starProjection x)]
  have h4 := norm_starProjection_sq_le_sum V x
  linarith

end B0104
