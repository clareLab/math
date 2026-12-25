module

public import B0039.Statements.Main
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace B0039

open Topology Filter

noncomputable section

section Mid

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [IsHadamard X]

def mid (x y : X) : X := Classical.choose (IsHadamard.midpoint_cn x y)

theorem dist_left_mid (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (Classical.choose_spec (IsHadamard.midpoint_cn x y)).1

theorem dist_mid_right (x y : X) : dist (mid x y) y = dist x y / 2 :=
  (Classical.choose_spec (IsHadamard.midpoint_cn x y)).2.1

theorem cn (x y z : X) :
    dist z (mid x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 :=
  (Classical.choose_spec (IsHadamard.midpoint_cn x y)).2.2 z

theorem dist_mid_left (x y : X) : dist (mid x y) x = dist x y / 2 := by
  rw [dist_comm, dist_left_mid]

theorem dist_right_mid (x y : X) : dist y (mid x y) = dist x y / 2 := by
  rw [dist_comm, dist_mid_right]

theorem eq_mid {x y m : X} (h₁ : dist x m = dist x y / 2) (h₂ : dist m y = dist x y / 2) :
    m = mid x y := by
  have h := cn x y m
  rw [dist_comm m x, h₁, h₂] at h
  have e : (dist x y / 2) ^ 2 / 2 + (dist x y / 2) ^ 2 / 2 - dist x y ^ 2 / 4 = 0 := by ring
  have h0 : dist m (mid x y) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

theorem mid_comm (x y : X) : mid y x = mid x y :=
  eq_mid (by rw [dist_right_mid, dist_comm]) (by rw [dist_mid_left, dist_comm])

theorem dist_mid_mid_right (p q q' : X) : dist (mid p q) (mid p q') ≤ dist q q' / 2 := by
  have h1 := cn p q (mid p q')
  have h2 := cn p q' q
  rw [dist_mid_left, dist_comm (mid p q') (mid p q), dist_comm (mid p q') q] at h1
  rw [dist_comm q p] at h2
  have h3 : dist (mid p q) (mid p q') ^ 2 ≤ (dist q q' / 2) ^ 2 := by nlinarith
  exact (sq_le_sq₀ dist_nonneg (by positivity)).1 h3

theorem dist_mid_mid_le (p q p' q' : X) :
    dist (mid p q) (mid p' q') ≤ dist p p' / 2 + dist q q' / 2 := by
  have h1 := dist_mid_mid_right p q q'
  have h2 := dist_mid_mid_right q' p p'
  rw [mid_comm p q', mid_comm p' q'] at h2
  linarith [dist_triangle (mid p q) (mid p q') (mid p' q')]

theorem lipschitz_mid : LipschitzWith 1 (fun p : X × X => mid p.1 p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have h := dist_mid_mid_le p.1 p.2 q.1 q.2
  have h1 : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  simp only [NNReal.coe_one, one_mul]
  linarith

theorem continuous_mid : Continuous (fun p : X × X => mid p.1 p.2) :=
  lipschitz_mid.continuous

variable {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [IsHadamard Y]

theorem map_mid_of_isometry {f : X → Y} (hf : Isometry f) (x y : X) :
    f (mid x y) = mid (f x) (f y) :=
  eq_mid (by rw [hf.dist_eq, hf.dist_eq, dist_left_mid])
    (by rw [hf.dist_eq, hf.dist_eq, dist_mid_right])

end Mid

section Convex

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [IsHadamard X]

def MidConvex (C : Set X) : Prop := ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → mid x y ∈ C

theorem isHadamard_subtype {C : Set X} [CompleteSpace C] (hC : MidConvex C) : IsHadamard C where
  midpoint_cn x y := ⟨⟨mid x.1 y.1, hC x.2 y.2⟩, dist_left_mid x.1 y.1, dist_mid_right x.1 y.1,
    fun z => cn x.1 y.1 z.1⟩

end Convex

def subspace {X : Type} [MetricSpace X] [CompleteSpace X] [IsHadamard X] (C : Set X)
    (hc : IsClosed C) (hC : MidConvex C) : HadamardSpace where
  carrier := C
  metric := inferInstance
  complete := hc.isComplete.completeSpace_coe
  hadamard := @isHadamard_subtype X _ _ _ C hc.isComplete.completeSpace_coe hC

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem inner_cn (x y z : E) :
    ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 = ‖z - x‖ ^ 2 / 2 + ‖z - y‖ ^ 2 / 2 - ‖x - y‖ ^ 2 / 4 := by
  have e1 : z - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • ((z - x) + (z - y)) := by module
  have e2 : x - y = (z - y) - (z - x) := by abel
  have h : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [e1, e2, norm_smul, mul_pow, h, norm_add_sq_real (z - x) (z - y),
    norm_sub_sq_real (z - y) (z - x), real_inner_comm (z - x) (z - y)]
  ring

instance isHadamard_inner : IsHadamard E where
  midpoint_cn x y := by
    refine ⟨(1 / 2 : ℝ) • (x + y), ?_, ?_, fun z => ?_⟩
    · have h : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      have e : x - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (x - y) := by module
      rw [dist_eq_norm, dist_eq_norm, e, norm_smul, h]
      ring
    · have h : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
      have e : (1 / 2 : ℝ) • (x + y) - y = (1 / 2 : ℝ) • (x - y) := by module
      rw [dist_eq_norm, dist_eq_norm, e, norm_smul, h]
      ring
    · rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, inner_cn]

end Inner

end

end B0039
