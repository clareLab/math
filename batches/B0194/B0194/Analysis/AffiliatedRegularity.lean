module

public import B0194.Analysis.AffiliatedInvolution

@[expose] public noncomputable section

namespace B0194.GroupVonNeumannAlgebra

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {ι G : Type*} [Group G]

def kernelProjection (A : Algebra ι G) : Algebra ι G :=
  have : CompleteSpace A.val.ker := A.val.isClosed_ker.completeSpace_coe
  ⟨A.val.ker.starProjection, starProjection_commutes _ (commutes A).invariant_ker⟩

theorem mul_kernelProjection (A : Algebra ι G) : A * kernelProjection A = 0 := by
  have : CompleteSpace A.val.ker := A.val.isClosed_ker.completeSpace_coe
  exact Subtype.ext (ContinuousLinearMap.ext fun x => A.val.ker.starProjection_apply_mem x)

theorem kernelProjection_mul (A : Algebra ι G) :
    kernelProjection A * kernelProjection A = kernelProjection A := by
  have : CompleteSpace A.val.ker := A.val.isClosed_ker.completeSpace_coe
  exact Subtype.ext (ContinuousLinearMap.ext fun x =>
    Submodule.starProjection_eq_self_iff.mpr (A.val.ker.starProjection_apply_mem x))

theorem ker_gram_add_projection (A : Algebra ι G) :
    (adj A * A + kernelProjection A).val.ker = ⊥ := by
  have : CompleteSpace A.val.ker := A.val.isClosed_ker.completeSpace_coe
  apply bot_unique
  intro x hx
  change (A.val†) (A.val x) + A.val.ker.starProjection x = 0 at hx
  have he : ‖A.val x‖ ^ 2 + ‖A.val.ker.starProjection x‖ ^ 2 = 0 := by
    have hh := congrArg (fun y => RCLike.re ⟪y, x⟫_ℂ) hx
    rw [inner_add_left, map_add, re_inner_gram, Submodule.inner_starProjection_left_eq_right,
      re_inner_starProjection_right, inner_zero_left, map_zero] at hh
    exact hh
  have ha : x ∈ A.val.ker := by
    change A.val x = 0
    rw [← norm_eq_zero]
    nlinarith [sq_nonneg ‖A.val.ker.starProjection x‖]
  rw [Submodule.starProjection_eq_self_iff.mpr ha] at he
  rw [Submodule.mem_bot, ← norm_eq_zero]
  nlinarith [sq_nonneg ‖A.val x‖]

variable [Fintype ι]

theorem exists_inner_inverse_inclusion (A : Algebra ι G) :
    ∃ B : Affiliated ι G, inclusion A * B * inclusion A = inclusion A := by
  let P := kernelProjection A
  let T := adj A * A + P
  obtain ⟨V, _, hv⟩ := isUnit_iff_exists.mp (isUnit_inclusion T (ker_gram_add_projection A))
  have he : T * (1 - P) = adj A * A := by
    have h : A * P = 0 := mul_kernelProjection A
    have hp : P * P = P := kernelProjection_mul A
    unfold T
    rw [mul_sub, mul_one, add_mul, mul_assoc, h, mul_zero,
      hp, zero_add, add_sub_cancel_right]
  refine ⟨V * inclusion (adj A), ?_⟩
  rw [mul_assoc, mul_assoc, ← map_mul, ← he, map_mul, ← mul_assoc V, hv, one_mul,
    ← map_mul, mul_sub, mul_one, show A * P = 0 from mul_kernelProjection A, sub_zero]

theorem exists_inner_inverse (x : Affiliated ι G) :
    ∃ y : Affiliated ι G, x * y * x = x := by
  obtain ⟨S, A, hs, he⟩ := exists_denominator x
  obtain ⟨B, hb⟩ := exists_inner_inverse_inclusion A
  refine ⟨B * inclusion S, (isUnit_inclusion S hs).mul_left_cancel ?_⟩
  rw [← mul_assoc, ← mul_assoc, he, ← mul_assoc, mul_assoc _ (inclusion S), he, hb]

end B0194.GroupVonNeumannAlgebra
