module

public import B0207.Ultra.Ultraproduct
public import Mathlib.Analysis.InnerProductSpace.Completion

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

theorem abs_inner_apply_le (x y : lp E ∞) (n : ℕ) : |⟪x n, y n⟫| ≤ ‖x‖ * ‖y‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_apply_le_lpNorm x n) (norm_apply_le_lpNorm y n) (norm_nonneg _)
      (norm_nonneg _))

def UltraSequence.toLp {𝒰 : Ultrafilter ℕ} (x : UltraSequence E 𝒰) : lp E ∞ := x

instance (𝒰 : Ultrafilter ℕ) : Inner ℝ (UltraSequence E 𝒰) where
  inner x y := ultraLimit 𝒰 fun n => ⟪x.toLp n, y.toLp n⟫

theorem inner_ultraSequence {𝒰 : Ultrafilter ℕ} (x y : UltraSequence E 𝒰) :
    ⟪x, y⟫ = ultraLimit 𝒰 fun n => ⟪x.toLp n, y.toLp n⟫ := rfl

instance (𝒰 : Ultrafilter ℕ) : InnerProductSpace ℝ (UltraSequence E 𝒰) where
  norm_sq_eq_re_inner x := by
    rw [RCLike.re_to_real]
    change (ultraLimit 𝒰 fun n => ‖x.toLp n‖) ^ 2 = ultraLimit 𝒰 fun n => ⟪x.toLp n, x.toLp n⟫
    symm
    refine ultraLimit_eq 𝒰 ?_
    have h := (tendsto_ultraLimit 𝒰 (abs_norm_apply_le x.toLp)).pow 2
    refine h.congr fun n => ?_
    rw [real_inner_self_eq_norm_sq]
  conj_inner_symm x y := by
    rw [conj_trivial, inner_ultraSequence, inner_ultraSequence]
    congr 1
    funext n
    rw [real_inner_comm]
  add_left x y z := by
    rw [inner_ultraSequence, inner_ultraSequence, inner_ultraSequence,
      ← ultraLimit_add 𝒰 (abs_inner_apply_le x.toLp z.toLp)
        (abs_inner_apply_le y.toLp z.toLp)]
    congr 1
    funext n
    rw [show (x + y).toLp n = x.toLp n + y.toLp n from rfl,
      inner_add_left]
  smul_left x y r := by
    rw [conj_trivial, inner_ultraSequence, inner_ultraSequence,
      ← ultraLimit_const_mul 𝒰 (abs_inner_apply_le x.toLp y.toLp)]
    congr 1
    funext n
    rw [show (r • x).toLp n = r • x.toLp n from rfl,
      real_inner_smul_left]

theorem inner_ultraClass (𝒰 : Ultrafilter ℕ) (x y : lp E ∞) :
    ⟪ultraClass 𝒰 x, ultraClass 𝒰 y⟫ = ultraLimit 𝒰 fun n => ⟪x n, y n⟫ := rfl

end

end B0207
