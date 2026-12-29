module

public import B0179.Machine.System
public import B0179.Transport.Layer

@[expose] public noncomputable section

namespace B0179

open B0177

open PPFormula Matrix RingExpr

universe u

namespace SylvesterRank

open B0177.SylvesterRank

variable {R : Type u} [Ring R] (r : SylvesterRank R) {n : ℕ}

theorem rank_sub_comm (A B : RM R n n) : r.rank (A - B) = r.rank (B - A) := by
  rw [← r.rank_neg, neg_sub]

theorem rank_sub_le_add (A B C : RM R n n) :
    r.rank (A - C) ≤ r.rank (A - B) + r.rank (B - C) := by
  have h := r.rank_add_le (A - B) (B - C)
  rwa [sub_add_sub_cancel] at h

theorem rank_mul_sub_le (A B C : RM R n n) : r.rank (A * B - A * C) ≤ r.rank (B - C) := by
  rw [← Matrix.mul_sub]
  exact r.rank_mul_le_right _ _

theorem rank_sub_mul_le (A B C : RM R n n) : r.rank (B * A - C * A) ≤ r.rank (B - C) := by
  rw [← Matrix.sub_mul]
  exact r.rank_mul_le_left _ _

end SylvesterRank

namespace Machine

variable (M : Machine) {R : Type u} [Ring R] (r : SylvesterRank R) {n : ℕ}
  (v : Letter M.states M.counters → RM R n n)

def residual (e : Equation M.states M.counters) : ℝ :=
  r.rank (eval v (M.system e).2 - eval v (M.system e).1)

def defect : ℝ := ∑ j, r.rank (eval v (M.equations j).2 - eval v (M.equations j).1)

theorem residual_le_defect (e : Equation M.states M.counters) :
    M.residual r v e ≤ M.defect r v := by
  unfold residual defect equations
  have h := Finset.single_le_sum
    (f := fun j => r.rank (eval v (M.system ((Fintype.equivFin _).symm j)).2 -
      eval v (M.system ((Fintype.equivFin _).symm j)).1))
    (fun j _ => r.rank_nonneg _) (Finset.mem_univ (Fintype.equivFin _ e))
  simp only [Equiv.symm_apply_apply] at h
  exact h

theorem defect_nonneg : 0 ≤ M.defect r v := Finset.sum_nonneg fun _ _ => r.rank_nonneg _

variable {M r v} {δ : ℝ} (hres : ∀ e, M.residual r v e ≤ δ)

include hres

theorem rank_clockStart_support (l : Fin 4) :
    r.rank ((1 - v .clockZero) * v (.clockStart l)) ≤ δ := by
  have h := hres (.clockStartSupport l)
  simp only [residual, system, eval] at h
  rwa [Matrix.sub_mul, Matrix.one_mul, SylvesterRank.rank_sub_comm r]

theorem dim_ker_generator (h : ℕ) (hh : 0 < h) (hδ : 0 ≤ δ) :
    (ker (v .generator ^ h - 1)).dim r ≤ 4 * 2 ^ h * (4 * h + 9) * δ := by
  have e₁ := hres .clockCover
  have e₂ := hres .clockZeroTest
  have e₃ := hres .clockZeroSub
  have e₄ := hres .clockPositiveSub
  have e₅ := hres .clockStepCover
  have e₆ := hres .clockPositiveTest
  simp only [residual, system, eval, eval_sumFin, eval_sub] at e₁ e₂ e₃ e₄ e₅ e₆
  refine dim_ker_pow_sub_one r (v .generator) (v .clockCounter) (v .clockZero)
    (v .clockPositive) (v .clockRegion) (v .clockTest) (fun l => v (.clockStart l))
    (fun l => v (.clockStartRetraction l)) (fun l => v (.clockStep l))
    (fun l => v (.clockStepRetraction l)) hδ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hh
  · exact e₁
  · intro l
    linarith [rank_clockStart_support hres l]
  · intro l
    have h' := hres (.clockStartCommute l)
    simp only [residual, system, commute, eval] at h'
    rwa [SylvesterRank.rank_sub_comm r]
  · intro l
    have h₁ := rank_clockStart_support hres l
    have h₂ : (v .clockCounter - 1) * v (.clockStart l) =
        (v .clockCounter - 1) * ((1 - v .clockZero) * v (.clockStart l)) +
          (v .clockCounter * v .clockZero - v .clockZero) * v (.clockStart l) := by
      noncomm_ring
    rw [h₂]
    have h₃ := r.rank_add_le ((v .clockCounter - 1) * ((1 - v .clockZero) *
      v (.clockStart l))) ((v .clockCounter * v .clockZero - v .clockZero) * v (.clockStart l))
    have h₄ := r.rank_mul_le_right (v .clockCounter - 1) ((1 - v .clockZero) * v (.clockStart l))
    have h₅ := r.rank_mul_le_left (v .clockCounter * v .clockZero - v .clockZero)
      (v (.clockStart l))
    rw [SylvesterRank.rank_sub_comm r] at e₂
    linarith
  · rwa [SylvesterRank.rank_sub_comm r]
  · rwa [SylvesterRank.rank_sub_comm r]
  · rwa [SylvesterRank.rank_sub_comm r]
  · intro l
    have h' := hres (.clockStepSupport l)
    simp only [residual, system, eval] at h'
    rw [Matrix.sub_mul, Matrix.one_mul, SylvesterRank.rank_sub_comm r]
    linarith
  · intro l
    have h' := hres (.clockStepCommute l)
    simp only [residual, system, commute, eval] at h'
    rwa [SylvesterRank.rank_sub_comm r]
  · intro l
    have h' := hres (.clockStepShift l)
    simp only [residual, system, eval] at h'
    rwa [SylvesterRank.rank_sub_comm r]
  · rwa [SylvesterRank.rank_sub_comm r]

end Machine

end B0179
