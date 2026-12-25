module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0120

open Module Matrix

variable {K : Type*} [Field K] {b : ℕ}

theorem rank_add_finrank_ker (M : Matrix (Fin b) (Fin b) K) :
    M.rank + finrank K ↥(LinearMap.ker M.mulVecLin) = b := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h
  exact h

theorem two_mul_le_rank_add (Δ : Matrix (Fin b) (Fin b) K) (h2 : (2 : K) ≠ 0) :
    2 * b ≤ Δ.rank + (Δ + (2 : K) • 1).rank + (Δ - (2 : K) • 1).rank := by
  have r0 := rank_add_finrank_ker Δ
  have rp := rank_add_finrank_ker (Δ + (2 : K) • 1)
  have rm := rank_add_finrank_ker (Δ - (2 : K) • 1)
  set K₀ := LinearMap.ker Δ.mulVecLin
  set Kp := LinearMap.ker (Δ + (2 : K) • 1).mulVecLin
  set Km := LinearMap.ker (Δ - (2 : K) • 1).mulVecLin
  have memp : ∀ v, v ∈ Kp ↔ Δ *ᵥ v = -((2 : K) • v) := fun v => by
    simp only [Kp, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    exact eq_neg_iff_add_eq_zero.symm
  have memm : ∀ v, v ∈ Km ↔ Δ *ᵥ v = (2 : K) • v := fun v => by
    simp only [Km, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    exact sub_eq_zero
  have mem0 : ∀ v, v ∈ K₀ ↔ Δ *ᵥ v = 0 := fun v => by
    simp [K₀]
  have d1 : Kp ⊓ Km = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have hp := (memp v).1 hv.1
    have hm := (memm v).1 hv.2
    have h4 : ((2 : K) + 2) • v = 0 := by
      rw [add_smul]
      have := hm.symm.trans hp
      nth_rewrite 1 [this]
      exact neg_add_cancel _
    have h4' : (2 : K) + 2 ≠ 0 := by
      rw [← two_mul]; exact mul_ne_zero h2 h2
    exact (smul_eq_zero.1 h4).resolve_left h4'
  have d2 : K₀ ⊓ (Kp ⊔ Km) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv.2
    have h0 := (mem0 _).1 hv.1
    have hp := (memp a).1 ha
    have hm := (memm c).1 hc
    rw [Matrix.mulVec_add, hp, hm] at h0
    have hca : c = a := by
      have : (2 : K) • (c - a) = 0 := by
        rw [smul_sub, sub_eq_add_neg, add_comm]
        exact h0
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left h2)
    rw [hca] at hm ⊢
    rw [hp] at hm
    have : ((2 : K) + 2) • a = 0 := by
      rw [add_smul]
      nth_rewrite 1 [← hm]
      exact neg_add_cancel _
    have h4' : (2 : K) + 2 ≠ 0 := by
      rw [← two_mul]; exact mul_ne_zero h2 h2
    rw [(smul_eq_zero.1 this).resolve_left h4', add_zero]
  have f1 := Submodule.finrank_sup_add_finrank_inf_eq Kp Km
  have f2 := Submodule.finrank_sup_add_finrank_inf_eq K₀ (Kp ⊔ Km)
  rw [d1, finrank_bot] at f1
  rw [d2, finrank_bot] at f2
  have f3 := Submodule.finrank_le (K₀ ⊔ (Kp ⊔ Km))
  rw [Module.finrank_fin_fun] at f3
  omega

end B0120
