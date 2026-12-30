module

public import B0194.Rank.TwistedSelection
public import B0194.Rank.TwistedDescent
public import B0194.Lattice.DiagonalAction

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix
open scoped Classical

universe u

variable {ι κ : Type u} [Fintype ι] [Fintype κ] {G : Type*} [Group G]
  {d : ℕ} {π σ : G →* Matrix.GeneralLinearGroup (Fin d) ℂ}
  (B : Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem diagonalImage_inverse (D : ι → Matrix.GeneralLinearGroup (Fin d) ℂ)
    (X : InvariantSubspace (ι × Fin d) G) :
    diagonalImage D⁻¹ (diagonalImage D X) = X := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  rw [mem_diagonalImage, inv_inv, mem_diagonalImage, diagonalAction_inverse]

theorem diagonalImage_distance (D : ι → Matrix.GeneralLinearGroup (Fin d) ℂ)
    (X Y : InvariantSubspace (ι × Fin d) G) :
    dimDist dim (diagonalImage D X) (diagonalImage D Y) = dimDist dim X Y := by
  rw [dimDist, ← diagonalImage_inf, dim_diagonalImage, dim_diagonalImage, dim_diagonalImage]
  rfl

theorem convolve_twistOf_conjHom (he : σ = conjHom B π)
    (M : Matrix κ ι (MonoidAlgebra ℂ G)) (x : L2 ((ι × Fin d) × G)) :
    convolveCLM (twistOf σ M) (diagonalAction (fun _ => B) G x) =
      diagonalAction (fun _ => B) G (convolveCLM (twistOf π M) x) := by
  rw [he, twistOf_conjHom, convolveCLM_mul, ContinuousLinearMap.comp_apply]
  have hi : convolveCLM (constBlocks G ι B⁻¹.val) (diagonalAction (fun _ => B) G x) = x :=
    diagonalAction_inverse (fun _ => B) x
  rw [hi, convolveCLM_mul]
  rfl

variable (h : Twists π) (hs : Twists σ) (he : σ = conjHom B π)
include h hs he

theorem IsTwistedKernel.conjugate {X : InvariantSubspace ι G}
    {Y : InvariantSubspace (ι × Fin d) G} (hx : IsTwistedKernel π X Y) :
    IsTwistedKernel σ X (diagonalImage (fun _ => B) Y) := by
  obtain ⟨_, _, _, _, A, D, rfl, rfl⟩ := hx
  let Z := projectedKernel (twistOf σ A) (twistOf σ D)
  refine ⟨_, _, _, _, A, D, rfl, eq_of_le_of_dim_le _ _ ?_ ?_⟩
  · have hm : projectedKernel (twistOf π A) (twistOf π D) ≤
        diagonalImage (fun _ => B)⁻¹ Z := by
      rw [projectedKernel_le_iff]
      intro x y heq
      rw [mem_diagonalImage, inv_inv]
      unfold Z
      rw [mem_projectedKernel_iff]
      refine Submodule.le_topologicalClosure _ ⟨diagonalAction (fun _ => B) G y, ?_⟩
      change convolveCLM (twistOf σ D) _ = _
      rw [convolve_twistOf_conjHom B he, convolve_twistOf_conjHom B he, heq]
    intro x hx
    have hu := hm ((mem_diagonalImage _).mp hx)
    rw [mem_diagonalImage, inv_inv, diagonalAction_apply_inverse] at hu
    exact hu
  rw [dim_diagonalImage, h.dim_projectedKernel, hs.dim_projectedKernel]

namespace PPSubspace

theorem twisted_conjHom (X : PPSubspace ι G) :
    twisted hs X = diagonalImage (fun _ => B) (twisted h X) := by
  apply (isTwisted hs X).unique _ hs
  obtain ⟨a, b, hab, ha, hb⟩ := isTwisted h X
  exact ⟨_, _, fun n => (hab n).conjugate B h hs he, ha,
    hb.map isDimension _ fun _ _ => (diagonalImage_distance _ _ _).le⟩

theorem twistedSelection_conjHom (W : InvariantSubspace (ι × Fin d) G) (t : ℝ) :
    twistedSelection hs (diagonalImage (fun _ => B) W) t = twistedSelection h W t := by
  have heq : twistedOverlap hs (diagonalImage (fun _ => B) W) = twistedOverlap h W := by
    funext X
    rw [twistedOverlap, twisted_conjHom B h hs he, ← diagonalImage_inf, dim_diagonalImage]
    rfl
  unfold twistedSelection
  apply le_antisymm
  · apply (twistedSelectionProblem h W).le_greatestMaximizer
    intro Y
    rw [← heq]
    exact (twistedSelectionProblem hs _).objective_le_greatestMaximizer t Y
  · apply (twistedSelectionProblem hs _).le_greatestMaximizer
    intro Y
    rw [heq]
    exact (twistedSelectionProblem h W).objective_le_greatestMaximizer t Y

end PPSubspace

end B0194
