module

public import B0194.Lattice.DiagonalAction

@[expose] public noncomputable section

namespace B0194

open Matrix

structure UnitaryTwistData (ι H : Type*) [Group H] (d : ℕ) where
  D : ι → Matrix.GeneralLinearGroup (Fin d) ℂ
  U : H →* Matrix.GeneralLinearGroup (Fin d) ℂ
  unitary : ∀ h, (U h).val ∈ unitaryGroup (Fin d) ℂ

namespace UnitaryTwistData

variable {ι H K : Type*} [Group H] [Group K] {d : ℕ} (F : UnitaryTwistData ι H d)

def matrix (i : ι) (h : H) := F.D i * F.U h

def restrict (φ : K →* H) : UnitaryTwistData ι K d :=
  ⟨F.D, F.U.comp φ, fun k => F.unitary (φ k)⟩

variable [Fintype ι]

def action (x : L2 ((ι × Fin d) × H)) : L2 ((ι × Fin d) × H) :=
  diagonalAction F.D H (fellMap F.U F.unitary x)

theorem action_apply (x : L2 ((ι × Fin d) × H)) (i : ι) (h : H) :
    vectorAt (F.action x) i h = (F.matrix i h).val *ᵥ vectorAt x i h := by
  rw [action, vectorAt_diagonalAction, matrix, Units.val_mul, ← mulVec_mulVec]
  rfl

theorem action_bijective : Function.Bijective F.action := by
  have h : Function.Bijective (diagonalAction F.D H) :=
    ⟨Function.LeftInverse.injective (diagonalAction_inverse F.D),
      Function.RightInverse.surjective (diagonalAction_apply_inverse F.D)⟩
  exact h.comp (fellMap F.U F.unitary).bijective

def transform (Z : InvariantSubspace ι H) : InvariantSubspace (ι × Fin d) H :=
  diagonalImage F.D (fellImage F.U F.unitary Z)

theorem mem_transform (Z : InvariantSubspace ι H) (x : L2 ((ι × Fin d) × H)) :
    x ∈ (F.transform Z).1 ↔ ∃ y ∈ (ampliation d Z).1, F.action y = x := by
  rw [transform, diagonalImage_eq_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, fellMap_mem_fellImage _ _ hy, rfl⟩

theorem action_mem_transform_iff (Z : InvariantSubspace ι H) (x : L2 ((ι × Fin d) × H)) :
    F.action x ∈ (F.transform Z).1 ↔ x ∈ (ampliation d Z).1 := by
  rw [mem_transform]
  exact ⟨fun ⟨_, hy, he⟩ => F.action_bijective.injective he ▸ hy, fun h => ⟨_, h, rfl⟩⟩

theorem transform_top : F.transform ⊤ = ⊤ := by
  refine top_le_iff.mp fun x _ => ?_
  rw [transform, fellImage_top, mem_diagonalImage, InvariantSubspace.val_top]
  exact Submodule.mem_top

theorem isDimScalingInfHom : IsDimScalingInfHom F.transform d where
  mono _ _ h _ hx := (isDimScalingInfHom_fellImage F.U F.unitary).mono h hx
  map_inf X Y := by
    unfold transform
    rw [(isDimScalingInfHom_fellImage _ _).map_inf, diagonalImage_inf]
  dim_map X := by
    rw [transform, dim_diagonalImage, (isDimScalingInfHom_fellImage _ _).dim_map]

def selection (W : InvariantSubspace (ι × Fin d) H) (t : ℝ) : InvariantSubspace ι H :=
  (F.isDimScalingInfHom.isSelectionProblem W).greatestMaximizer t

theorem selection_eq (W : InvariantSubspace (ι × Fin d) H) (t : ℝ) :
    F.selection W t = fellSelection F.U F.unitary (diagonalImage F.D⁻¹ W) t := by
  have e (Z : InvariantSubspace ι H) :
      objective InvariantSubspace.dim (normalizedIntersectionDim F.transform d W) t Z =
        fellObjective F.U F.unitary (diagonalImage F.D⁻¹ W) t Z := by
    unfold fellObjective objective normalizedIntersectionDim
    rw [← dim_diagonalImage F.D⁻¹ (W ⊓ F.transform Z), diagonalImage_inf]
    have h : diagonalImage F.D⁻¹ (F.transform Z) = fellImage F.U F.unitary Z := by
      refine Subtype.ext (Submodule.ext fun x => ?_)
      rw [mem_diagonalImage, transform, mem_diagonalImage, inv_inv, diagonalAction_inverse]
    rw [h]
  apply le_antisymm
  · apply le_fellSelection
    intro Y
    rw [← e, ← e]
    exact (F.isDimScalingInfHom.isSelectionProblem W).objective_le_greatestMaximizer t Y
  · apply (F.isDimScalingInfHom.isSelectionProblem W).le_greatestMaximizer
    intro Y
    rw [e, e]
    exact fellObjective_le _ _ _ _ Y

theorem transform_induced {φ : K →* H} (hφ : Function.Injective φ)
    (X : InvariantSubspace ι K) :
    F.transform (induced hφ X) = induced hφ ((F.restrict φ).transform X) := by
  rw [transform, fellImage_induced, diagonalImage_induced]
  rfl

theorem selection_induced {φ : K →* H} (hφ : Function.Injective φ)
    (W : InvariantSubspace (ι × Fin d) K) (t : ℝ) :
    F.selection (induced hφ W) t = induced hφ ((F.restrict φ).selection W t) := by
  rw [selection_eq, selection_eq, diagonalImage_induced, fellSelection_induced]
  rfl

theorem transform_eq (E : UnitaryTwistData ι H d) (B : Matrix.GeneralLinearGroup (Fin d) ℂ)
    (he : ∀ i h, F.matrix i h = E.matrix i h * B) : F.transform = E.transform := by
  funext Z
  refine InvariantSubspace.eq_of_le_of_dim_le _ _ ?_ (by
    rw [F.isDimScalingInfHom.dim_map, E.isDimScalingInfHom.dim_map])
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (F.mem_transform Z x).mp hx
  refine (E.mem_transform Z _).mpr ⟨_, diagonalAction_const_mem B hy, ?_⟩
  apply vectorAt_ext
  intro i h
  rw [action_apply, action_apply, vectorAt_diagonalAction, mulVec_mulVec, he, Units.val_mul]

theorem selection_eq_of_transform_eq {E : UnitaryTwistData ι H d} (he : F.transform = E.transform) :
    F.selection = E.selection := by
  funext W t
  apply le_antisymm
  · apply (E.isDimScalingInfHom.isSelectionProblem W).le_greatestMaximizer
    intro Y
    rw [← he]
    exact (F.isDimScalingInfHom.isSelectionProblem W).objective_le_greatestMaximizer t Y
  · apply (F.isDimScalingInfHom.isSelectionProblem W).le_greatestMaximizer
    intro Y
    rw [he]
    exact (E.isDimScalingInfHom.isSelectionProblem W).objective_le_greatestMaximizer t Y

end UnitaryTwistData

end B0194
