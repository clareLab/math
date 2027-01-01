module

public import B0194.Groups.SemidirectExtension
public import B0194.Lattice.ProjectionSupport
public import B0194.Lattice.TwistedSelection

@[expose] public noncomputable section

namespace B0194

open Matrix
open scoped Classical

variable {ι H K : Type*} [Group H] [Group K] {φ : H →* K} {d : ℕ}

section Restriction

variable (hφ : Function.Injective φ)
  (U : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (hU : ∀ k, (U k).val ∈ unitaryGroup (Fin d) ℂ)

theorem homRestrict_fellMap (x : L2 ((ι × Fin d) × K)) :
    homRestrict hφ _ (fellMap U hU x) =
      fellMap (U.comp φ) (fun h => hU (φ h)) (homRestrict hφ _ x) := rfl

theorem fellImage_induced_le (X : InvariantSubspace ι H) :
    fellImage U hU (induced hφ X) ≤
      induced hφ (fellImage (U.comp φ) (fun h => hU (φ h)) X) := by
  rintro _ ⟨x, hx, rfl⟩ k
  change homRestrict hφ _ (rightTranslate k (fellMap U hU x)) ∈ _
  rw [rightTranslate_fellMap, homRestrict_fellMap]
  apply fellMap_mem_fellImage
  have hm := fellEquiv_const_mem_ampliation (U k).val (hU k)
    ((ampliation d (induced hφ X)).2.2 k x hx)
  exact fun a => homRestrict_mem_of_mem_induced hφ X (hm a)

variable [Fintype ι]

theorem fellImage_induced (X : InvariantSubspace ι H) :
    fellImage U hU (induced hφ X) =
      induced hφ (fellImage (U.comp φ) (fun h => hU (φ h)) X) := by
  refine InvariantSubspace.eq_of_le_of_dim_le _ _ (fellImage_induced_le hφ U hU X) ?_
  rw [dim_induced, (isDimScalingInfHom_fellImage _ _).dim_map,
    (isDimScalingInfHom_fellImage _ _).dim_map, dim_induced]

def fellObjective (W : InvariantSubspace (ι × Fin d) K) (t : ℝ)
    (X : InvariantSubspace ι K) : ℝ :=
  objective InvariantSubspace.dim (normalizedIntersectionDim (fellImage U hU) d W) t X

def fellSelection (W : InvariantSubspace (ι × Fin d) K) (t : ℝ) : InvariantSubspace ι K :=
  ((isDimScalingInfHom_fellImage U hU).isSelectionProblem W).greatestMaximizer t

theorem fellObjective_le (W : InvariantSubspace (ι × Fin d) K) (t : ℝ)
    (X : InvariantSubspace ι K) :
    fellObjective U hU W t X ≤ fellObjective U hU W t (fellSelection U hU W t) :=
  ((isDimScalingInfHom_fellImage U hU).isSelectionProblem W).objective_le_greatestMaximizer t X

theorem le_fellSelection (W : InvariantSubspace (ι × Fin d) K) (t : ℝ)
    (X : InvariantSubspace ι K)
    (h : ∀ Y, fellObjective U hU W t Y ≤ fellObjective U hU W t X) :
    X ≤ fellSelection U hU W t :=
  ((isDimScalingInfHom_fellImage U hU).isSelectionProblem W).le_greatestMaximizer t X h

theorem fellObjective_induced (W : InvariantSubspace (ι × Fin d) H) (t : ℝ)
    (X : InvariantSubspace ι H) :
    fellObjective U hU (induced hφ W) t (induced hφ X) =
      fellObjective (U.comp φ) (fun h => hU (φ h)) W t X := by
  unfold fellObjective objective normalizedIntersectionDim
  rw [fellImage_induced, ← induced_inf, dim_induced, dim_induced]

end Restriction

theorem induced_congr {ψ : H →* K} (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (e : φ = ψ) (X : InvariantSubspace ι H) : induced hφ X = induced hψ X := by
  subst ψ
  rfl

variable [Fintype ι]

theorem fellObjective_congr {U V : K →* Matrix.GeneralLinearGroup (Fin d) ℂ}
    (hU : ∀ k, (U k).val ∈ unitaryGroup (Fin d) ℂ)
    (hV : ∀ k, (V k).val ∈ unitaryGroup (Fin d) ℂ) (e : U = V)
    (W : InvariantSubspace (ι × Fin d) K) (t : ℝ) (X : InvariantSubspace ι K) :
    fellObjective U hU W t X = fellObjective V hV W t X := by
  subst V
  rfl

theorem induced_fellSelection_eq_self (hφ : Function.Injective φ)
    (U : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (hU : ∀ k, (U k).val ∈ unitaryGroup (Fin d) ℂ)
    (W : InvariantSubspace (ι × Fin d) H) (t : ℝ) {ψ : K →* K} (hψ : Function.Injective ψ)
    (he : ψ.comp φ = φ) (hu : U.comp ψ = U) :
    induced hψ (fellSelection U hU (induced hφ W) t) =
      fellSelection U hU (induced hφ W) t := by
  have hw : induced hψ (induced hφ W) = induced hφ W :=
    (induced_induced hφ hψ W).trans (induced_congr _ _ he W)
  refine InvariantSubspace.eq_of_le_of_dim_le _ _ ?_ (dim_induced hψ _).ge
  apply le_fellSelection
  intro Y
  refine (fellObjective_le U hU _ _ Y).trans (le_of_eq ?_)
  have eq := fellObjective_induced hψ U hU (induced hφ W) t
    (fellSelection U hU (induced hφ W) t)
  rw [hw, fellObjective_congr _ hU hu] at eq
  exact eq.symm

theorem exists_induced_fellSelection (hφ : Function.Injective φ)
    (U : K →* Matrix.GeneralLinearGroup (Fin d) ℂ) (hU : ∀ k, (U k).val ∈ unitaryGroup (Fin d) ℂ)
    (W : InvariantSubspace (ι × Fin d) H) (t : ℝ)
    (hs : ∀ k ∉ φ.range, ∃ ψ : K →* K, Function.Injective ψ ∧
      ψ.comp φ = φ ∧ U.comp ψ = U ∧ k ∉ ψ.range) :
    ∃ Z : InvariantSubspace ι H, induced hφ Z = fellSelection U hU (induced hφ W) t := by
  let X := fellSelection U hU (induced hφ W) t
  refine ⟨restrictedSpace hφ X, induced_restrictedSpace hφ X ?_⟩
  intro i j k hk
  obtain ⟨ψ, hψ, he, hu, hm⟩ := hs k hk
  have h : induced hψ X = X := induced_fellSelection_eq_self hφ U hU W t hψ he hu
  rw [← h, starProjection_induced_single, homExtend_apply_of_not_mem hψ _ _ hm]

end B0194
