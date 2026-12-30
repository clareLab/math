module

public import B0194.Rank.InducedKernel

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace
open scoped Classical

variable {ι H G : Type*} [Group H] [Group G] {φ ψ : H →* G} (hi : Function.Injective φ)
  (hj : Function.Injective ψ)

theorem induced_restrictedSpace_le (X : InvariantSubspace ι G) :
    induced hi (restrictedSpace hi X) ≤ X := by
  let Z := restrictedSpace hi X
  let Y := induced hi Z
  have : CompleteSpace Z.1 := Z.2.1.completeSpace_coe
  have h (i : ι) : Y.1.topologicalClosure.starProjection (lp.single 2 (i, (1 : G)) 1) ∈ X.1 := by
    unfold Y
    rw [starProjection_induced_single,
      starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq Z.2.1)]
    exact Z.1.starProjection_apply_mem _
  intro x hx
  let T := Y.1.topologicalClosure.starProjection
  have he : T x = x := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ hx)
  rw [← he]
  refine (T.hasSum (lp.hasSum_single (p := 2) (by simp) x)).mem X.2.1 ?_
  rintro ⟨i, g⟩
  have hs (r : ℂ) : lp.single 2 (i, g) r =
      r • rightTranslate g⁻¹ (lp.single 2 (i, 1) (1 : ℂ)) := by
    rw [rightTranslate_single, inv_inv, one_mul]
    refine lp.ext (funext fun p => ?_)
    by_cases hp : p = (i, g) <;> simp [lp.single_apply, hp]
  change T (lp.single 2 (i, g) _) ∈ X.1
  have ht : CommutesWithRightTranslations T := starProjection_commutes _ Y.2.2.closure
  rw [hs, map_smul, ht]
  exact X.1.smul_mem _ (X.2.2 _ _ (h i))

variable [Fintype ι]

def translationMatrix (ι : Type*) (s : G) : Matrix ι ι (MonoidAlgebra ℂ G) :=
  fun i j => if j = i then MonoidAlgebra.single s 1 else 0

theorem translationMatrix_apply (s : G) (x : L2 (ι × G)) (i : ι) (g : G) :
    (convolveCLM (translationMatrix ι s) x : ι × G → ℂ) (i, g) =
      (x : ι × G → ℂ) (i, s⁻¹ * g) := by
  rw [convolveCLM_apply, convolve_eq_sum_lmul]
  simp [translationMatrix, lmul_ite_single]

theorem translationMatrix_inv (s : G) (x : L2 (ι × G)) :
    convolveCLM (translationMatrix ι s) (convolveCLM (translationMatrix ι s⁻¹) x) = x := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, g⟩ := p
  rw [translationMatrix_apply, translationMatrix_apply, inv_inv, mul_inv_cancel_left]

theorem translate_induced (s : G) (he : ∀ h, ψ h = s * φ h * s⁻¹) (W : InvariantSubspace ι H) :
    ∀ x ∈ (induced hi W).1, convolveCLM (translationMatrix ι s) x ∈ (induced hj W).1 := by
  intro x hx g
  have ht : homRestrict hj ι (rightTranslate g (convolveCLM (translationMatrix ι s) x)) =
      homRestrict hi ι (rightTranslate (s⁻¹ * g) x) := by
    refine lp.ext (funext fun p => ?_)
    rw [homRestrict_apply, rightTranslate_apply, translationMatrix_apply, homRestrict_apply,
      rightTranslate_apply, he, ← mul_assoc, ← mul_assoc, inv_mul_cancel_left]
    simp only [mul_assoc]
  rw [ht]
  exact hx _

theorem translate_selected_induced (s : G) (he : ∀ h, ψ h = s * φ h * s⁻¹)
    (W Z : InvariantSubspace ι H) (t : ℝ)
    (hz : induced hi Z = selection (induced hi W) t) :
    induced hj Z = selection (induced hj W) t := by
  have hf (h) : φ h = s⁻¹ * ψ h * (s⁻¹)⁻¹ := by rw [he]; group
  have h1 := matrix_selection (translationMatrix ι s) (W := induced hi W) (V := induced hj W)
    (translate_induced hi hj s he W) t
  have h2 := matrix_selection (translationMatrix ι s⁻¹) (W := induced hj W) (V := induced hi W)
    (translate_induced hj hi s⁻¹ hf W) t
  rw [← hz] at h1 h2
  apply le_antisymm
  · intro x hx
    simpa only [translationMatrix_inv] using h1 _ (translate_induced hj hi s⁻¹ hf Z x hx)
  · intro x hx
    simpa only [translationMatrix_inv] using translate_induced hi hj s he Z _ (h2 x hx)

end B0194
