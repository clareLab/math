module

public import B0194.Rank.OrbitMatrix
public import B0194.Rank.SelectionDescent

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace
open scoped Classical

variable {ι H K : Type*} [Group H] [Group K] [Fintype ι]

theorem induced_id_eq (X : InvariantSubspace ι H) :
    induced (φ := MonoidHom.id H) Function.injective_id X = X := by
  apply eq_of_le_of_dim_le
  · intro x hx
    exact homRestrict_mem_of_mem_induced (φ := MonoidHom.id H) Function.injective_id X hx
  · rw [dim_induced]

theorem induced_equiv_symm (e : H ≃* K) (Y : InvariantSubspace ι K) :
    induced (φ := e.toMonoidHom) e.injective
      (induced (φ := e.symm.toMonoidHom) e.symm.injective Y) = Y := by
  have he : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id K :=
    MonoidHom.ext fun g => e.apply_symm_apply g
  refine (induced_induced (φ := e.symm.toMonoidHom) (ψ := e.toMonoidHom)
    e.symm.injective e.injective Y).trans ?_
  exact (induced_congr (ψ := MonoidHom.id K) _ Function.injective_id he Y).trans (induced_id_eq Y)

theorem selection_equiv (e : H ≃* K) (X : InvariantSubspace ι H) (t : ℝ) :
    selection (induced (φ := e.toMonoidHom) e.injective X) t =
      induced (φ := e.toMonoidHom) e.injective (selection X t) := by
  let Y := selection (induced (φ := e.toMonoidHom) e.injective X) t
  have hy : PPClosure Y := selection_mem _ _
  have h := selection_induced_le (i := e.toMonoidHom) e.injective X t _
    (hy.induce (φ := e.symm.toMonoidHom) e.symm.injective) (induced_equiv_symm e Y)
  rw [h, induced_equiv_symm]

theorem selection_of_semilinear {e : H ≃* K} {X : InvariantSubspace ι H}
    {Y : InvariantSubspace ι K} (T : L2 (ι × H) →L[ℂ] L2 (ι × K))
    (ht : ∀ h x, T (rightTranslate h x) = rightTranslate (e h) (T x))
    (hf : ∀ j, (Function.support (T (lp.single 2 (j, 1) 1) : ι × K → ℂ)).Finite)
    (hm : ∀ x ∈ X.1, T x ∈ Y.1) (t : ℝ) :
    ∀ x ∈ (selection X t).1, T x ∈ (selection Y t).1 := by
  let f := e.toMonoidHom
  have hi : Function.Injective f := e.injective
  let S := T.comp (homRestrict hi ι)
  have hs : CommutesWithRightTranslations S := by
    intro k x
    obtain ⟨h, rfl⟩ := e.surjective k
    change T (homRestrict hi ι (rightTranslate (f h) x)) = _
    rw [homRestrict_rightTranslate, ht]
    rfl
  have hc (j) : (Function.support (S (lp.single 2 (j, 1) 1) : ι × K → ℂ)).Finite := by
    unfold S
    rw [ContinuousLinearMap.comp_apply, ← homExtend_single hi j, homRestrict_homExtend]
    exact hf j
  obtain ⟨A, ha⟩ := exists_convolution_of_finite_columns S hs hc
  have hh : ∀ z ∈ (induced hi X).1, convolveCLM A z ∈ Y.1 := by
    rw [← ha]
    exact fun _ hz => hm _ (homRestrict_mem_of_mem_induced hi X hz)
  have hv := matrix_selection A (W := induced hi X) (V := Y) hh t
  rw [← ha, selection_equiv e] at hv
  intro x hx
  have hh' := hv _ (homExtend_mem_induced hi _ hx)
  unfold S at hh'
  rwa [ContinuousLinearMap.comp_apply, homRestrict_homExtend] at hh'

end B0194
