module

public import B0194.Rank.FiniteGroup
public import B0194.Rank.Intersection

@[expose] public noncomputable section

namespace B0194

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct Classical

variable {α β γ : Type*} {k : Subfield ℂ}

def HasCoefficientsIn (k : Subfield ℂ) (T : L2 α →L[ℂ] L2 β) : Prop :=
  ∀ i j, (T (lp.single 2 j 1) : β → ℂ) i ∈ k

theorem HasCoefficientsIn.adjoint {T : L2 α →L[ℂ] L2 β}
    (ht : HasCoefficientsIn k T) (hk : IsConjugationStable k) :
    HasCoefficientsIn k (T†) := by
  intro i j
  rw [← inner_single_one_left, adjoint_inner_right, ← inner_conj_symm, inner_single_one_left]
  exact hk _ (ht j i)

variable [Fintype α] [Fintype β]

theorem finite_apply_eq_sum (T : L2 α →L[ℂ] L2 γ) (x : L2 α) (i : γ) :
    (T x : γ → ℂ) i =
      ∑ j, (x : α → ℂ) j * (T (lp.single 2 j 1) : γ → ℂ) i := by
  have h := hasSum_apply_single (inst := inferInstance) x ((innerSL ℂ (lp.single 2 i 1)).comp T)
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_single_one_left]
    using (h.tsum_eq.symm.trans (tsum_fintype _))

omit [Fintype α] in
theorem HasCoefficientsIn.comp {U : L2 β →L[ℂ] L2 γ} {T : L2 α →L[ℂ] L2 β}
    (hu : HasCoefficientsIn k U) (ht : HasCoefficientsIn k T) :
    HasCoefficientsIn k (U ∘L T) := by
  intro i j
  rw [ContinuousLinearMap.comp_apply, finite_apply_eq_sum]
  exact k.sum_mem fun b _ => k.mul_mem (ht b j) (hu i b)

def applyCoordinates (r : ℂ →ₗ[k] k) (x : L2 α) : L2 α :=
  l2Equiv.symm fun i => (r ((x : α → ℂ) i) : ℂ)

theorem applyCoordinates_sub (r : ℂ →ₗ[k] k) (x y : L2 α) :
    applyCoordinates r (x - y) = applyCoordinates r x - applyCoordinates r y := by
  refine lp.ext (funext fun i => ?_)
  change (r ((x : α → ℂ) i - (y : α → ℂ) i) : ℂ) = (r _ : ℂ) - (r _ : ℂ)
  rw [map_sub]
  rfl

theorem HasCoefficientsIn.applyCoordinates_eq {T : L2 α →L[ℂ] L2 β}
    (ht : HasCoefficientsIn k T) (r : ℂ →ₗ[k] k) (x : L2 α) :
    applyCoordinates r (T x) = T (applyCoordinates r x) := by
  refine lp.ext (funext fun i => ?_)
  change (r ((T x : β → ℂ) i) : ℂ) = (T (applyCoordinates r x) : β → ℂ) i
  change k.subtype (r ((T x : β → ℂ) i)) = _
  rw [finite_apply_eq_sum, finite_apply_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let c : k := ⟨_, ht i j⟩
  rw [mul_comm]
  change (r (c • (x : α → ℂ) j) : ℂ) = (r ((x : α → ℂ) j) : ℂ) * (c : ℂ)
  rw [map_smul, smul_eq_mul, mul_comm (r _ : ℂ)]
  rfl

theorem exists_coordinate_retraction (k : Subfield ℂ) :
    ∃ r : ℂ →ₗ[k] k, ∀ x : k, r x = x := by
  let f : k →ₗ[k] ℂ := (Algebra.linearMap k ℂ)
  have hi : Function.Injective f := fun _ _ h => Subtype.ext h
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨r, fun x => DFunLike.congr_fun hr x⟩

theorem HasCoefficientsIn.rangeProjection {T : L2 α →L[ℂ] L2 β}
    (ht : HasCoefficientsIn k T) (hk : IsConjugationStable k) :
    HasCoefficientsIn k T.range.topologicalClosure.starProjection := by
  obtain ⟨r, hr⟩ := exists_coordinate_retraction k
  let Y := T.range.topologicalClosure
  have he : Y = T.range :=
    IsClosed.submodule_topologicalClosure_eq (Submodule.isClosed_of_finiteDimensional _)
  have ho : Yᗮ = (T†).ker := by
    have h : Y = (T†).kerᗮ := by
      rw [orthogonal_ker, adjoint_adjoint]
    rw [h, Submodule.orthogonal_orthogonal]
  intro i j
  let x : L2 β := lp.single 2 j (1 : ℂ)
  let y := Y.starProjection x
  have hx : applyCoordinates r x = x := by
    refine lp.ext (funext fun b => ?_)
    change (r ((x : β → ℂ) b) : ℂ) = (x : β → ℂ) b
    have hm : (x : β → ℂ) b ∈ k := by
      by_cases h : b = j <;> simp [x, lp.single_apply, h]
    exact congrArg Subtype.val (hr ⟨_, hm⟩)
  have hy : applyCoordinates r y ∈ Y := by
    have hm : y ∈ Y := Y.starProjection_apply_mem x
    rw [he] at hm ⊢
    obtain ⟨u, hu⟩ := hm
    exact ⟨applyCoordinates r u, (ht.applyCoordinates_eq r u).symm.trans
      (congrArg (applyCoordinates r) hu)⟩
  have hz : x - applyCoordinates r y ∈ Yᗮ := by
    have hm : x - y ∈ Yᗮ := Y.sub_starProjection_mem_orthogonal x
    rw [ho] at hm ⊢
    change (T†) (x - y) = 0 at hm
    change (T†) (x - applyCoordinates r y) = 0
    have ht' := (ht.adjoint hk).applyCoordinates_eq r (x - y)
    rw [hm, applyCoordinates_sub, hx] at ht'
    exact ht'.symm.trans (lp.ext (funext fun b => congrArg Subtype.val (map_zero r)))
  have hp : applyCoordinates r y = y :=
    (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy fun _ hw =>
      Submodule.inner_left_of_mem_orthogonal hw hz).symm
  change (y : β → ℂ) i ∈ k
  rw [← hp]
  exact (r ((y : β → ℂ) i)).property

end B0194
