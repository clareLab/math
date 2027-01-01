module

public import B0198.Arithmetic.Signature

@[expose] public section

namespace B0198.Arithmetic

open MeasureTheory NumberField InfinitePlace mixedEmbedding Units.dirichletUnitTheorem
open scoped Classical

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]

noncomputable def coordinateIsometry (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι ≃ κ) : (κ → E) ≃ₗᵢ[ℝ] (ι → E) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      norm_le_pi_norm x (e i)) ?_
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa using norm_le_pi_norm (x ∘ e) (e.symm i)

theorem volume_coordinateIsometry (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [SigmaFinite (volume : Measure E)] (e : ι ≃ κ) :
    MeasurePreserving (coordinateIsometry E e) volume volume := by
  have he : ⇑(coordinateIsometry E e) = ⇑(MeasurableEquiv.piCongrLeft (fun _ => E) e.symm) := by
    funext x i
    change x (e i) = Equiv.piCongrLeft (fun _ => E) e.symm x i
    simp [Equiv.piCongrLeft_apply]
  rw [he]
  exact volume_measurePreserving_piCongrLeft _ _

namespace PlaceEquiv

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (e : PlaceEquiv K L)

noncomputable def mixedIsometry (e : PlaceEquiv K L) : mixedSpace K ≃ₗᵢ[ℝ] mixedSpace L :=
  let r := coordinateIsometry ℝ e.realEquiv
  let c := coordinateIsometry ℂ e.complexEquiv
  { toFun := Prod.map r c
    invFun := Prod.map r.symm c.symm
    left_inv := fun x => Prod.ext (r.symm_apply_apply x.1) (c.symm_apply_apply x.2)
    right_inv := fun x => Prod.ext (r.apply_symm_apply x.1) (c.apply_symm_apply x.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun x => by
      change max ‖r x.1‖ ‖c x.2‖ = max ‖x.1‖ ‖x.2‖
      rw [r.norm_map, c.norm_map] }

theorem volume_mixedIsometry : MeasurePreserving e.mixedIsometry volume volume :=
  (volume_coordinateIsometry ℝ e.realEquiv).prod (volume_coordinateIsometry ℂ e.complexEquiv)

noncomputable def logIsometry : logSpace K ≃ₗᵢ[ℝ] logSpace L :=
  coordinateIsometry ℝ e.logEquiv

theorem volume_logIsometry : MeasurePreserving e.logIsometry volume volume :=
  volume_coordinateIsometry ℝ e.logEquiv

theorem normAtPlace_mixedIsometry (w : InfinitePlace L) (x : mixedSpace K) :
    normAtPlace w (e.mixedIsometry x) = normAtPlace (e.equiv w) x := by
  rcases w.isReal_or_isComplex with h | h
  · rw [normAtPlace_apply_of_isReal h, normAtPlace_apply_of_isReal ((e.real w).mp h)]
    rfl
  · have h' : (e.equiv w).IsComplex := by rwa [← not_isReal_iff_isComplex, ← e.real,
      not_isReal_iff_isComplex]
    rw [normAtPlace_apply_of_isComplex h, normAtPlace_apply_of_isComplex h']
    rfl

theorem norm_mixedIsometry (x : mixedSpace K) :
    mixedEmbedding.norm (e.mixedIsometry x) = mixedEmbedding.norm x := by
  rw [mixedEmbedding.norm_apply, mixedEmbedding.norm_apply, ← e.equiv.prod_comp]
  exact Finset.prod_congr rfl fun w _ => by rw [e.normAtPlace_mixedIsometry, e.mult_eq]

theorem logMap_mixedIsometry (x : mixedSpace K) :
    logMap (e.mixedIsometry x) = e.logIsometry (logMap x) := by
  funext w
  change _ = logMap x (e.logEquiv w)
  rw [logMap_apply, logMap_apply, e.normAtPlace_mixedIsometry, e.norm_mixedIsometry,
    e.degree_eq, ← e.mult_eq w.val]
  rfl

theorem signSet_mixedIsometry (x : mixedSpace K) (s : RealSigns K) :
    signSet (e.mixedIsometry x) = e.realEquiv ⁻¹' s ↔ signSet x = s := by
  change e.realEquiv ⁻¹' signSet x = _ ↔ _
  exact e.realEquiv.surjective.preimage_injective.eq_iff

theorem signedWeight_mixedIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : logSpace L → ℝ) (W : ℝ → F) (s : RealSigns K) (x : mixedSpace K) :
    signedWeight (B ∘ e.logIsometry) W s x =
      signedWeight B W (e.realEquiv ⁻¹' s) (e.mixedIsometry x) := by
  simp only [signedWeight, e.signSet_mixedIsometry, e.norm_mixedIsometry,
    e.logMap_mixedIsometry, Function.comp_apply]

end PlaceEquiv

end B0198.Arithmetic
