module

public import B0175.Chains.Transversal
public import B0175.Chains.Semidirect

@[expose] public section

namespace B0175

open Lueck

variable (S : Lueck.Setting)

instance H_normal : S.H.Normal := MonoidHom.normal_ker _

instance H_finiteIndex : S.H.FiniteIndex :=
  ⟨by rw [Setting.index_H]; exact pow_ne_zero 2 (pow_ne_zero 2 S.h_ne_zero)⟩

noncomputable def rightTransversal : Set S.G :=
  Classical.choose (Subgroup.exists_isComplement_right S.H 1)

theorem isComplement_rightTransversal :
    Subgroup.IsComplement (S.H : Set S.G) (rightTransversal S) :=
  (Classical.choose_spec (Subgroup.exists_isComplement_right S.H 1)).1

theorem one_mem_rightTransversal : (1 : S.G) ∈ rightTransversal S :=
  (Classical.choose_spec (Subgroup.exists_isComplement_right S.H 1)).2

instance finite_rightTransversal : Finite (rightTransversal S) :=
  (isComplement_rightTransversal S).finite_right_iff.2 inferInstance

abbrev SchreierBasis : Type := Fin ((S.q - 1) ^ 2) ⊕ (rightTransversal S × Fin 2)

noncomputable def positionKernelEquiv : S.H ≃* FreeGroup (Fin ((S.q - 1) ^ 2)) :=
  Classical.choice S.nonempty_mulEquiv_freeGroup

noncomputable def kernelHom : S.H →* FreeGroup (SchreierBasis S) :=
  (FreeGroup.map Sum.inl).comp (positionKernelEquiv S).toMonoidHom

noncomputable def schreierGenerator : SchreierBasis S → ExtendedGroup S
  | .inl a => baseInclusion S ((positionKernelEquiv S).symm (FreeGroup.of a))
  | .inr x => baseInclusion S x.1 * Monoid.Coprod.inr (FreeGroup.of x.2) * (baseInclusion S x.1)⁻¹

noncomputable def schreierMap : FreeGroup (SchreierBasis S) →* ExtendedGroup S :=
  FreeGroup.lift (schreierGenerator S)

theorem schreierMap_of_inl (a : Fin ((S.q - 1) ^ 2)) :
    schreierMap S (FreeGroup.of (Sum.inl a)) =
      baseInclusion S ((positionKernelEquiv S).symm (FreeGroup.of a)) := by
  simp [schreierMap, schreierGenerator]

theorem schreierMap_of_inr (x : rightTransversal S × Fin 2) :
    schreierMap S (FreeGroup.of (Sum.inr x)) =
      baseInclusion S x.1 * Monoid.Coprod.inr (FreeGroup.of x.2) * (baseInclusion S x.1)⁻¹ := by
  simp [schreierMap, schreierGenerator]

theorem schreierMap_kernelHom (h : S.H) : schreierMap S (kernelHom S h) = baseInclusion S h := by
  have e : (schreierMap S).comp (FreeGroup.map Sum.inl) =
      ((baseInclusion S).comp S.H.subtype).comp (positionKernelEquiv S).symm.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun a => by simp [schreierMap_of_inl]
  have h1 := DFunLike.congr_fun e (positionKernelEquiv S h)
  simpa [kernelHom] using h1

noncomputable def labelShift : S.G →* MulAut (FreeGroup (S.G × Fin 2)) where
  toFun g := FreeGroup.freeGroupCongr ((Equiv.mulLeft g).prodCongr (Equiv.refl (Fin 2)))
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    exact FreeGroup.ext_hom _ _ fun a => by simp
  map_mul' g g' := by
    apply MulEquiv.toMonoidHom_injective
    exact FreeGroup.ext_hom _ _ fun a => by simp [Prod.map, mul_assoc]

theorem labelShift_of (g : S.G) (x : S.G × Fin 2) :
    labelShift S g (FreeGroup.of x) = FreeGroup.of (g * x.1, x.2) := by
  simp [labelShift, Prod.map]

abbrev LabelSemidirect : Type := FreeGroup (S.G × Fin 2) ⋊[labelShift S] S.G

noncomputable def labelDecomposition : ExtendedGroup S →* LabelSemidirect S :=
  Monoid.Coprod.lift (SemidirectProduct.inr.comp (toBaseGroup S).symm.toMonoidHom)
    (SemidirectProduct.inl.comp (FreeGroup.map fun i => ((1 : S.G), i)))

theorem labelDecomposition_baseInclusion (g : S.G) :
    labelDecomposition S (baseInclusion S g) = SemidirectProduct.inr g := by
  simp [labelDecomposition, baseInclusion]

theorem labelDecomposition_inr (e : FreeGroup (Fin 2)) :
    labelDecomposition S (Monoid.Coprod.inr e) =
      SemidirectProduct.inl (FreeGroup.map (fun i => ((1 : S.G), i)) e) := by
  simp [labelDecomposition]

noncomputable def schreierRewriting : FreeGroup (S.G × Fin 2) →* FreeGroup (SchreierBasis S) :=
  FreeGroup.lift fun x =>
    kernelHom S (cosetPart (isComplement_rightTransversal S) x.1) *
      FreeGroup.of (Sum.inr (transversalPart (isComplement_rightTransversal S) x.1, x.2)) *
        (kernelHom S (cosetPart (isComplement_rightTransversal S) x.1))⁻¹

theorem schreierRewriting_of (x : S.G × Fin 2) :
    schreierRewriting S (FreeGroup.of x) =
      kernelHom S (cosetPart (isComplement_rightTransversal S) x.1) *
        FreeGroup.of (Sum.inr (transversalPart (isComplement_rightTransversal S) x.1, x.2)) *
          (kernelHom S (cosetPart (isComplement_rightTransversal S) x.1))⁻¹ := by
  simp [schreierRewriting]

theorem schreierRewriting_labelShift (h : S.H) (x : FreeGroup (S.G × Fin 2)) :
    schreierRewriting S (labelShift S h x) =
      kernelHom S h * schreierRewriting S x * (kernelHom S h)⁻¹ := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of a =>
    rw [labelShift_of, schreierRewriting_of, schreierRewriting_of, cosetPart_mul,
      transversalPart_mul, map_mul]
    group
  | inv_of a ha =>
    rw [map_inv, map_inv, ha, map_inv]
    group
  | mul x y hx hy =>
    rw [map_mul, map_mul, hx, hy, map_mul]
    group

theorem labelDecomposition_schreierMap_of_inr (x : rightTransversal S × Fin 2) :
    labelDecomposition S (schreierMap S (FreeGroup.of (Sum.inr x))) =
      SemidirectProduct.inl (FreeGroup.of ((x.1 : S.G), x.2)) := by
  rw [schreierMap_of_inr, map_mul, map_mul, map_inv, labelDecomposition_baseInclusion,
    labelDecomposition_inr, ← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut,
    FreeGroup.map.of, labelShift_of, mul_one]

theorem schreierMap_normalForm (x : FreeGroup (SchreierBasis S)) :
    ∃ h : S.H, (labelDecomposition S (schreierMap S x)).right = h ∧
      x = schreierRewriting S (labelDecomposition S (schreierMap S x)).left * kernelHom S h := by
  induction x using FreeGroup.induction_on with
  | one => exact ⟨1, by simp, by simp⟩
  | of a =>
    rcases a with a | x
    · refine ⟨(positionKernelEquiv S).symm (FreeGroup.of a), ?_, ?_⟩
      · rw [schreierMap_of_inl, labelDecomposition_baseInclusion]
        rfl
      · rw [schreierMap_of_inl, labelDecomposition_baseInclusion]
        simp [kernelHom]
    · refine ⟨1, ?_, ?_⟩
      · rw [labelDecomposition_schreierMap_of_inr]
        rfl
      · rw [labelDecomposition_schreierMap_of_inr, SemidirectProduct.left_inl,
          schreierRewriting_of]
        dsimp only
        rw [cosetPart_transversal, transversalPart_transversal]
        simp
  | inv_of a ha =>
    obtain ⟨h, hr, hx⟩ := ha
    refine ⟨h⁻¹, ?_, ?_⟩
    · rw [map_inv (schreierMap S), map_inv (labelDecomposition S), SemidirectProduct.inv_right,
        hr]
      rfl
    · rw [map_inv (schreierMap S), map_inv (labelDecomposition S), SemidirectProduct.inv_left, hr,
        ← Subgroup.coe_inv, schreierRewriting_labelShift, map_inv (schreierRewriting S)]
      conv_lhs => rw [hx]
      rw [map_inv (kernelHom S)]
      group
  | mul x y hx hy =>
    obtain ⟨h, hr, hxe⟩ := hx
    obtain ⟨h', hr', hye⟩ := hy
    refine ⟨h * h', ?_, ?_⟩
    · rw [map_mul (schreierMap S), map_mul (labelDecomposition S), SemidirectProduct.mul_right,
        hr, hr']
      rfl
    · rw [map_mul (schreierMap S), map_mul (labelDecomposition S), SemidirectProduct.mul_left, hr,
        map_mul (schreierRewriting S), schreierRewriting_labelShift, map_mul (kernelHom S)]
      conv_lhs => rw [hxe, hye]
      group

theorem schreierMap_injective : Function.Injective (schreierMap S) := by
  intro x y hxy
  obtain ⟨h, hr, hx⟩ := schreierMap_normalForm S x
  obtain ⟨h', hr', hy⟩ := schreierMap_normalForm S y
  have e : h = h' := by
    apply Subtype.ext
    rw [← hr, ← hr', hxy]
  rw [hx, hy, hxy, e]

theorem inr_mem_range_schreierMap (e : FreeGroup (Fin 2)) :
    (Monoid.Coprod.inr e : ExtendedGroup S) ∈ (schreierMap S).range := by
  have h : (Monoid.Coprod.inr : FreeGroup (Fin 2) →* ExtendedGroup S) =
      (schreierMap S).comp (FreeGroup.map fun i =>
        Sum.inr ((⟨1, one_mem_rightTransversal S⟩ : rightTransversal S), i)) :=
    FreeGroup.ext_hom _ _ fun i => by simp [schreierMap_of_inr]
  exact ⟨_, (DFunLike.congr_fun h e).symm⟩

theorem baseInclusion_mem_range_schreierMap {g : S.G} (hg : g ∈ S.H) :
    baseInclusion S g ∈ (schreierMap S).range :=
  ⟨kernelHom S ⟨g, hg⟩, schreierMap_kernelHom S ⟨g, hg⟩⟩

theorem conj_mem_range_schreierMap (g : S.G) (x : FreeGroup (SchreierBasis S)) :
    baseInclusion S g * schreierMap S x * (baseInclusion S g)⁻¹ ∈ (schreierMap S).range := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of a =>
    rcases a with a | x
    · rw [schreierMap_of_inl, ← map_inv, ← map_mul, ← map_mul]
      refine baseInclusion_mem_range_schreierMap S ?_
      exact (inferInstance : S.H.Normal).conj_mem _ (Subtype.prop _) g
    · set hT := isComplement_rightTransversal S
      refine ⟨kernelHom S (cosetPart hT (g * x.1)) *
        FreeGroup.of (Sum.inr (transversalPart hT (g * x.1), x.2)) *
          (kernelHom S (cosetPart hT (g * x.1)))⁻¹, ?_⟩
      have key : baseInclusion S (cosetPart hT (g * x.1)) *
          baseInclusion S (transversalPart hT (g * x.1)) =
            baseInclusion S g * baseInclusion S x.1 := by
        rw [← map_mul, cosetPart_mul_transversalPart, map_mul]
      rw [map_mul, map_mul, map_inv, schreierMap_kernelHom, schreierMap_of_inr, schreierMap_of_inr]
      calc _ = (baseInclusion S (cosetPart hT (g * x.1)) *
            baseInclusion S (transversalPart hT (g * x.1))) *
              Monoid.Coprod.inr (FreeGroup.of x.2) *
            (baseInclusion S (cosetPart hT (g * x.1)) *
              baseInclusion S (transversalPart hT (g * x.1)))⁻¹ := by group
        _ = (baseInclusion S g * baseInclusion S x.1) * Monoid.Coprod.inr (FreeGroup.of x.2) *
            (baseInclusion S g * baseInclusion S x.1)⁻¹ := by rw [key]
        _ = _ := by group
  | inv_of a ha =>
    have e : baseInclusion S g * schreierMap S (FreeGroup.of a)⁻¹ * (baseInclusion S g)⁻¹ =
        (baseInclusion S g * schreierMap S (FreeGroup.of a) * (baseInclusion S g)⁻¹)⁻¹ := by
      rw [map_inv]
      group
    rw [e]
    exact inv_mem ha
  | mul x y hx hy =>
    have e : baseInclusion S g * schreierMap S (x * y) * (baseInclusion S g)⁻¹ =
        (baseInclusion S g * schreierMap S x * (baseInclusion S g)⁻¹) *
          (baseInclusion S g * schreierMap S y * (baseInclusion S g)⁻¹) := by
      rw [map_mul]
      group
    rw [e]
    exact mul_mem hx hy

theorem mul_inv_baseProjection_mem (d : ExtendedGroup S) :
    d * (baseInclusion S (baseProjection S d))⁻¹ ∈ (schreierMap S).range := by
  induction d using Monoid.Coprod.induction_on with
  | inl m =>
    have e : baseInclusion S (baseProjection S (Monoid.Coprod.inl m)) = Monoid.Coprod.inl m := by
      simp [baseProjection, baseInclusion]
    rw [e, mul_inv_cancel]
    exact one_mem _
  | inr e =>
    have e1 : baseProjection S (Monoid.Coprod.inr e) = 1 := by
      simp [baseProjection]
    rw [e1, map_one, inv_one, mul_one]
    exact inr_mem_range_schreierMap S e
  | mul x y hx hy =>
    obtain ⟨z, hz⟩ := hy
    have e : x * y * (baseInclusion S (baseProjection S (x * y)))⁻¹ =
        (x * (baseInclusion S (baseProjection S x))⁻¹) *
          (baseInclusion S (baseProjection S x) *
            (y * (baseInclusion S (baseProjection S y))⁻¹) *
              (baseInclusion S (baseProjection S x))⁻¹) := by
      rw [map_mul, map_mul]
      group
    rw [e, ← hz]
    exact mul_mem hx (conj_mem_range_schreierMap S _ z)

theorem positionEmbedding_mem_range_schreierMap (s : FreeGroup (Fin 2)) {h : S.G} (hh : h ∈ S.H) :
    positionEmbedding S s h ∈ (schreierMap S).range := by
  have e : baseProjection S (positionEmbedding S s h) = h :=
    DFunLike.congr_fun (baseProjection_comp_positionEmbedding S s) h
  have h1 := mul_inv_baseProjection_mem S (positionEmbedding S s h)
  rw [e] at h1
  have h2 := mul_mem h1 (baseInclusion_mem_range_schreierMap S hh)
  rwa [inv_mul_cancel_right] at h2

theorem baseProjection_schreierMap_mem (x : FreeGroup (SchreierBasis S)) :
    baseProjection S (schreierMap S x) ∈ S.H := by
  have e : (S.position.comp (baseProjection S)).comp (schreierMap S) = 1 :=
    FreeGroup.ext_hom _ _ fun a => by
      rcases a with a | x
      · have hm := ((positionKernelEquiv S).symm (FreeGroup.of a)).2
        simp only [MonoidHom.comp_apply, schreierMap_of_inl, baseProjection_baseInclusion,
          MonoidHom.one_apply]
        exact hm
      · simp [schreierMap_of_inr, baseProjection]
  exact DFunLike.congr_fun e x

end B0175
