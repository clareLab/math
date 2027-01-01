module

public import B0194.Lattice.InducedSubspace
public import B0194.Rank.FellAbsorption
public import B0194.Rank.Cut
public import B0194.Rank.Subgroup

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical
open Matrix

section AmpliationMaps

variable {ι H : Type*} {d : ℕ}

theorem pair_injective (a : Fin d) : Function.Injective fun i : ι => (i, a) :=
  fun _ _ h => (Prod.ext_iff.1 h).1

def ampliationComponent (a : Fin d) : L2 ((ι × Fin d) × H) →L[ℂ] L2 (ι × H) :=
  coordinateRestrict (fun i : ι => (i, a)) (pair_injective a)

def ampliationInclusion (a : Fin d) : L2 (ι × H) →L[ℂ] L2 ((ι × Fin d) × H) :=
  coordinateExtend (fun i : ι => (i, a)) (pair_injective a)

theorem ampliationComponent_apply (a : Fin d) (x : L2 ((ι × Fin d) × H)) (i : ι) (h : H) :
    (ampliationComponent a x : ι × H → ℂ) (i, h) = (x : (ι × Fin d) × H → ℂ) ((i, a), h) :=
  rfl

theorem ampliationComponent_inclusion (a : Fin d) (v : L2 (ι × H)) :
    ampliationComponent a (ampliationInclusion (H := H) a v) = v := by
  unfold ampliationComponent ampliationInclusion coordinateRestrict coordinateExtend
  exact l2Restrict_l2Extend _ _ v

theorem ampliationComponent_inclusion_ne {a b : Fin d} (hab : b ≠ a) (v : L2 (ι × H)) :
    ampliationComponent b (ampliationInclusion (H := H) a v) = 0 := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, h⟩ := p
  show (ampliationInclusion (H := H) a v : (ι × Fin d) × H → ℂ) ((i, b), h) = 0
  unfold ampliationInclusion coordinateExtend
  exact l2Extend_apply_of_not_mem _ _ v _ fun q hq => hab (congrArg Prod.snd
    (congrArg Prod.fst hq)).symm

theorem inner_ampliationInclusion_left (a : Fin d) (v : L2 (ι × H))
    (x : L2 ((ι × Fin d) × H)) :
    ⟪ampliationInclusion a v, x⟫_ℂ = ⟪v, ampliationComponent a x⟫_ℂ := by
  unfold ampliationInclusion ampliationComponent coordinateExtend coordinateRestrict l2Extend
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem norm_ampliationInclusion (a : Fin d) (v : L2 (ι × H)) :
    ‖ampliationInclusion (H := H) a v‖ = ‖v‖ := by
  unfold ampliationInclusion coordinateExtend
  exact norm_l2Extend _ _ v

end AmpliationMaps

section Ampliation

variable {ι H : Type*} [Group H] {d : ℕ}

theorem ampliationInclusion_single (a : Fin d) (i : ι) :
    ampliationInclusion (H := H) a (lp.single 2 (i, 1) 1) = lp.single 2 ((i, a), 1) 1 := by
  unfold ampliationInclusion coordinateExtend
  exact l2Extend_single _ _ _ _

theorem ampliationComponent_rightTranslate (a : Fin d) (k : H) (x : L2 ((ι × Fin d) × H)) :
    ampliationComponent a (rightTranslate k x) = rightTranslate k (ampliationComponent a x) :=
  lp.ext (funext fun _ => rfl)

def ampliationSubmodule (d : ℕ) (Z : Submodule ℂ (L2 (ι × H))) :
    Submodule ℂ (L2 ((ι × Fin d) × H)) where
  carrier := {x | ∀ a : Fin d, ampliationComponent a x ∈ Z}
  add_mem' {x y} hx hy a := by
    rw [map_add]
    exact Z.add_mem (hx a) (hy a)
  zero_mem' a := by
    rw [map_zero]
    exact Z.zero_mem
  smul_mem' c x hx a := by
    rw [map_smul]
    exact Z.smul_mem c (hx a)

def ampliation (d : ℕ) (Z : InvariantSubspace ι H) : InvariantSubspace (ι × Fin d) H :=
  ⟨ampliationSubmodule d Z.1, by
    have e : (ampliationSubmodule d Z.1 : Set (L2 ((ι × Fin d) × H))) =
        ⋂ a : Fin d, (ampliationComponent a) ⁻¹' (Z.1 : Set (L2 (ι × H))) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
      rfl
    rw [e]
    exact isClosed_iInter fun a => Z.2.1.preimage (ampliationComponent a).continuous,
    fun k x hx a => by
      rw [ampliationComponent_rightTranslate]
      exact Z.2.2 k _ (hx a)⟩

theorem mem_ampliation {Z : InvariantSubspace ι H} {x : L2 ((ι × Fin d) × H)} :
    x ∈ (ampliation d Z).1 ↔ ∀ a : Fin d, ampliationComponent a x ∈ Z.1 :=
  Iff.rfl

theorem ampliationInclusion_mem {Z : InvariantSubspace ι H} (a : Fin d) {v : L2 (ι × H)}
    (hv : v ∈ Z.1) : ampliationInclusion a v ∈ (ampliation d Z).1 := by
  intro b
  by_cases hab : b = a
  · subst hab
    rw [ampliationComponent_inclusion]
    exact hv
  · rw [ampliationComponent_inclusion_ne hab]
    exact Z.1.zero_mem

theorem ampliation_mono {Z Z' : InvariantSubspace ι H} (h : Z ≤ Z') :
    ampliation d Z ≤ ampliation d Z' :=
  fun _ hx a => h (hx a)

theorem ampliation_inf (Z Z' : InvariantSubspace ι H) :
    ampliation d (Z ⊓ Z') = ampliation d Z ⊓ ampliation d Z' := by
  refine Subtype.ext ?_
  rw [InvariantSubspace.val_inf]
  ext x
  simp only [Submodule.mem_inf]
  show (∀ a, ampliationComponent a x ∈ (Z ⊓ Z').1) ↔
    (∀ a, ampliationComponent a x ∈ Z.1) ∧ ∀ a, ampliationComponent a x ∈ Z'.1
  simp only [InvariantSubspace.val_inf, Submodule.mem_inf, forall_and]

theorem ampliation_top : ampliation d (⊤ : InvariantSubspace ι H) = ⊤ := by
  refine top_le_iff.1 fun x _ a => ?_
  rw [InvariantSubspace.val_top]
  exact Submodule.mem_top

theorem starProjection_ampliation_single (Z : InvariantSubspace ι H) (i : ι) (a : Fin d) :
    (ampliation d Z).1.topologicalClosure.starProjection (lp.single 2 ((i, a), (1 : H)) 1) =
      ampliationInclusion a
        (Z.1.topologicalClosure.starProjection (lp.single 2 (i, (1 : H)) 1)) := by
  have : CompleteSpace (ampliation d Z).1 := (ampliation d Z).2.1.completeSpace_coe
  have : CompleteSpace Z.1 := Z.2.1.completeSpace_coe
  rw [starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq (ampliation d Z).2.1),
    starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq Z.2.1)]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ampliationInclusion_mem a (Z.1.starProjection_apply_mem _)
  · intro w hw
    rw [← ampliationInclusion_single a i, ← map_sub, inner_ampliationInclusion_left]
    exact Z.1.starProjection_inner_eq_zero _ _ (hw a)

theorem dim_ampliation [Fintype ι] (Z : InvariantSubspace ι H) :
    InvariantSubspace.dim (ampliation d Z) = d * InvariantSubspace.dim Z := by
  unfold InvariantSubspace.dim
  rw [vnDim_eq_sum, vnDim_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [starProjection_ampliation_single, norm_ampliationInclusion, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Ampliation

section FellImage

variable {ι H : Type*} [Group H] {d : ℕ}
  (U : H →* Matrix.GeneralLinearGroup (Fin d) ℂ) (hU : ∀ h, (U h).val ∈ unitaryGroup (Fin d) ℂ)

def fellMap : L2 ((ι × Fin d) × H) ≃ₗᵢ[ℂ] L2 ((ι × Fin d) × H) :=
  fellEquiv (fun h => (U h).val) hU

theorem fellMap_apply (x : L2 ((ι × Fin d) × H)) :
    (fellMap (ι := ι) U hU x : (ι × Fin d) × H → ℂ) = blockMulFun (fun h => (U h).val) x :=
  rfl

theorem rightTranslate_fellMap (k : H) (x : L2 ((ι × Fin d) × H)) :
    rightTranslate k (fellMap U hU x) =
      fellMap U hU (fellEquiv (fun _ => (U k).val) (fun _ => hU k) (rightTranslate k x)) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨⟨i, a⟩, g⟩ := p
  rw [rightTranslate_apply, fellMap_apply, fellMap_apply, fellEquiv_apply, blockMulFun_comp]
  unfold blockMulFun
  refine Finset.sum_congr rfl fun c _ => ?_
  change (U (g * k)).val a c * (x : (ι × Fin d) × H → ℂ) ((i, c), g * k) = _
  rw [map_mul, Units.val_mul]
  rfl

omit [Group H] in
theorem ampliationComponent_fellEquiv_const (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : M ∈ unitaryGroup (Fin d) ℂ) (x : L2 ((ι × Fin d) × H)) (a : Fin d) :
    ampliationComponent a (fellEquiv (fun _ : H => M) (fun _ => hM) x) =
      ∑ c, M a c • ampliationComponent c x := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, h⟩ := p
  rw [lp.coeFn_sum, Finset.sum_apply, ampliationComponent_apply, fellEquiv_apply]
  rfl

theorem fellEquiv_const_mem_ampliation {Z : InvariantSubspace ι H} (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : M ∈ unitaryGroup (Fin d) ℂ) {x : L2 ((ι × Fin d) × H)} (hx : x ∈ (ampliation d Z).1) :
    fellEquiv (fun _ : H => M) (fun _ => hM) x ∈ (ampliation d Z).1 := by
  intro a
  rw [ampliationComponent_fellEquiv_const]
  exact Z.1.sum_mem fun c _ => Z.1.smul_mem _ (hx c)

def fellImage (Z : InvariantSubspace ι H) : InvariantSubspace (ι × Fin d) H := by
  refine ⟨(ampliation d Z).1.map (fellMap (ι := ι) U hU).toLinearEquiv.toLinearMap, ?_, ?_⟩
  · rw [Submodule.map_coe]
    exact (fellMap (ι := ι) U hU).toHomeomorph.isClosedMap _ (ampliation d Z).2.1
  · rintro k _ ⟨x, hx, rfl⟩
    refine ⟨_, fellEquiv_const_mem_ampliation (U k).val (hU k) ((ampliation d Z).2.2 k x hx),
      ?_⟩
    exact (rightTranslate_fellMap U hU k x).symm

theorem mem_fellImage {Z : InvariantSubspace ι H} {x : L2 ((ι × Fin d) × H)} :
    x ∈ (fellImage U hU Z).1 ↔ (fellMap U hU).symm x ∈ (ampliation d Z).1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (fellMap U hU).symm (fellMap U hU y) ∈ _
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hy
  · intro hx
    exact ⟨_, hx, LinearIsometryEquiv.apply_symm_apply _ _⟩

theorem fellMap_mem_fellImage {Z : InvariantSubspace ι H} {y : L2 ((ι × Fin d) × H)}
    (hy : y ∈ (ampliation d Z).1) : fellMap U hU y ∈ (fellImage U hU Z).1 :=
  ⟨y, hy, rfl⟩

theorem fellImage_top : fellImage U hU (⊤ : InvariantSubspace ι H) = ⊤ := by
  refine top_le_iff.1 fun x _ => (mem_fellImage U hU).2 ?_
  rw [ampliation_top, InvariantSubspace.val_top]
  exact Submodule.mem_top

end FellImage

section SubspaceMaps

variable {ι ι' H : Type*} [Group H] [Fintype ι] [Fintype ι']

structure IsDimScalingInfHom (F : InvariantSubspace ι H → InvariantSubspace ι' H) (d : ℕ) :
    Prop where
  mono : Monotone F
  map_inf : ∀ a b, F (a ⊓ b) = F a ⊓ F b
  dim_map : ∀ a, InvariantSubspace.dim (F a) = d * InvariantSubspace.dim a

theorem isDimScalingInfHom_fellImage {d : ℕ} (U : H →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (hU : ∀ h, (U h).val ∈ unitaryGroup (Fin d) ℂ) :
    IsDimScalingInfHom (fellImage (ι := ι) U hU) d where
  mono _ _ h := Submodule.map_mono (ampliation_mono h)
  map_inf a b := by
    refine Subtype.ext ?_
    rw [InvariantSubspace.val_inf]
    ext x
    rw [Submodule.mem_inf, mem_fellImage, mem_fellImage, mem_fellImage, ampliation_inf,
      InvariantSubspace.val_inf, Submodule.mem_inf]
  dim_map a := by
    rw [← dim_ampliation]
    unfold InvariantSubspace.dim
    refine vnDim_map_linearIsometryEquiv (fellMap U hU) (fun p => ?_) _
    refine lp.ext ?_
    rw [fellMap_apply]
    exact blockMulFun_single _ (by rw [map_one, Units.val_one]) p.1 p.2

def normalizedIntersectionDim (F : InvariantSubspace ι H → InvariantSubspace ι' H) (d : ℕ)
    (W : InvariantSubspace ι' H) (Z : InvariantSubspace ι H) : ℝ :=
  InvariantSubspace.dim (W ⊓ F Z) / d

theorem IsDimScalingInfHom.isSelectionProblem
    {F : InvariantSubspace ι H → InvariantSubspace ι' H} {d : ℕ}
    (hF : IsDimScalingInfHom F d) (W : InvariantSubspace ι' H) :
    IsSelectionProblem InvariantSubspace.dim (normalizedIntersectionDim F d W) where
  dimension := InvariantSubspace.isDimension
  mono a b hab := div_le_div_of_nonneg_right
    (InvariantSubspace.isDimension.mono (inf_le_inf_left W (hF.mono hab))) (Nat.cast_nonneg d)
  supermodular a b := by
    have hD := InvariantSubspace.isDimension (ι := ι') (G := H)
    have h1 := hD.modular (W ⊓ F a) (W ⊓ F b)
    have h2 : (W ⊓ F a) ⊔ (W ⊓ F b) ≤ W ⊓ F (a ⊔ b) :=
      sup_le (inf_le_inf_left W (hF.mono le_sup_left)) (inf_le_inf_left W (hF.mono le_sup_right))
    have h3 : (W ⊓ F a) ⊓ (W ⊓ F b) = W ⊓ F (a ⊓ b) := by
      rw [hF.map_inf, inf_inf_inf_comm, inf_idem]
    have h4 := hD.mono h2
    rw [h3] at h1
    unfold normalizedIntersectionDim
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg d)
  sub_le a b hab := by
    have hD := InvariantSubspace.isDimension (ι := ι') (G := H)
    have h1 := hD.modular (W ⊓ F b) (F a)
    have h2 : (W ⊓ F b) ⊓ F a = W ⊓ F a := by rw [inf_assoc, inf_eq_right.2 (hF.mono hab)]
    have h3 : (W ⊓ F b) ⊔ F a ≤ F b := sup_le inf_le_right (hF.mono hab)
    have h4 := hD.mono h3
    rw [h2] at h1
    have h5 : InvariantSubspace.dim (W ⊓ F b) - InvariantSubspace.dim (W ⊓ F a) ≤
        d * (InvariantSubspace.dim b - InvariantSubspace.dim a) := by
      rw [mul_sub, ← hF.dim_map, ← hF.dim_map]
      linarith
    unfold normalizedIntersectionDim
    rw [← sub_div]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      rw [Nat.cast_zero, div_zero, sub_nonneg]
      exact InvariantSubspace.isDimension.mono hab
    · rw [div_le_iff₀ (by exact_mod_cast hd)]
      linarith

end SubspaceMaps

section MapComap

variable {ι κ H : Type*} [Group H]

def comapInv (T : L2 (ι × H) →L[ℂ] L2 (κ × H)) (hT : CommutesWithRightTranslations T)
    (Y : InvariantSubspace κ H) : InvariantSubspace ι H :=
  ⟨Y.1.comap (T : L2 (ι × H) →ₗ[ℂ] L2 (κ × H)), Y.2.1.preimage T.continuous, fun k x hx => by
    show T (rightTranslate k x) ∈ Y.1
    rw [hT]
    exact Y.2.2 k _ hx⟩

def mapInv (T : L2 (ι × H) →L[ℂ] L2 (κ × H)) (hT : CommutesWithRightTranslations T)
    (X : InvariantSubspace ι H) : InvariantSubspace κ H :=
  ⟨(X.1.map (T : L2 (ι × H) →ₗ[ℂ] L2 (κ × H))).topologicalClosure,
    Submodule.isClosed_topologicalClosure _, IsRightInvariant.closure (by
      rintro k _ ⟨x, hx, rfl⟩
      exact ⟨rightTranslate k x, X.2.2 k x hx, hT k x⟩)⟩

theorem map_mem_mapInv (T : L2 (ι × H) →L[ℂ] L2 (κ × H)) (hT : CommutesWithRightTranslations T)
    {X : InvariantSubspace ι H} {x : L2 (ι × H)} (hx : x ∈ X.1) : T x ∈ (mapInv T hT X).1 :=
  Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩

theorem mapInv_le_iff (T : L2 (ι × H) →L[ℂ] L2 (κ × H)) (hT : CommutesWithRightTranslations T)
    {X : InvariantSubspace ι H} {Y : InvariantSubspace κ H} :
    mapInv T hT X ≤ Y ↔ ∀ x ∈ X.1, T x ∈ Y.1 := by
  constructor
  · intro h x hx
    exact h (map_mem_mapInv T hT hx)
  · intro h
    refine Submodule.topologicalClosure_minimal _ ?_ Y.2.1
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

theorem topologicalClosure_sup_topologicalClosure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A B : Submodule ℂ E) :
    (A ⊔ B.topologicalClosure).topologicalClosure = (A ⊔ B).topologicalClosure := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (sup_le ?_ ?_)
      (Submodule.isClosed_topologicalClosure _)
    · exact le_sup_left.trans (Submodule.le_topologicalClosure _)
    · exact Submodule.topologicalClosure_mono le_sup_right
  · exact Submodule.topologicalClosure_mono (sup_le_sup_left (Submodule.le_topologicalClosure _) _)

variable [Fintype ι] [Fintype κ]

theorem dim_inf_comapInv_add_dim_sup_mapInv (T : L2 (ι × H) →L[ℂ] L2 (κ × H))
    (hT : CommutesWithRightTranslations T) (X : InvariantSubspace ι H)
    (Y : InvariantSubspace κ H) :
    InvariantSubspace.dim (X ⊓ comapInv T hT Y) + InvariantSubspace.dim (Y ⊔ mapInv T hT X) =
      InvariantSubspace.dim X + InvariantSubspace.dim Y := by
  have : CompleteSpace Y.1 := Y.2.1.completeSpace_coe
  set S : L2 (ι × H) →L[ℂ] L2 (κ × H) := Y.1ᗮ.starProjection ∘L T with hSdef
  have hS : CommutesWithRightTranslations S :=
    (starProjection_commutes Y.1ᗮ Y.2.2.orthogonal).comp hT
  have hker : S.ker ⊓ X.1 = (X ⊓ comapInv T hT Y).1 := by
    rw [InvariantSubspace.val_inf, inf_comm]
    congr 1
    ext x
    show Y.1ᗮ.starProjection (T x) = 0 ↔ T x ∈ Y.1
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  have hsup : Y.1 ⊔ X.1.map (T : L2 (ι × H) →ₗ[ℂ] L2 (κ × H)) =
      Y.1 ⊔ X.1.map (S : L2 (ι × H) →ₗ[ℂ] L2 (κ × H)) := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rintro _ ⟨x, hx, rfl⟩
      have e := Y.1.starProjection_add_starProjection_orthogonal (T x)
      change T x ∈ _
      rw [← e]
      exact Submodule.add_mem_sup (Y.1.starProjection_apply_mem _) ⟨x, hx, rfl⟩
    · refine sup_le le_sup_left ?_
      rintro _ ⟨x, hx, rfl⟩
      show Y.1ᗮ.starProjection (T x) ∈ _
      rw [Submodule.starProjection_orthogonal_val]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
        (Submodule.mem_sup_left (Y.1.starProjection_apply_mem _))
  have hle : X.1.map (S : L2 (ι × H) →ₗ[ℂ] L2 (κ × H)) ≤ Y.1ᗮ := by
    rintro _ ⟨x, -, rfl⟩
    exact Y.1ᗮ.starProjection_apply_mem _
  have h1 := vnDim_map_add_vnDim_ker_inf S hS X.1 X.2.1 X.2.2
  have h2 : InvariantSubspace.dim (Y ⊔ mapInv T hT X) =
      vnDim (X.1.map (S : L2 (ι × H) →ₗ[ℂ] L2 (κ × H))) + vnDim Y.1 := by
    unfold InvariantSubspace.dim
    rw [InvariantSubspace.val_sup]
    change vnDim (Y.1 ⊔ (X.1.map
      (T : L2 (ι × H) →ₗ[ℂ] L2 (κ × H))).topologicalClosure).topologicalClosure = _
    rw [topologicalClosure_sup_topologicalClosure, vnDim_closure, hsup, sup_comm]
    exact vnDim_sup hle
  rw [h2]
  unfold InvariantSubspace.dim
  rw [← hker]
  linarith

end MapComap

section Monotonicity

variable {ι κ ι' κ' H : Type*} [Group H] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {d : ℕ}

theorem IsDimScalingInfHom.map_greatestMaximizer_le
    {F1 : InvariantSubspace ι H → InvariantSubspace ι' H}
    {F2 : InvariantSubspace κ H → InvariantSubspace κ' H} (hF1 : IsDimScalingInfHom F1 d)
    (hF2 : IsDimScalingInfHom F2 d) (T : L2 (ι × H) →L[ℂ] L2 (κ × H))
    (hT : CommutesWithRightTranslations T)
    (T' : L2 (ι' × H) →L[ℂ] L2 (κ' × H)) (hT' : CommutesWithRightTranslations T')
    (ha : ∀ Z Y, (∀ z ∈ Z.1, T z ∈ Y.1) → ∀ x ∈ (F1 Z).1, T' x ∈ (F2 Y).1)
    (hb : ∀ Y x, x ∈ (F1 ⊤).1 → T' x ∈ (F2 Y).1 → x ∈ (F1 (comapInv T hT Y)).1)
    {W : InvariantSubspace ι' H} {W' : InvariantSubspace κ' H} (hW : ∀ x ∈ W.1, T' x ∈ W'.1)
    (t : ℝ) :
    ∀ z ∈ ((hF1.isSelectionProblem W).greatestMaximizer t).1,
      T z ∈ ((hF2.isSelectionProblem W').greatestMaximizer t).1 := by
  have hD1 := InvariantSubspace.isDimension (ι := ι') (G := H)
  have hD2 := InvariantSubspace.isDimension (ι := κ') (G := H)
  set P1 := hF1.isSelectionProblem W
  set P2 := hF2.isSelectionProblem W'
  set Z := P1.greatestMaximizer t
  set Z' := P2.greatestMaximizer t
  set Z₁ := Z ⊓ comapInv T hT Z'
  set Z₂ := Z' ⊔ mapInv T hT Z
  have hTZ : ∀ z ∈ Z.1, T z ∈ Z₂.1 := fun z hz =>
    (le_sup_right : mapInv T hT Z ≤ Z₂) (map_mem_mapInv T hT hz)
  have e1 := dim_inf_comapInv_add_dim_sup_mapInv T hT Z Z'
  set U := W ⊓ F1 Z
  set V' := W' ⊓ F2 Z'
  set B := mapInv T' hT' U
  have hBW : B ≤ W' := (mapInv_le_iff T' hT').2 fun x hx => hW x (by
    rw [InvariantSubspace.val_inf] at hx
    exact hx.1)
  have hBF : B ≤ F2 Z₂ := (mapInv_le_iff T' hT').2 fun x hx => ha Z Z₂ hTZ x (by
    rw [InvariantSubspace.val_inf] at hx
    exact hx.2)
  have hA : U ⊓ comapInv T' hT' (F2 Z') ≤ W ⊓ F1 Z₁ := by
    intro x hx
    rw [InvariantSubspace.val_inf, InvariantSubspace.val_inf] at hx
    rw [InvariantSubspace.val_inf, hF1.map_inf, InvariantSubspace.val_inf]
    exact ⟨hx.1.1, hx.1.2, hb Z' x (hF1.mono le_top hx.1.2) hx.2⟩
  have hB2 : V' ⊔ B ≤ W' ⊓ F2 Z₂ :=
    sup_le (inf_le_inf_left _ (hF2.mono le_sup_left)) (le_inf hBW hBF)
  have e2 := dim_inf_comapInv_add_dim_sup_mapInv T' hT' U (F2 Z')
  have e3 := hD2.modular (F2 Z') B
  have e4 := hD2.modular V' B
  have e5 : V' ⊓ B = F2 Z' ⊓ B := by
    show (W' ⊓ F2 Z') ⊓ B = F2 Z' ⊓ B
    rw [inf_comm W', inf_assoc, inf_eq_right.2 hBW]
  rw [e5] at e4
  have m1 := hD1.mono hA
  have m2 := hD2.mono hB2
  have hsum : InvariantSubspace.dim U + InvariantSubspace.dim V' ≤
      InvariantSubspace.dim (W ⊓ F1 Z₁) + InvariantSubspace.dim (W' ⊓ F2 Z₂) := by
    linarith
  have hval : normalizedIntersectionDim F1 d W Z + normalizedIntersectionDim F2 d W' Z' ≤
      normalizedIntersectionDim F1 d W Z₁ + normalizedIntersectionDim F2 d W' Z₂ := by
    unfold normalizedIntersectionDim
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg d)
  have o1 := P1.objective_le_greatestMaximizer t Z₁
  have key : objective InvariantSubspace.dim (normalizedIntersectionDim F2 d W') t Z' ≤
      objective InvariantSubspace.dim (normalizedIntersectionDim F2 d W') t Z₂ := by
    have e1' : t * InvariantSubspace.dim Z₁ + t * InvariantSubspace.dim Z₂ =
        t * InvariantSubspace.dim Z + t * InvariantSubspace.dim Z' := by
      rw [← mul_add, ← mul_add, e1]
    unfold objective at o1 ⊢
    linarith
  have hZ₂ : Z₂ ≤ Z' := P2.le_greatestMaximizer t Z₂ fun Z'' =>
    (P2.objective_le_greatestMaximizer t Z'').trans key
  exact fun z hz => hZ₂ (hTZ z hz)

end Monotonicity

section FellCompatibility

variable {ι κ H : Type*} [Group H] {d : ℕ}
  (U : H →* Matrix.GeneralLinearGroup (Fin d) ℂ) (hU : ∀ h, (U h).val ∈ unitaryGroup (Fin d) ℂ)
  {T : L2 (ι × H) →L[ℂ] L2 (κ × H)} {Tamp : L2 ((ι × Fin d) × H) →L[ℂ] L2 ((κ × Fin d) × H)}
  {T' : L2 ((ι × Fin d) × H) →L[ℂ] L2 ((κ × Fin d) × H)}
  (hamp : ∀ y a, ampliationComponent a (Tamp y) = T (ampliationComponent a y))
  (hT' : ∀ y, T' (fellMap U hU y) = fellMap U hU (Tamp y))
include hamp hT'

theorem fellImage_map_mem (Z : InvariantSubspace ι H) (Y : InvariantSubspace κ H)
    (hZY : ∀ z ∈ Z.1, T z ∈ Y.1) : ∀ x ∈ (fellImage U hU Z).1, T' x ∈ (fellImage U hU Y).1 := by
  rintro _ ⟨y, hy, rfl⟩
  show T' (fellMap U hU y) ∈ _
  rw [hT']
  refine fellMap_mem_fellImage U hU fun a => ?_
  rw [hamp]
  exact hZY _ (hy a)

theorem fellImage_comap_mem (hT : CommutesWithRightTranslations T) (Y : InvariantSubspace κ H)
    (x : L2 ((ι × Fin d) × H)) (hx : T' x ∈ (fellImage U hU Y).1) :
    x ∈ (fellImage U hU (comapInv T hT Y)).1 := by
  rw [mem_fellImage] at hx ⊢
  have e : T' x = fellMap U hU (Tamp ((fellMap U hU).symm x)) := by
    rw [← hT', LinearIsometryEquiv.apply_symm_apply]
  rw [e, LinearIsometryEquiv.symm_apply_apply] at hx
  intro a
  have h1 := hx a
  rw [hamp] at h1
  exact h1

end FellCompatibility

end B0194
