module

public import B0194.Analysis.Convolution
public import B0194.Analysis.RankNullity

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical
open ContinuousLinearMap

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem norm_starProjection_le_of_le {K K' : Submodule ℂ E} [K.HasOrthogonalProjection]
    [K'.HasOrthogonalProjection] (h : K ≤ K') (v : E) :
    ‖K.starProjection v‖ ≤ ‖K'.starProjection v‖ := by
  have h1 : K.starProjection v = K.starProjection (K'.starProjection v) := by
    have h2 : K.starProjection (v - K'.starProjection v) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact Submodule.orthogonal_le h (K'.sub_starProjection_mem_orthogonal v)
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  rw [h1]
  exact K.norm_starProjection_apply_le _

theorem orthogonal_topologicalClosure (V : Submodule ℂ E) :
    (V.topologicalClosure)ᗮ = Vᗮ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.triorthogonal_eq_orthogonal]

theorem starProjection_closure_sup {X Y : Submodule ℂ E} (h : X ≤ Yᗮ) (v : E) :
    (X ⊔ Y).topologicalClosure.starProjection v =
      X.topologicalClosure.starProjection v + Y.topologicalClosure.starProjection v := by
  have hYX : Y ≤ Xᗮ := fun y hy => (Submodule.mem_orthogonal _ _).2 fun x hx =>
    (Submodule.mem_orthogonal' _ _).1 (h hx) y hy
  have hYc : Y.topologicalClosure ≤ Xᗮ :=
    Y.topologicalClosure_minimal hYX (Submodule.isClosed_orthogonal X)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact add_mem
      (Submodule.topologicalClosure_mono le_sup_left
        (X.topologicalClosure.starProjection_apply_mem v))
      (Submodule.topologicalClosure_mono le_sup_right
        (Y.topologicalClosure.starProjection_apply_mem v))
  · intro w hw
    have hle : (X ⊔ Y).topologicalClosure ≤ LinearMap.ker (innerSL ℂ
        (v - (X.topologicalClosure.starProjection v +
          Y.topologicalClosure.starProjection v))).toLinearMap := by
      refine (X ⊔ Y).topologicalClosure_minimal ?_ (ContinuousLinearMap.isClosed_ker _)
      intro u hu
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      have hx0 : ⟪Y.topologicalClosure.starProjection v, x⟫_ℂ = 0 :=
        inner_eq_zero_symm.1 ((Submodule.mem_orthogonal _ _).1
          (hYc (Y.topologicalClosure.starProjection_apply_mem v)) x hx)
      have hy0 : ⟪X.topologicalClosure.starProjection v, y⟫_ℂ = 0 := by
        have hXc : X.topologicalClosure.starProjection v ∈ Yᗮ :=
          X.topologicalClosure_minimal h (Submodule.isClosed_orthogonal Y)
            (X.topologicalClosure.starProjection_apply_mem v)
        exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal _ _).1 hXc y hy)
      have h1 := X.topologicalClosure.starProjection_inner_eq_zero v x
        (X.le_topologicalClosure hx)
      have h2 := Y.topologicalClosure.starProjection_inner_eq_zero v y
        (Y.le_topologicalClosure hy)
      simp only [inner_add_right, inner_sub_left, inner_add_left] at h1 h2 ⊢
      linear_combination h1 + h2 - hx0 - hy0
    exact hle hw

theorem norm_sq_starProjection_closure_sup {X Y : Submodule ℂ E} (h : X ≤ Yᗮ) (v : E) :
    ‖(X ⊔ Y).topologicalClosure.starProjection v‖ ^ 2 =
      ‖X.topologicalClosure.starProjection v‖ ^ 2 +
        ‖Y.topologicalClosure.starProjection v‖ ^ 2 := by
  rw [starProjection_closure_sup h]
  have hXc : X.topologicalClosure.starProjection v ∈ Yᗮ :=
    X.topologicalClosure_minimal h (Submodule.isClosed_orthogonal Y)
      (X.topologicalClosure.starProjection_apply_mem v)
  have h0 : ⟪X.topologicalClosure.starProjection v, Y.topologicalClosure.starProjection v⟫_ℂ =
      0 := by
    have hYc : Y.topologicalClosure ≤ (Yᗮ)ᗮ :=
      Y.topologicalClosure_minimal Y.le_orthogonal_orthogonal
        (Submodule.isClosed_orthogonal _)
    exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal' _ _).1
      (hYc (Y.topologicalClosure.starProjection_apply_mem v)) _ hXc)
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  nlinarith [this]

end Hilbert

section Coordinates

variable {α β : Type*}

theorem l2Restrict_l2Extend (f : β → α) (hf : Function.Injective f) (w : L2 β) :
    l2Restrict f hf (l2Extend f hf w) = w :=
  lp.ext (funext fun b => by rw [l2Restrict_apply, l2Extend_apply_self])

theorem inner_l2Extend_right (f : β → α) (hf : Function.Injective f) (v : L2 α) (u : L2 β) :
    ⟪v, l2Extend f hf u⟫_ℂ = ⟪l2Restrict f hf v, u⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem norm_l2Extend (f : β → α) (hf : Function.Injective f) (u : L2 β) :
    ‖l2Extend f hf u‖ = ‖u‖ := by
  have h : ⟪l2Extend f hf u, l2Extend f hf u⟫_ℂ = ⟪u, u⟫_ℂ := by
    rw [inner_l2Extend_right, l2Restrict_l2Extend]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖l2Extend f hf u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem starProjection_closure_map_l2Extend (f : β → α) (hf : Function.Injective f)
    (V : Submodule ℂ (L2 β)) (v : L2 α) :
    (V.map (l2Extend f hf : L2 β →ₗ[ℂ] L2 α)).topologicalClosure.starProjection v =
      l2Extend f hf (V.topologicalClosure.starProjection (l2Restrict f hf v)) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine map_mem_closure (l2Extend f hf).continuous ?_ fun u hu => ⟨u, hu, rfl⟩
    rw [← Submodule.topologicalClosure_coe]
    exact V.topologicalClosure.starProjection_apply_mem _
  · intro w hw
    have hle : (V.map (l2Extend f hf : L2 β →ₗ[ℂ] L2 α)).topologicalClosure ≤
        LinearMap.ker (innerSL ℂ (v - l2Extend f hf
          (V.topologicalClosure.starProjection (l2Restrict f hf v)))).toLinearMap := by
      refine (V.map (l2Extend f hf : L2 β →ₗ[ℂ] L2 α)).topologicalClosure_minimal ?_
        (ContinuousLinearMap.isClosed_ker _)
      rintro _ ⟨u, hu, rfl⟩
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      rw [inner_l2Extend_right, map_sub, l2Restrict_l2Extend]
      exact V.topologicalClosure.starProjection_inner_eq_zero _ _ (V.le_topologicalClosure hu)
    exact hle hw

end Coordinates

variable {ι ι' G : Type*} [Group G]

theorem vnDim_mono [Fintype ι] {V W : Submodule ℂ (L2 (ι × G))} (h : V ≤ W) :
    vnDim V ≤ vnDim W :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _)
    (norm_starProjection_le_of_le (Submodule.topologicalClosure_mono h) _) 2

theorem vnDim_nonneg [Fintype ι] (V : Submodule ℂ (L2 (ι × G))) : 0 ≤ vnDim V :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vnDim_bot [Fintype ι] : vnDim (⊥ : Submodule ℂ (L2 (ι × G))) = 0 := by
  have h : (⊥ : Submodule ℂ (L2 (ι × G))).topologicalClosure = ⊥ :=
    IsClosed.submodule_topologicalClosure_eq (by simp)
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [starProjection_eq_of_eq h, Submodule.starProjection_bot]
  simp

theorem vnDim_top [Fintype ι] : vnDim (⊤ : Submodule ℂ (L2 (ι × G))) = Fintype.card ι := by
  have h : (⊤ : Submodule ℂ (L2 (ι × G))).topologicalClosure = ⊤ :=
    IsClosed.submodule_topologicalClosure_eq (by simp)
  have h1 : ∀ i : ι, ‖(⊤ : Submodule ℂ (L2 (ι × G))).topologicalClosure.starProjection
      (lp.single 2 (i, (1 : G)) 1)‖ ^ 2 = 1 := by
    intro i
    rw [starProjection_eq_of_eq h, Submodule.starProjection_top, ContinuousLinearMap.id_apply,
      lp.norm_single (by norm_num), norm_one, one_pow]
  rw [vnDim, Finset.sum_congr rfl fun i _ => h1 i]
  simp

theorem vnDim_closure [Fintype ι] (V : Submodule ℂ (L2 (ι × G))) :
    vnDim V.topologicalClosure = vnDim V :=
  Finset.sum_congr rfl fun i _ => by
    rw [starProjection_eq_of_eq (IsClosed.submodule_topologicalClosure_eq
      (Submodule.isClosed_topologicalClosure V))]

theorem vnDim_orthogonal [Fintype ι] (V : Submodule ℂ (L2 (ι × G))) :
    vnDim Vᗮ + vnDim V = Fintype.card ι := by
  have h1 : Vᗮ.topologicalClosure = (V.topologicalClosure)ᗮ := by
    rw [IsClosed.submodule_topologicalClosure_eq (Submodule.isClosed_orthogonal V),
      orthogonal_topologicalClosure]
  have h2 : ∀ i : ι, ‖Vᗮ.topologicalClosure.starProjection (lp.single 2 (i, (1 : G)) 1)‖ ^ 2 +
      ‖V.topologicalClosure.starProjection (lp.single 2 (i, (1 : G)) 1)‖ ^ 2 = 1 := by
    intro i
    rw [starProjection_eq_of_eq h1, add_comm,
      ← Submodule.norm_sq_eq_add_norm_sq_starProjection, lp.norm_single (by norm_num), norm_one,
      one_pow]
  rw [vnDim, vnDim, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h2 i]
  simp

theorem vnDim_sup [Fintype ι] {X Y : Submodule ℂ (L2 (ι × G))} (h : X ≤ Yᗮ) :
    vnDim (X ⊔ Y) = vnDim X + vnDim Y := by
  rw [vnDim, vnDim, vnDim, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => norm_sq_starProjection_closure_sup h _

def coordinateExtend (e : ι → ι') (he : Function.Injective e) : L2 (ι × G) →L[ℂ] L2 (ι' × G) :=
  l2Extend (fun p : ι × G => (e p.1, p.2)) fun _ _ h =>
    Prod.ext (he (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

def coordinateRestrict (e : ι → ι') (he : Function.Injective e) :
    L2 (ι' × G) →L[ℂ] L2 (ι × G) :=
  l2Restrict (fun p : ι × G => (e p.1, p.2)) fun _ _ h =>
    Prod.ext (he (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

theorem vnDim_map_coordinateExtend [Fintype ι] [Fintype ι'] (e : ι → ι')
    (he : Function.Injective e) (V : Submodule ℂ (L2 (ι × G))) :
    vnDim (V.map (coordinateExtend (G := G) e he : L2 (ι × G) →ₗ[ℂ] L2 (ι' × G))) = vnDim V := by
  have hf : Function.Injective fun p : ι × G => (e p.1, p.2) := fun _ _ h =>
    Prod.ext (he (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  have h1 : ∀ i' : ι',
      ‖(V.map (coordinateExtend (G := G) e he :
        L2 (ι × G) →ₗ[ℂ] L2 (ι' × G))).topologicalClosure.starProjection
          (lp.single 2 (i', (1 : G)) 1)‖ ^ 2 =
      ‖V.topologicalClosure.starProjection
        (l2Restrict (fun p : ι × G => (e p.1, p.2)) hf (lp.single 2 (i', (1 : G)) 1))‖ ^ 2 := by
    intro i'
    have h := congrArg (fun x => ‖x‖ ^ 2) (starProjection_closure_map_l2Extend
      (fun p : ι × G => (e p.1, p.2)) hf V (lp.single 2 (i', (1 : G)) 1))
    simp only [norm_l2Extend] at h
    exact h
  have h2 : ∀ i : ι, l2Restrict (fun p : ι × G => (e p.1, p.2)) hf
      (lp.single 2 (e i, (1 : G)) (1 : ℂ)) = lp.single 2 (i, (1 : G)) 1 :=
    fun i => l2Restrict_single (fun p : ι × G => (e p.1, p.2)) hf (i, 1)
  have h3 : ∀ i' : ι', i' ∉ Finset.univ.image e →
      l2Restrict (fun p : ι × G => (e p.1, p.2)) hf (lp.single 2 (i', (1 : G)) (1 : ℂ)) = 0 := by
    intro i' hi'
    refine l2Restrict_single_of_not_mem _ hf _ fun b hb => hi' ?_
    exact Finset.mem_image.2 ⟨b.1, Finset.mem_univ _, (Prod.ext_iff.1 hb).1⟩
  rw [vnDim, vnDim, Finset.sum_congr rfl fun i' _ => h1 i',
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun i' _ hi' => by
      rw [h3 i' hi', map_zero, norm_zero]
      norm_num,
    Finset.sum_image fun a _ b _ hab => he hab]
  exact Finset.sum_congr rfl fun i _ => by rw [h2 i]

end B0194
