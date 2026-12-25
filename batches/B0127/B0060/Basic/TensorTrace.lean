module

public import B0060.Basic.CopiesAlg

@[expose] public section

namespace B0060

open Statements
open scoped TensorProduct InnerProductSpace ComplexOrder
open UniformSpace

universe u v

section Bilinear

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

theorem continuous_tmul : Continuous fun p : H × K => p.1 ⊗ₜ[ℂ] p.2 := by
  have h : IsBoundedBilinearMap ℂ fun p : H × K => p.1 ⊗ₜ[ℂ] p.2 :=
    { add_left := fun x₁ x₂ y => TensorProduct.add_tmul x₁ x₂ y
      smul_left := fun c x y => (TensorProduct.smul_tmul' c x y).symm
      add_right := fun x y₁ y₂ => TensorProduct.tmul_add x y₁ y₂
      smul_right := fun c x y => TensorProduct.tmul_smul c x y
      bound := ⟨1, one_pos, fun x y => by rw [TensorProduct.norm_tmul, one_mul]⟩ }
  exact h.continuous

end Bilinear

variable {ℬ : Type u} {𝒟 : Type v} [CStarAlgebra ℬ] [CStarAlgebra 𝒟] [PartialOrder ℬ]
  [StarOrderedRing ℬ] [PartialOrder 𝒟] [StarOrderedRing 𝒟]

variable {f : ℬ →ₚ[ℂ] ℂ} {g : 𝒟 →ₚ[ℂ] ℂ}

theorem dense_span_mk : Dense (Submodule.span ℂ (Set.range fun p : ℬ × 𝒟 =>
    TensH.mk f g (gnsVec f p.1 ⊗ₜ[ℂ] gnsVec g p.2)) : Set (TensH f g)) := by
  set V := Submodule.span ℂ (Set.range fun p : ℬ × 𝒟 =>
    TensH.mk f g (gnsVec f p.1 ⊗ₜ[ℂ] gnsVec g p.2)) with hV
  have hVc : IsClosed (V.topologicalClosure : Set (TensH f g)) := V.isClosed_topologicalClosure
  have hΦ : Continuous fun p : f.GNS × g.GNS => TensH.mk f g (p.1 ⊗ₜ[ℂ] p.2) :=
    TensH.continuous_mk.comp continuous_tmul
  have h1 : ∀ h k, TensH.mk f g (h ⊗ₜ[ℂ] k) ∈ V.topologicalClosure := by
    have hpre : IsClosed ((fun p : f.GNS × g.GNS => TensH.mk f g (p.1 ⊗ₜ[ℂ] p.2)) ⁻¹'
        (V.topologicalClosure : Set (TensH f g))) := hVc.preimage hΦ
    have hdense : Dense (Set.range (gnsVec f) ×ˢ Set.range (gnsVec g)) :=
      denseRange_gnsVec.prod denseRange_gnsVec
    have hsub : Set.range (gnsVec f) ×ˢ Set.range (gnsVec g) ⊆
        (fun p : f.GNS × g.GNS => TensH.mk f g (p.1 ⊗ₜ[ℂ] p.2)) ⁻¹'
          (V.topologicalClosure : Set (TensH f g)) := by
      rintro ⟨_, _⟩ ⟨⟨b, rfl⟩, ⟨d, rfl⟩⟩
      exact V.le_topologicalClosure (Submodule.subset_span ⟨(b, d), rfl⟩)
    intro h k
    have hmem : (h, k) ∈ closure (Set.range (gnsVec f) ×ˢ Set.range (gnsVec g)) := by
      rw [hdense.closure_eq]
      exact Set.mem_univ _
    exact hpre.closure_subset_iff.mpr hsub hmem
  have h2 : ∀ x : f.GNS ⊗[ℂ] g.GNS, TensH.mk f g x ∈ V.topologicalClosure := by
    intro x
    induction x with
    | tmul h k => exact h1 h k
    | add x y hx hy =>
      have hadd : TensH.mk f g (x + y) = TensH.mk f g x + TensH.mk f g y :=
        Completion.coe_add x y
      rw [hadd]
      exact add_mem hx hy
  have hsubset : Set.range (TensH.mk f g) ⊆ (V.topologicalClosure : Set (TensH f g)) := by
    rintro _ ⟨x, rfl⟩
    exact h2 x
  have h3 : Dense (V.topologicalClosure : Set (TensH f g)) :=
    Dense.mono hsubset TensH.denseRange_mk
  rw [Submodule.topologicalClosure_coe] at h3
  exact h3.of_closure

variable (f g)

noncomputable def vecState : (TensH f g →L[ℂ] TensH f g) →L[ℂ] ℂ :=
  (innerSL ℂ (cyclicVec f g)) ∘L (ContinuousLinearMap.apply ℂ (TensH f g) (cyclicVec f g))

variable {f g}

theorem vecState_apply (T : TensH f g →L[ℂ] TensH f g) :
    vecState f g T = ⟪cyclicVec f g, T (cyclicVec f g)⟫_ℂ := rfl

theorem vecState_star_mul_self (T : TensH f g →L[ℂ] TensH f g) :
    vecState f g (star T * T) = ⟪T (cyclicVec f g), T (cyclicVec f g)⟫_ℂ := by
  rw [vecState_apply]
  change ⟪cyclicVec f g, star T (T (cyclicVec f g))⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem vecState_prod (b : ℬ) (d : 𝒟) :
    vecState f g (leftCopy f g b * rightCopy f g d) = f b * g d := by
  rw [vecState_apply]
  change ⟪cyclicVec f g, leftCopy f g b (rightCopy f g d (cyclicVec f g))⟫_ℂ = _
  rw [copies_cyclicVec, cyclicVec, TensH.inner_mk, TensorProduct.inner_tmul, inner_gnsVec,
    inner_gnsVec]
  simp only [star_one, one_mul]

theorem vecState_tracial_span (htf : ∀ a b, f (a * b) = f (b * a))
    (htg : ∀ a b, g (a * b) = g (b * a)) {X Y : TensH f g →L[ℂ] TensH f g}
    (hX : X ∈ copiesSpan f g) (hY : Y ∈ copiesSpan f g) :
    vecState f g (X * Y) = vecState f g (Y * X) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b, d⟩, rfl⟩ := hx
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨b', d'⟩, rfl⟩ := hy
      rw [prod_mul_prod, prod_mul_prod, vecState_prod, vecState_prod, htf, htg]
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, add_mul, map_add, map_add, hy, hz]
    | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hy]
  | zero => simp
  | add x z _ _ hx hz => rw [mul_add, add_mul, map_add, map_add, hx, hz]
  | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hx]

theorem mem_closure_copiesSpan {X : TensH f g →L[ℂ] TensH f g} (hX : X ∈ copiesAlg f g) :
    X ∈ closure (copiesSpan f g : Set (TensH f g →L[ℂ] TensH f g)) := by
  rw [copiesAlg, ← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at hX
  exact hX

theorem vecState_tracial (htf : ∀ a b, f (a * b) = f (b * a)) (htg : ∀ a b, g (a * b) = g (b * a))
    {X Y : TensH f g →L[ℂ] TensH f g} (hX : X ∈ copiesAlg f g) (hY : Y ∈ copiesAlg f g) :
    vecState f g (X * Y) = vecState f g (Y * X) := by
  have step : ∀ Y ∈ copiesSpan f g,
      ∀ X ∈ closure (copiesSpan f g : Set (TensH f g →L[ℂ] TensH f g)),
        vecState f g (X * Y) = vecState f g (Y * X) := by
    intro Y hY X hX
    have hcl : IsClosed
        {X : TensH f g →L[ℂ] TensH f g | vecState f g (X * Y) = vecState f g (Y * X)} :=
      isClosed_eq ((vecState f g).continuous.comp (continuous_mul_const Y))
        ((vecState f g).continuous.comp (continuous_const_mul Y))
    exact closure_minimal (fun X' hX' => vecState_tracial_span htf htg hX' hY) hcl hX
  have hcl : IsClosed
      {Y' : TensH f g →L[ℂ] TensH f g | vecState f g (X * Y') = vecState f g (Y' * X)} :=
    isClosed_eq ((vecState f g).continuous.comp (continuous_const_mul X))
      ((vecState f g).continuous.comp (continuous_mul_const X))
  exact closure_minimal (fun Y' hY' => step Y' hY' X (mem_closure_copiesSpan hX)) hcl
    (mem_closure_copiesSpan hY)

variable (f g)

noncomputable def productState : copiesAlg f g →ₗ[ℂ] ℂ where
  toFun T := vecState f g (T : TensH f g →L[ℂ] TensH f g)
  map_add' _ _ := map_add (vecState f g) _ _
  map_smul' _ _ := map_smul (vecState f g) _ _

variable {f g}

theorem inner_self_cyclic_star (htf : ∀ a b, f (a * b) = f (b * a))
    (htg : ∀ a b, g (a * b) = g (b * a)) {Y : TensH f g →L[ℂ] TensH f g}
    (hY : Y ∈ copiesAlg f g) :
    ⟪Y (cyclicVec f g), Y (cyclicVec f g)⟫_ℂ =
      ⟪star Y (cyclicVec f g), star Y (cyclicVec f g)⟫_ℂ := by
  rw [← vecState_star_mul_self, ← vecState_star_mul_self, star_star,
    vecState_tracial htf htg (star_mem hY) hY]

theorem productState_faithful_tracial (hf : f 1 = 1) (hg : g 1 = 1)
    (htf : ∀ a b, f (a * b) = f (b * a)) (htg : ∀ a b, g (a * b) = g (b * a)) :
    IsTracialState (productState f g) ∧ ∀ T, productState f g (star T * T) = 0 → T = 0 := by
  refine ⟨⟨?_, fun T => ?_, fun S T => ?_⟩, fun T hT => ?_⟩
  · show vecState f g 1 = 1
    rw [vecState_apply]
    change ⟪cyclicVec f g, cyclicVec f g⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, norm_cyclicVec hf hg]
    simp
  · show 0 ≤ vecState f g (star (T : TensH f g →L[ℂ] TensH f g) * T)
    rw [vecState_star_mul_self, inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow]
    exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)
  · exact vecState_tracial htf htg S.2 T.2
  · have hT' : vecState f g (star (T : TensH f g →L[ℂ] TensH f g) * T) = 0 := hT
    rw [vecState_star_mul_self, inner_self_eq_zero] at hT'
    have hS : ∀ S ∈ copiesAlg f g, (T : TensH f g →L[ℂ] TensH f g) (S (cyclicVec f g)) = 0 := by
      intro S hSm
      have hstar : star (T : TensH f g →L[ℂ] TensH f g) (cyclicVec f g) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ), ← inner_self_cyclic_star htf htg T.2, hT',
          inner_zero_left]
      have hmem : (T : TensH f g →L[ℂ] TensH f g) * S ∈ copiesAlg f g := mul_mem T.2 hSm
      have h1 := inner_self_cyclic_star htf htg hmem
      rw [star_mul] at h1
      change ⟪_, _⟫_ℂ = ⟪star S (star (T : TensH f g →L[ℂ] TensH f g) (cyclicVec f g)),
        star S (star (T : TensH f g →L[ℂ] TensH f g) (cyclicVec f g))⟫_ℂ at h1
      rw [hstar, map_zero, inner_zero_left, inner_self_eq_zero] at h1
      exact h1
    apply Subtype.ext
    show (T : TensH f g →L[ℂ] TensH f g) = 0
    refine ContinuousLinearMap.ext_on dense_span_mk ?_
    rintro _ ⟨⟨b, d⟩, rfl⟩
    show (T : TensH f g →L[ℂ] TensH f g) (TensH.mk f g (gnsVec f b ⊗ₜ[ℂ] gnsVec g d)) = 0
    rw [← copies_cyclicVec]
    exact hS _ (mul_mem (leftCopy_mem b) (rightCopy_mem d))

end B0060
