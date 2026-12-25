module

public import B0108.Cocycle.L2
public import B0108.Cocycle.Basic

@[expose] public section

open MeasureTheory Filter Topology

namespace B0108

open B0039

noncomputable section

namespace L2Map

theorem measurable_action {Λ Ω Y : Type*} [Group Λ] [Countable Λ] [MeasurableSpace Λ]
    [DiscreteMeasurableSpace Λ] [MeasurableSpace Ω] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (ρ : Λ →* (Y ≃ᵢ Y)) {f : Ω → Y}
    (hf : Measurable f) {a : Ω → Λ} (ha : Measurable a) : Measurable fun x => ρ (a x) (f x) := by
  have h : Measurable fun p : Y × Λ => ρ p.2 p.1 :=
    measurable_from_prod_countable_left fun u => (ρ u).continuous.measurable
  exact h.comp (hf.prodMk ha)

variable {Γ Λ Ω : Type*} [Group Γ] [Group Λ] [Countable Λ] [MeasurableSpace Λ]
  [DiscreteMeasurableSpace Λ] [MeasurableSpace Ω] {μ : Measure Ω} [MulAction Γ Ω]
  [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ]
  {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {o : Y} (ρ : Λ →* (Y ≃ᵢ Y)) (α : Γ → Ω → Λ) (hα : ∀ g, Measurable (α g))
  (hint : ∀ g, Integrable (fun x => dist o (ρ (α g x) o) ^ 2) μ)

def actMap (g : Γ) (f : L2Map μ Y o) : L2Map μ Y o where
  toFun x := ρ (α g (g⁻¹ • x)) (f.toFun (g⁻¹ • x))
  measurable := measurable_action ρ (f.measurable.comp (measurable_const_smul g⁻¹))
    ((hα g).comp (measurable_const_smul g⁻¹))
  integrable := by
    have h1 : Integrable (fun x => dist (f.toFun (g⁻¹ • x)) o ^ 2) μ :=
      (measurePreserving_smul g⁻¹ μ).integrable_comp_of_integrable f.integrable
    have h2 : Integrable (fun x => dist o (ρ (α g (g⁻¹ • x)) o) ^ 2) μ :=
      (measurePreserving_smul g⁻¹ μ).integrable_comp_of_integrable (hint g)
    refine Integrable.mono' ((h1.const_mul 2).add (h2.const_mul 2))
      (((measurable_action ρ (f.measurable.comp (measurable_const_smul g⁻¹))
        ((hα g).comp (measurable_const_smul g⁻¹))).dist measurable_const).pow_const
          2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := sq_dist_le (ρ (α g (g⁻¹ • x)) (f.toFun (g⁻¹ • x))) (ρ (α g (g⁻¹ • x)) o) o
    rw [IsometryEquiv.dist_eq, dist_comm (ρ _ o) o] at h
    exact h

theorem actMap_toFun (g : Γ) (f : L2Map μ Y o) (x : Ω) :
    (actMap ρ α hα hint g f).toFun x = ρ (α g (g⁻¹ • x)) (f.toFun (g⁻¹ • x)) := rfl

theorem dist_actMap (g : Γ) (f f' : L2Map μ Y o) :
    dist (actMap ρ α hα hint g f) (actMap ρ α hα hint g f') = dist f f' := by
  rw [dist_def, dist_def]
  congr 1
  simp_rw [actMap_toFun, IsometryEquiv.dist_eq]
  exact (measurePreserving_smul g⁻¹ μ).integral_comp (measurableEmbedding_const_smul g⁻¹)
    (fun x => dist (f.toFun x) (f'.toFun x) ^ 2)

variable {α} in
theorem dist_actMap_one (hc : ∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x)
    (f : L2Map μ Y o) : dist (actMap ρ α hα hint 1 f) f = 0 := by
  refine dist_eq_zero_of_ae ?_
  filter_upwards [cocycle_one_ae hc] with x hx
  rw [actMap_toFun, inv_one, one_smul, hx, map_one]
  rfl

variable {α} in
theorem dist_actMap_mul (hc : ∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x)
    (g h : Γ) (f : L2Map μ Y o) :
    dist (actMap ρ α hα hint (g * h) f) (actMap ρ α hα hint g (actMap ρ α hα hint h f)) = 0 := by
  refine dist_eq_zero_of_ae ?_
  filter_upwards [ae_comp_smul (g * h)⁻¹ (hc g h)] with x hx
  have e1 : h • (g * h)⁻¹ • x = g⁻¹ • x := by
    rw [smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have e2 : (g * h)⁻¹ • x = h⁻¹ • g⁻¹ • x := by rw [mul_inv_rev, mul_smul]
  rw [actMap_toFun, actMap_toFun, actMap_toFun, hx, e1, map_mul, IsometryEquiv.mul_apply, e2]

def inducedMap (g : Γ) : SeparationQuotient (L2Map μ Y o) → SeparationQuotient (L2Map μ Y o) :=
  SeparationQuotient.lift (fun f => SeparationQuotient.mk (actMap ρ α hα hint g f))
    fun f f' h => by
      refine SeparationQuotient.mk_eq_mk.2 (Metric.inseparable_iff.2 ?_)
      rw [dist_actMap]
      exact Metric.inseparable_iff.1 h

theorem inducedMap_mk (g : Γ) (f : L2Map μ Y o) :
    inducedMap ρ α hα hint g (SeparationQuotient.mk f) =
      SeparationQuotient.mk (actMap ρ α hα hint g f) :=
  SeparationQuotient.lift_mk _ f

theorem dist_const_actMap_sq [IsFiniteMeasure μ] (g : Γ) :
    dist (const (μ := μ) o) (actMap ρ α hα hint g (const o)) ^ 2 =
      ∫ x, dist o (ρ (α g x) o) ^ 2 ∂μ := by
  rw [dist_sq]
  simp_rw [actMap_toFun, const_toFun]
  exact (measurePreserving_smul g⁻¹ μ).integral_comp (measurableEmbedding_const_smul g⁻¹)
    (fun y => dist o (ρ (α g y) o) ^ 2)

variable {α}
variable (hc : ∀ g₁ g₂, ∀ᵐ x ∂μ, α (g₁ * g₂) x = α g₁ (g₂ • x) * α g₂ x)

include hc

theorem inducedMap_one (a : SeparationQuotient (L2Map μ Y o)) :
    inducedMap ρ α hα hint 1 a = a := by
  obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk a
  rw [inducedMap_mk]
  exact SeparationQuotient.mk_eq_mk.2 (Metric.inseparable_iff.2 (dist_actMap_one ρ hα hint hc f))

theorem inducedMap_mul (g h : Γ) (a : SeparationQuotient (L2Map μ Y o)) :
    inducedMap ρ α hα hint (g * h) a = inducedMap ρ α hα hint g (inducedMap ρ α hα hint h a) := by
  obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk a
  rw [inducedMap_mk, inducedMap_mk, inducedMap_mk]
  exact SeparationQuotient.mk_eq_mk.2
    (Metric.inseparable_iff.2 (dist_actMap_mul ρ hα hint hc g h f))

def inducedIso (g : Γ) : SeparationQuotient (L2Map μ Y o) ≃ᵢ SeparationQuotient (L2Map μ Y o) where
  toFun := inducedMap ρ α hα hint g
  invFun := inducedMap ρ α hα hint g⁻¹
  left_inv a := by rw [← inducedMap_mul ρ hα hint hc, inv_mul_cancel, inducedMap_one ρ hα hint hc]
  right_inv a := by rw [← inducedMap_mul ρ hα hint hc, mul_inv_cancel, inducedMap_one ρ hα hint hc]
  isometry_toFun := Isometry.of_dist_eq fun a b => by
    obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk a
    obtain ⟨f', rfl⟩ := SeparationQuotient.surjective_mk b
    rw [inducedMap_mk, inducedMap_mk, SeparationQuotient.dist_mk, SeparationQuotient.dist_mk,
      dist_actMap]

def inducedHom : Γ →* (SeparationQuotient (L2Map μ Y o) ≃ᵢ SeparationQuotient (L2Map μ Y o)) where
  toFun := inducedIso ρ hα hint hc
  map_one' := IsometryEquiv.ext fun a => inducedMap_one ρ hα hint hc a
  map_mul' g h := IsometryEquiv.ext fun a => inducedMap_mul ρ hα hint hc g h a

theorem inducedHom_mk (g : Γ) (f : L2Map μ Y o) :
    inducedHom ρ hα hint hc g (SeparationQuotient.mk f) =
      SeparationQuotient.mk (actMap ρ α hα hint g f) :=
  inducedMap_mk ρ α hα hint g f

theorem ae_equivariant_of_fixed (f : L2Map μ Y o)
    (hfix : ∀ g, inducedHom ρ hα hint hc g (SeparationQuotient.mk f) = SeparationQuotient.mk f)
    (g : Γ) : ∀ᵐ x ∂μ, f.toFun (g • x) = ρ (α g x) (f.toFun x) := by
  have h1 : dist (actMap ρ α hα hint g⁻¹ f) f = 0 := by
    have h := hfix g⁻¹
    rw [inducedHom_mk] at h
    exact Metric.inseparable_iff.1 (SeparationQuotient.mk_eq_mk.1 h)
  filter_upwards [ae_eq_of_dist_eq_zero h1, cocycle_inv_ae hc g] with x hx hi
  rw [actMap_toFun, inv_inv, hi, map_inv] at hx
  rw [← hx, IsometryEquiv.apply_inv_self]

end L2Map

end

end B0108
