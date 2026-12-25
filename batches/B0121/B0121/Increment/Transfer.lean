module

public import B0121.Increment.Support
public import B0121.Increment.Projection
public import B0121.Increment.Direction

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem supportFunction_smul {K : Set E} (hK : K.Nonempty) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    {ρ : ℝ} (hρ : 0 < ρ) (g : E) : supportFunction K (ρ • g) = ρ * supportFunction K g := by
  apply le_antisymm
  · refine supportFunction_le hK fun x hx ↦ ?_
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFunction hR hx g) hρ.le
  · rw [← le_div_iff₀' hρ]
    refine supportFunction_le hK fun x hx ↦ ?_
    rw [le_div_iff₀' hρ, ← real_inner_smul_right]
    exact inner_le_supportFunction hR hx _

theorem zero_mem_of_ball {K : Set E} {r : ℝ} (hr : 0 < r)
    (hball : ∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K) : (0 : E) ∈ K :=
  hball 0 (Submodule.zero_mem _) (by simpa using hr)

theorem mul_norm_le_supportFunction {K : Set E} {R r : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hr : 0 < r)
    (hball : ∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K) {v : E}
    (hv : v ∈ Submodule.span ℝ K) : r / 2 * ‖v‖ ≤ supportFunction K v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · have h0 := inner_le_supportFunction hR (zero_mem_of_ball hr hball) 0
    simpa using h0
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hw : (r / 2 / ‖v‖) • v ∈ K := by
      refine hball _ (Submodule.smul_mem _ _ hv) ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne']
      linarith
    have h1 := inner_le_supportFunction hR hw v
    have e : ⟪(r / 2 / ‖v‖) • v, v⟫ = r / 2 * ‖v‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    linarith

theorem supportFunction_orthogonalProjection [FiniteDimensional ℝ E] (L : Submodule ℝ E)
    {K : Set E} (hKL : K ⊆ L) (g : E) :
    supportFunction K (L.orthogonalProjectionOnto g : E) = supportFunction K g := by
  unfold supportFunction
  congr 1
  refine Set.image_congr fun x hx ↦ ?_
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := L) ⟨x, hKL hx⟩ g

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem increment_eq_lintegral (L : Submodule ℝ E) {K : Set E} (hK : K.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) (hKL : K ⊆ L) (p : E) :
    bodyIntrinsicVolume (convexHull ℝ (insert p K)) - bodyIntrinsicVolume K =
      √(2 * π) * (∫⁻ u, incrementDensity ‖p - L.subtypeₗᵢ (L.orthogonalProjectionOnto p)‖
        (L.orthogonalProjectionOnto p) (fun v : L ↦ supportFunction K v) u).toReal := by
  have hTS : ∀ (g : E) (t : L), ⟪L.orthogonalProjectionOnto g, t⟫ = ⟪g, L.subtypeₗᵢ t⟫ :=
    fun g t ↦ Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := L) t g
  have hF : Continuous fun v : L ↦ supportFunction K v :=
    (continuous_supportFunction hK hR).comp continuous_subtype_val
  rw [bodyIntrinsicVolume_insert_sub hK hR p]
  congr 1
  have e1 : ∀ g, max (⟪p, g⟫ - supportFunction K g) 0 =
      max (⟪p, g⟫ - supportFunction K (L.orthogonalProjectionOnto g : E)) 0 := by
    intro g
    rw [supportFunction_orthogonalProjection L hKL g]
  simp_rw [e1]
  rw [integral_max_inner_sub_of_adjoint L.orthogonalProjectionOnto L.subtypeₗᵢ hTS p hF]
  set z := ‖p - L.subtypeₗᵢ (L.orthogonalProjectionOnto p)‖
  set a : L := L.orthogonalProjectionOnto p
  have hc : Continuous fun q : L × ℝ ↦ max (z * q.2 + ⟪a, q.1⟫ - supportFunction K q.1) 0 :=
    (((continuous_const.mul continuous_snd).add (continuous_const.inner continuous_fst)).sub
      (hF.comp continuous_fst)).max continuous_const
  have hm : Measurable fun q : L × ℝ ↦
      ENNReal.ofReal (max (z * q.2 + ⟪a, q.1⟫ - supportFunction K q.1) 0) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (f := fun q : L × ℝ ↦ max (z * q.2 + ⟪a, q.1⟫ - supportFunction K q.1) 0)
    (ae_of_all _ fun q ↦ (le_max_right _ _ :
      (0 : ℝ) ≤ max (z * q.2 + ⟪a, q.1⟫ - supportFunction K q.1) 0))
    hc.aestronglyMeasurable, lintegral_stdGaussian_prod hm]
  rfl

end B0121
