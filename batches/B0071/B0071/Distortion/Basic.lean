module

public import B0071.Statements.Main
public import B0071.Gaussian.Product
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

theorem iInf_eq_of_forall_le {α : Type*} {B : Set α} {g : α → ℝ} {v : ℝ}
    (h1 : ∀ b ∈ B, v ≤ g b) (h2 : ∃ b ∈ B, g b = v) : ⨅ b : B, g b = v := by
  obtain ⟨b₀, hb₀, hv⟩ := h2
  have : Nonempty B := ⟨⟨b₀, hb₀⟩⟩
  refine le_antisymm ?_ (le_ciInf fun b ↦ h1 b b.2)
  rw [← hv]
  exact ciInf_le (f := fun b : B ↦ g b) ⟨v, by rintro _ ⟨⟨b, hb⟩, rfl⟩; exact h1 b hb⟩ ⟨b₀, hb₀⟩

theorem iInf_sq_norm_sub_eq {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {T : ℝ} (h1 : ∀ b ∈ B, ⟪x, b⟫ - ‖b‖ ^ 2 / 2 ≤ T)
    (h2 : ∃ b ∈ B, ⟪x, b⟫ - ‖b‖ ^ 2 / 2 = T) :
    ⨅ b : B, ‖x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖x‖ ^ 2 - 2 * T := by
  refine iInf_eq_of_forall_le (g := fun b ↦ ‖x - b‖ ^ 2) (fun b hb ↦ ?_) ?_
  · rw [norm_sub_sq_real]
    linarith [h1 b hb]
  · obtain ⟨b, hb, he⟩ := h2
    exact ⟨b, hb, by rw [norm_sub_sq_real]; linarith⟩

theorem iInf_sq_norm_sub_nonneg {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⨅ b : B, ‖x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
  Real.iInf_nonneg fun _ ↦ by positivity

theorem iInf_sq_norm_sub_le {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {b₀ : EuclideanSpace ℝ (Fin d)} (hb₀ : b₀ ∈ B) (x : EuclideanSpace ℝ (Fin d)) :
    ⨅ b : B, ‖x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ ‖x - b₀‖ ^ 2 :=
  ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; positivity⟩ (⟨b₀, hb₀⟩ : B)

theorem measurable_iInf_sq_norm_sub {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : B.Finite) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⨅ b : B, ‖x - (b : _)‖ ^ 2) := by
  have := hB.countable.to_subtype
  exact Measurable.iInf fun b ↦ by fun_prop

theorem integrable_sq_norm_sub {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - b‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine (((integrable_norm_pow_stdGaussian d 2).const_mul 2).add
    (integrable_const (2 * ‖b‖ ^ 2))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := norm_sub_le x b
  have h0 := pow_le_pow_left₀ (norm_nonneg (x - b)) h 2
  simp only [Pi.add_apply]
  nlinarith [norm_nonneg x, norm_nonneg b, sq_nonneg (‖x‖ - ‖b‖)]

theorem integrable_iInf_sq_norm_sub {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : B.Finite) (hne : B.Nonempty) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⨅ b : B, ‖x - (b : _)‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨b₀, hb₀⟩ := hne
  refine (integrable_sq_norm_sub b₀).mono' (measurable_iInf_sq_norm_sub hB).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (iInf_sq_norm_sub_nonneg B x)]
  exact iInf_sq_norm_sub_le hb₀ x

theorem distortion_eq_of_iInf_eq {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → ℝ} (hT : Integrable T (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (h : ∀ x, ⨅ b : B, ‖x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖x‖ ^ 2 - 2 * T x) :
    distortion B = d - 2 * ∫ x, T x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  unfold distortion
  simp_rw [h]
  rw [integral_sub (integrable_norm_pow_stdGaussian d 2) (hT.const_mul 2), integral_const_mul,
    integral_sq_norm_stdGaussian]

theorem iInf_union_singleton {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : B.Finite)
    (hne : B.Nonempty) (x y : EuclideanSpace ℝ (Fin d)) :
    ⨅ b : (B ∪ {y} : Set _), ‖x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      min (⨅ b : B, ‖x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2) (‖x - y‖ ^ 2) := by
  obtain ⟨b₀, hb₀, h₀⟩ : ∃ b₀ ∈ B, ‖x - b₀‖ ^ 2 = ⨅ b : B, ‖x - (b : _)‖ ^ 2 := by
    have := hB.to_subtype
    have := hne.to_subtype
    obtain ⟨⟨b, hb⟩, h⟩ := Nonempty.csInf_mem (range_nonempty fun b : B ↦ ‖x - (b : _)‖ ^ 2)
      (finite_range fun b : B ↦ ‖x - (b : _)‖ ^ 2)
    exact ⟨b, hb, h⟩
  refine iInf_eq_of_forall_le (g := fun b ↦ ‖x - b‖ ^ 2) (fun b hb ↦ ?_) ?_
  · rcases hb with hb | hb
    · exact (min_le_left _ _).trans (iInf_sq_norm_sub_le hb x)
    · rw [mem_singleton_iff.1 hb]
      exact min_le_right _ _
  · rcases le_total (⨅ b : B, ‖x - (b : _)‖ ^ 2) (‖x - y‖ ^ 2) with h | h
    · exact ⟨b₀, Or.inl hb₀, by rw [min_eq_left h, h₀]⟩
    · exact ⟨y, Or.inr rfl, by rw [min_eq_right h]⟩

theorem continuous_distortion_union_singleton {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : B.Finite) (hne : B.Nonempty) : Continuous (fun y ↦ distortion (B ∪ {y})) := by
  obtain ⟨b₀, hb₀⟩ := hne
  unfold distortion
  simp_rw [iInf_union_singleton hB ⟨b₀, hb₀⟩]
  refine continuous_of_dominated (bound := fun x ↦ ‖x - b₀‖ ^ 2) (fun y ↦ ?_)
    (fun y ↦ ae_of_all _ fun x ↦ ?_) (integrable_sq_norm_sub b₀) (ae_of_all _ fun x ↦ ?_)
  · exact ((measurable_iInf_sq_norm_sub hB).min (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (iInf_sq_norm_sub_nonneg B x) (by positivity))]
    exact (min_le_left _ _).trans (iInf_sq_norm_sub_le hb₀ x)
  · exact continuous_const.min (by fun_prop)

theorem exists_isMinOn_distortion_sphere {d : ℕ} (hd : 0 < d)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : B.Finite) (hne : B.Nonempty)
    (p : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s) :
    ∃ y₀ ∈ Metric.sphere p s,
      IsMinOn (fun y ↦ distortion (B ∪ {y})) (Metric.sphere p s) y₀ := by
  refine (isCompact_sphere p s).exists_isMinOn ⟨p + s • EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    (continuous_distortion_union_singleton hB hne).continuousOn
  rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_of_pos hs]

theorem integral_comp_linearIsometryEquiv {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f (Q x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  (⟨Q.continuous.measurable, stdGaussian_map Q⟩ :
    MeasurePreserving Q (stdGaussian _) (stdGaussian _)).integral_comp
    Q.toHomeomorph.measurableEmbedding f

theorem distortion_image_linearIsometryEquiv {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) : distortion (Q '' B) = distortion B := by
  unfold distortion
  have h : ∀ x, ⨅ b : (Q '' B), ‖x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
      ⨅ b : B, ‖Q.symm x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    intro x
    have hs : Function.Surjective (fun b : B ↦ (⟨Q b, mem_image_of_mem Q b.2⟩ : Q '' B)) := by
      rintro ⟨_, b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    rw [← hs.iInf_comp]
    congr 1
    funext b
    rw [← LinearIsometryEquiv.norm_map Q.symm (x - Q b), map_sub,
      LinearIsometryEquiv.symm_apply_apply]
  simp_rw [h]
  exact integral_comp_linearIsometryEquiv Q.symm
    (fun x ↦ ⨅ b : B, ‖x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2)

theorem exists_reflection {d : ℕ} {v w : EuclideanSpace ℝ (Fin d)} (h : ‖v‖ = ‖w‖) :
    ∃ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), Q v = w ∧
      ∀ x, ⟪x, v - w⟫ = 0 → Q x = x := by
  refine ⟨(ℝ ∙ (v - w))ᗮ.reflection, Submodule.reflection_sub h, fun x hx ↦ ?_⟩
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact hx

noncomputable def voronoiAffine {d : ℕ} (x b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, b⟫ - ‖b‖ ^ 2 / 2

theorem voronoiAffine_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) (r : ℝ) :
    voronoiAffine x (EuclideanSpace.single l r) = r * x l - r ^ 2 / 2 := by
  rw [voronoiAffine, EuclideanSpace.inner_single_right, PiLp.norm_single, Real.norm_eq_abs,
    sq_abs]
  simp

noncomputable def maxVoronoiAffine {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨆ b : B, voronoiAffine x b

theorem voronoiAffine_le_maxVoronoiAffine {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : B.Finite) (x : EuclideanSpace ℝ (Fin d)) {b : EuclideanSpace ℝ (Fin d)} (hb : b ∈ B) :
    voronoiAffine x b ≤ maxVoronoiAffine x B := by
  have := hB.to_subtype
  exact le_ciSup (f := fun c : B ↦ voronoiAffine x c) (Finite.bddAbove_range _) (⟨b, hb⟩ : B)

theorem maxVoronoiAffine_le {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} (hne : B.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} {T : ℝ} (h : ∀ b ∈ B, voronoiAffine x b ≤ T) :
    maxVoronoiAffine x B ≤ T := by
  have := hne.to_subtype
  exact ciSup_le fun b ↦ h b b.2

theorem exists_voronoiAffine_eq_maxVoronoiAffine {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : B.Finite) (hne : B.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ b ∈ B, voronoiAffine x b = maxVoronoiAffine x B := by
  have := hB.to_subtype
  have := hne.to_subtype
  obtain ⟨⟨b, hb⟩, h⟩ := exists_eq_ciSup_of_finite (f := fun b : B ↦ voronoiAffine x b)
  exact ⟨b, hb, h⟩

theorem maxVoronoiAffine_eq_of {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hB : B.Finite) (h1 : ∀ b ∈ B, voronoiAffine x b ≤ T)
    (h2 : ∃ b ∈ B, voronoiAffine x b = T) : maxVoronoiAffine x B = T := by
  obtain ⟨b, hb, rfl⟩ := h2
  exact le_antisymm (maxVoronoiAffine_le ⟨b, hb⟩ h1) (voronoiAffine_le_maxVoronoiAffine hB x hb)

theorem maxVoronoiAffine_union {d : ℕ} {B C : Set (EuclideanSpace ℝ (Fin d))} (hB : B.Finite)
    (hC : C.Finite) (hBne : B.Nonempty) (hCne : C.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    maxVoronoiAffine x (B ∪ C) = max (maxVoronoiAffine x B) (maxVoronoiAffine x C) := by
  refine maxVoronoiAffine_eq_of (hB.union hC) (fun b hb ↦ ?_) ?_
  · rcases hb with hb | hb
    · exact le_max_of_le_left (voronoiAffine_le_maxVoronoiAffine hB x hb)
    · exact le_max_of_le_right (voronoiAffine_le_maxVoronoiAffine hC x hb)
  · rcases le_total (maxVoronoiAffine x B) (maxVoronoiAffine x C) with h | h
    · obtain ⟨b, hb, he⟩ := exists_voronoiAffine_eq_maxVoronoiAffine hC hCne x
      exact ⟨b, Or.inr hb, by rw [he, max_eq_right h]⟩
    · obtain ⟨b, hb, he⟩ := exists_voronoiAffine_eq_maxVoronoiAffine hB hBne x
      exact ⟨b, Or.inl hb, by rw [he, max_eq_left h]⟩

theorem maxVoronoiAffine_singleton {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    maxVoronoiAffine x {y} = voronoiAffine x y :=
  maxVoronoiAffine_eq_of (finite_singleton y) (fun _ hb ↦ by rw [mem_singleton_iff.1 hb])
    ⟨y, rfl, rfl⟩

theorem maxVoronoiAffine_pair {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    maxVoronoiAffine x {y, z} = max (voronoiAffine x y) (voronoiAffine x z) := by
  rw [insert_eq, maxVoronoiAffine_union (finite_singleton y) (finite_singleton z)
    (singleton_nonempty y) (singleton_nonempty z), maxVoronoiAffine_singleton,
    maxVoronoiAffine_singleton]

theorem iInf_eq_maxVoronoiAffine {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : B.Finite)
    (hne : B.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    ⨅ b : B, ‖x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖x‖ ^ 2 - 2 * maxVoronoiAffine x B :=
  iInf_sq_norm_sub_eq (fun _ hb ↦ voronoiAffine_le_maxVoronoiAffine hB x hb)
    (exists_voronoiAffine_eq_maxVoronoiAffine hB hne x)

theorem integrable_maxVoronoiAffine {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : B.Finite) (hne : B.Nonempty) :
    Integrable (fun x ↦ maxVoronoiAffine x B) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h := ((integrable_norm_pow_stdGaussian d 2).sub
    (integrable_iInf_sq_norm_sub hB hne)).div_const 2
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.sub_apply]
  rw [iInf_eq_maxVoronoiAffine hB hne x]
  ring

theorem distortion_eq_maxVoronoiAffine {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : B.Finite) (hne : B.Nonempty) :
    distortion B = d - 2 * ∫ x, maxVoronoiAffine x B ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  distortion_eq_of_iInf_eq (integrable_maxVoronoiAffine hB hne) (iInf_eq_maxVoronoiAffine hB hne)

end B0071
