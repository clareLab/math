module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

namespace B0207

open scoped InnerProductSpace
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem commute_starProjection {K : Submodule ℂ H} [K.HasOrthogonalProjection] {T : H →L[ℂ] H}
    (h1 : ∀ x ∈ K, T x ∈ K) (h2 : ∀ x ∈ K, adjoint T x ∈ K) : Commute T K.starProjection := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, eq_comm]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h1 _ (K.starProjection_apply_mem x)) fun w hw => ?_
  rw [← map_sub, ← adjoint_inner_right, Submodule.starProjection_inner_eq_zero x _ (h2 w hw)]

omit [CompleteSpace H] in
theorem mapsTo_topologicalClosure_span {s : Set H} {T : H →L[ℂ] H}
    (h : ∀ y ∈ s, T y ∈ (Submodule.span ℂ s).topologicalClosure) :
    ∀ x ∈ (Submodule.span ℂ s).topologicalClosure,
      T x ∈ (Submodule.span ℂ s).topologicalClosure := by
  have hle : (Submodule.span ℂ s).topologicalClosure ≤
      (Submodule.span ℂ s).topologicalClosure.comap (T : H →ₗ[ℂ] H) :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 h)
      ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
  exact fun x hx => hle hx

def closedSpanRange (𝔖 𝔠 : Set (H →L[ℂ] H)) : Submodule ℂ H :=
  (Submodule.span ℂ {y | ∃ a ∈ 𝔖, ∃ c ∈ 𝔠, ∃ ζ, y = a (c ζ)}).topologicalClosure

instance (𝔖 𝔠 : Set (H →L[ℂ] H)) : CompleteSpace (closedSpanRange 𝔖 𝔠) := by
  have h : IsClosed (closedSpanRange 𝔖 𝔠 : Set H) := Submodule.isClosed_topologicalClosure _
  exact completeSpace_coe_iff_isComplete.2 h.isComplete

omit [CompleteSpace H] in
theorem mem_closedSpanRange {𝔖 𝔠 : Set (H →L[ℂ] H)} {a c : H →L[ℂ] H} (ha : a ∈ 𝔖)
    (hc : c ∈ 𝔠) (ζ : H) : a (c ζ) ∈ closedSpanRange 𝔖 𝔠 :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, c, hc, ζ, rfl⟩)

omit [CompleteSpace H] in
theorem mapsTo_closedSpanRange {𝔖 𝔠 : Set (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (h : ∀ a ∈ 𝔖, ∀ c ∈ 𝔠, ∀ ζ, T (a (c ζ)) ∈ closedSpanRange 𝔖 𝔠) :
    ∀ x ∈ closedSpanRange 𝔖 𝔠, T x ∈ closedSpanRange 𝔖 𝔠 :=
  mapsTo_topologicalClosure_span (by
    rintro _ ⟨a, ha, c, hc, ζ, rfl⟩
    exact h a ha c hc ζ)

omit [CompleteSpace H] in
theorem closedSpanRange_mono {𝔖 𝔠 𝔠' : Set (H →L[ℂ] H)}
    (h : 𝔠 ⊆ Submodule.span ℂ 𝔠') : closedSpanRange 𝔖 𝔠 ≤ closedSpanRange 𝔖 𝔠' := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨a, ha, c, hc, ζ, rfl⟩
  have hle : Submodule.span ℂ 𝔠' ≤ (closedSpanRange 𝔖 𝔠').comap
      ((a.comp (ContinuousLinearMap.apply ℂ H ζ)) : (H →L[ℂ] H) →ₗ[ℂ] H) :=
    Submodule.span_le.2 fun c' hc' => mem_closedSpanRange ha hc' ζ
  exact hle (h hc)

theorem starProjection_mul_eq_zero_of_inner {𝔖 𝔠 : Set (H →L[ℂ] H)} {K : H →L[ℂ] H}
    (h : ∀ a ∈ 𝔖, ∀ c ∈ 𝔠, ∀ ζ x, ⟪a (c ζ), K x⟫_ℂ = 0) :
    (closedSpanRange 𝔖 𝔠).starProjection * K = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, zero_apply, Submodule.starProjection_apply_eq_zero_iff]
  have hle : closedSpanRange 𝔖 𝔠 ≤ (ℂ ∙ K x)ᗮ :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by
      rintro _ ⟨a, ha, c, hc, ζ, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
        (inner_eq_zero_symm.1 (h a ha c hc ζ x))))
      (Submodule.isClosed_orthogonal _)
  rw [Submodule.mem_orthogonal]
  exact fun u hu => inner_eq_zero_symm.1
    (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hu))

theorem inner_eq_zero_of_starProjection_mul_eq_zero {𝔖 𝔠 : Set (H →L[ℂ] H)} {K : H →L[ℂ] H}
    (h : (closedSpanRange 𝔖 𝔠).starProjection * K = 0) {y : H}
    (hy : y ∈ closedSpanRange 𝔖 𝔠) (x : H) : ⟪y, K x⟫_ℂ = 0 := by
  have hx : (closedSpanRange 𝔖 𝔠).starProjection (K x) = 0 := by
    rw [← mul_apply_eq_comp, h, zero_apply]
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal] at hx
  exact hx y hy

theorem starProjection_mul_eq_zero_of_forall {𝔖 𝔠 : Set (H →L[ℂ] H)} {K : H →L[ℂ] H}
    (h : ∀ c ∈ 𝔠, (closedSpanRange 𝔖 {c}).starProjection * K = 0) :
    (closedSpanRange 𝔖 𝔠).starProjection * K = 0 :=
  starProjection_mul_eq_zero_of_inner fun _ ha c hc ζ x =>
    inner_eq_zero_of_starProjection_mul_eq_zero (h c hc) (mem_closedSpanRange ha rfl ζ) x

omit [CompleteSpace H] in
theorem starProjection_mul_eq_zero_of_le {V W : Submodule ℂ H} [V.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (hVW : V ≤ W) {K : H →L[ℂ] H} (h : W.starProjection * K = 0) :
    V.starProjection * K = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hx : W.starProjection (K x) = 0 := by rw [← mul_apply_eq_comp, h, zero_apply]
  rw [Submodule.starProjection_apply_eq_zero_iff] at hx
  rw [mul_apply_eq_comp, zero_apply, Submodule.starProjection_apply_eq_zero_iff]
  exact Submodule.orthogonal_le hVW hx

variable (𝔄 : StarSubalgebra ℂ (H →L[ℂ] H)) {𝔠 : Set (H →L[ℂ] H)}

theorem commute_starProjection_closedSpanRange_of_mem {T : H →L[ℂ] H} (hT : T ∈ 𝔄) :
    Commute T (closedSpanRange 𝔄 𝔠).starProjection := by
  refine commute_starProjection (mapsTo_closedSpanRange fun a ha c hc ζ => ?_)
    (mapsTo_closedSpanRange fun a ha c hc ζ => ?_)
  · exact mem_closedSpanRange (mul_mem hT ha) hc ζ
  · have h := mem_closedSpanRange (mul_mem (star_mem hT) ha) hc ζ
    rwa [mul_apply_eq_comp, star_eq_adjoint] at h

theorem star_mem_centralizer {T : H →L[ℂ] H}
    (hT : T ∈ Set.centralizer (𝔄 : Set (H →L[ℂ] H))) :
    star T ∈ Set.centralizer (𝔄 : Set (H →L[ℂ] H)) := fun m hm => by
  have h := hT (star m) (star_mem hm)
  calc m * star T = star (T * star m) := by rw [star_mul, star_star]
    _ = star (star m * T) := by rw [h]
    _ = star T * m := by rw [star_mul, star_star]

theorem apply_mul_apply_of_mem_centralizer {T : H →L[ℂ] H}
    (hT : T ∈ Set.centralizer (𝔄 : Set (H →L[ℂ] H))) {a c : H →L[ℂ] H} (ha : a ∈ 𝔄)
    (hc : c ∈ 𝔄) (ζ : H) : T (a (c ζ)) = a (c (T ζ)) := by
  rw [← mul_apply_eq_comp T a, ← hT a ha, mul_apply_eq_comp, ← mul_apply_eq_comp T c,
    ← hT c hc, mul_apply_eq_comp]

theorem commute_starProjection_closedSpanRange_of_mem_centralizer (h𝔠 : 𝔠 ⊆ 𝔄)
    {T : H →L[ℂ] H} (hT : T ∈ Set.centralizer (𝔄 : Set (H →L[ℂ] H))) :
    Commute T (closedSpanRange 𝔄 𝔠).starProjection := by
  refine commute_starProjection (mapsTo_closedSpanRange fun a ha c hc ζ => ?_)
    (mapsTo_closedSpanRange fun a ha c hc ζ => ?_)
  · rw [apply_mul_apply_of_mem_centralizer 𝔄 hT ha (h𝔠 hc)]
    exact mem_closedSpanRange ha hc _
  · rw [← star_eq_adjoint,
      apply_mul_apply_of_mem_centralizer 𝔄 (star_mem_centralizer 𝔄 hT) ha (h𝔠 hc)]
    exact mem_closedSpanRange ha hc _

theorem starProjection_mul_eq_zero_of_star_mul {K : H →L[ℂ] H}
    (hK : K ∈ Set.centralizer (𝔄 : Set (H →L[ℂ] H))) (h : ∀ c ∈ 𝔠, star c * K = 0) :
    (closedSpanRange 𝔄 𝔠).starProjection * K = 0 := by
  refine starProjection_mul_eq_zero_of_inner fun a ha c hc ζ x => ?_
  rw [← adjoint_inner_right, ← adjoint_inner_right, ← star_eq_adjoint, ← star_eq_adjoint,
    ← mul_apply_eq_comp (star a) K, hK (star a) (star_mem ha), mul_apply_eq_comp,
    ← mul_apply_eq_comp (star c) K, h c hc, zero_apply, inner_zero_right]

theorem one_sub_starProjection_mul_eq_zero {c : H →L[ℂ] H} (hc : c ∈ 𝔠) :
    (1 - (closedSpanRange 𝔄 𝔠).starProjection) * c = 0 := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  have hmem : c ζ ∈ closedSpanRange 𝔄 𝔠 := mem_closedSpanRange (one_mem 𝔄) hc ζ
  rw [sub_mul, one_mul, sub_apply, mul_apply_eq_comp,
    Submodule.starProjection_eq_self_iff.2 hmem, sub_self, zero_apply]

theorem mul_one_sub_starProjection_eq_zero (h𝔠 : 𝔠 ⊆ 𝔄) {c : H →L[ℂ] H} (hc : c ∈ 𝔠) :
    c * (1 - (closedSpanRange 𝔄 𝔠).starProjection) = 0 := by
  have h := one_sub_starProjection_mul_eq_zero 𝔄 hc
  rw [sub_mul, one_mul] at h
  rw [mul_sub, mul_one, (commute_starProjection_closedSpanRange_of_mem 𝔄 (h𝔠 hc)).eq, h]

end B0207
