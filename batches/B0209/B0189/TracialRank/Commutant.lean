module

public import B0189.TracialRank.Representation
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

noncomputable section

namespace B0189

open Statements
open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap

instance isClosed_centralizer {B : Type} [CStarAlgebra B] (S : Set B) :
    IsClosed ((StarSubalgebra.centralizer ℂ S : StarSubalgebra ℂ B) : Set B) := by
  rw [StarSubalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem inner_self_nonneg_complex (x : H) : 0 ≤ ⟪x, x⟫_ℂ := by
  rw [Complex.le_def]
  exact ⟨by simpa using inner_self_nonneg (𝕜 := ℂ) (x := x),
    by simpa using (inner_self_im (𝕜 := ℂ) x).symm⟩

theorem inner_star_mul_self (T : H →L[ℂ] H) (ξ : H) :
    ⟪ξ, (star T * T) ξ⟫_ℂ = ⟪T ξ, T ξ⟫_ℂ := by
  rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]

section State

variable (S : Set (H →L[ℂ] H)) (ξ : H) (hξ : ⟪ξ, ξ⟫_ℂ = 1)
  (htr : ∀ T ∈ StarSubalgebra.centralizer ℂ S, ∀ U ∈ StarSubalgebra.centralizer ℂ S,
    ⟪ξ, (T * U) ξ⟫_ℂ = ⟪ξ, (U * T) ξ⟫_ℂ)

include hξ htr

def commutantState : TracialState (StarSubalgebra.centralizer ℂ S) where
  toLinearMap :=
    { toFun := fun T => ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ
      map_add' := fun T U => by
        change ⟪ξ, ((T : H →L[ℂ] H) + U) ξ⟫_ℂ = _
        rw [add_apply, inner_add_right]
      map_smul' := fun c T => by
        change ⟪ξ, (c • (T : H →L[ℂ] H)) ξ⟫_ℂ = _
        rw [smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_one := by
    change ⟪ξ, (1 : H →L[ℂ] H) ξ⟫_ℂ = 1
    rw [one_apply_eq_self, hξ]
  nonneg T := by
    change 0 ≤ ⟪ξ, (star (T : H →L[ℂ] H) * T) ξ⟫_ℂ
    rw [inner_star_mul_self]
    exact inner_self_nonneg_complex _
  map_mul_comm T U := htr T T.2 U U.2

theorem commutantState_apply (T : StarSubalgebra.centralizer ℂ S) :
    (commutantState S ξ hξ htr).toLinearMap T = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ := rfl

theorem inv_mem_relationTracialValues_of_centralizer {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : ι → ι → Prop} (Q : ι → H →L[ℂ] H) (hQS : ∀ v, Q v ∈ StarSubalgebra.centralizer ℂ S)
    (hQ : ∀ v, IsStarProjection (Q v)) (hR : ∀ v w, ¬ R v w → Q v * Q w = 0) {t : ℝ}
    (ht : 0 < t) (hle : ∀ v, t ≤ (⟪ξ, Q v ξ⟫_ℂ).re) : t⁻¹ ∈ relationTracialValues R :=
  inv_mem_relationTracialValues (commutantState S ξ hξ htr) (fun v => ⟨Q v, hQS v⟩)
    (fun v => ⟨Subtype.ext (hQ v).isIdempotentElem.eq, Subtype.ext (hQ v).isSelfAdjoint.star_eq⟩)
    (fun v w h => Subtype.ext (hR v w h)) ht hle

theorem re_add_le_one_of_centralizer {p q : H →L[ℂ] H}
    (hpS : p ∈ StarSubalgebra.centralizer ℂ S) (hqS : q ∈ StarSubalgebra.centralizer ℂ S)
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    (⟪ξ, p ξ⟫_ℂ).re + (⟪ξ, q ξ⟫_ℂ).re ≤ 1 := by
  have h := (commutantState S ξ hξ htr).re_le_one
    (p := (⟨p, hpS⟩ + ⟨q, hqS⟩ : StarSubalgebra.centralizer ℂ S))
    (IsStarProjection.add
      ⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint.star_eq⟩
      ⟨Subtype.ext hq.isIdempotentElem.eq, Subtype.ext hq.isSelfAdjoint.star_eq⟩
      (Subtype.ext hpq))
  rw [map_add, Complex.add_re, commutantState_apply, commutantState_apply] at h
  exact h

theorem re_le_re_of_centralizer {p q : H →L[ℂ] H}
    (hpS : p ∈ StarSubalgebra.centralizer ℂ S) (hqS : q ∈ StarSubalgebra.centralizer ℂ S)
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = q) :
    (⟪ξ, q ξ⟫_ℂ).re ≤ (⟪ξ, p ξ⟫_ℂ).re := by
  have hqp : q * p = q := by
    have := congrArg star hpq
    rwa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at this
  have hd : IsStarProjection (p - q) := by
    refine ⟨?_, hp.isSelfAdjoint.sub hq.isSelfAdjoint⟩
    change (p - q) * (p - q) = p - q
    rw [sub_mul, mul_sub, mul_sub, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, hpq, hqp]
    abel
  have h := (commutantState S ξ hξ htr).re_nonneg
    (p := (⟨p, hpS⟩ - ⟨q, hqS⟩ : StarSubalgebra.centralizer ℂ S))
    ⟨Subtype.ext hd.isIdempotentElem.eq, Subtype.ext hd.isSelfAdjoint.star_eq⟩
  rw [map_sub, Complex.sub_re, commutantState_apply, commutantState_apply] at h
  linarith

end State

section Supremum

variable {κ : Type} (Q : κ → H →L[ℂ] H)

def rangeSup : Submodule ℂ H := ⨆ i, LinearMap.range (Q i).toLinearMap

def rangeSupClosure : Submodule ℂ H := (rangeSup Q).topologicalClosure

instance : CompleteSpace (rangeSupClosure Q) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [CompleteSpace H] in
theorem apply_mem_rangeSup (i : κ) (x : H) : Q i x ∈ rangeSup Q :=
  Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ x)

omit [CompleteSpace H] in
theorem apply_mem_rangeSupClosure (i : κ) (x : H) : Q i x ∈ rangeSupClosure Q :=
  Submodule.le_topologicalClosure _ (apply_mem_rangeSup Q i x)

theorem starProjection_rangeSupClosure_mul (i : κ) :
    (rangeSupClosure Q).starProjection * Q i = Q i := by
  ext x
  rw [mul_apply_eq_comp]
  exact Submodule.starProjection_eq_self_iff.2 (apply_mem_rangeSupClosure Q i x)

omit [CompleteSpace H] in
theorem map_mem_rangeSupClosure {g : H →L[ℂ] H} (hg : ∀ i, g * Q i = Q i * g) {x : H}
    (hx : x ∈ rangeSupClosure Q) : g x ∈ rangeSupClosure Q := by
  have hle : rangeSup Q ≤ (rangeSup Q).comap g.toLinearMap := by
    refine iSup_le fun i => ?_
    intro z hz
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hz
    change g (Q i w) ∈ rangeSup Q
    rw [← mul_apply_eq_comp, hg i, mul_apply_eq_comp]
    exact apply_mem_rangeSup Q i _
  have hx' : x ∈ closure ((rangeSup Q : Submodule ℂ H) : Set H) := by
    rwa [← Submodule.topologicalClosure_coe]
  have hmaps : Set.MapsTo g (rangeSup Q : Set H) (rangeSup Q : Set H) := fun y hy => hle hy
  have h := map_mem_closure g.continuous hx' hmaps
  rwa [← Submodule.topologicalClosure_coe] at h

theorem mul_starProjection_comm {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {g : H →L[ℂ] H} (h1 : ∀ x ∈ K, g x ∈ K) (h2 : ∀ x ∈ K, star g x ∈ K) :
    g * K.starProjection = K.starProjection * g := by
  ext x
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  have hz : g (x - K.starProjection x) ∈ Kᗮ := by
    have hx := K.sub_starProjection_mem_orthogonal x
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    rw [← adjoint_inner_left, ← star_eq_adjoint]
    exact hx _ (h2 u hu)
  have h0 : K.starProjection (g (x - K.starProjection x)) = 0 := by
    rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.2 hz,
      Submodule.coe_zero]
  rw [map_sub, map_sub, Submodule.starProjection_eq_self_iff.2
    (h1 _ (K.starProjection_apply_mem x)), sub_eq_zero] at h0
  exact h0.symm

theorem starProjection_rangeSupClosure_mem {S : Set (H →L[ℂ] H)}
    (hQS : ∀ i, Q i ∈ StarSubalgebra.centralizer ℂ S) :
    (rangeSupClosure Q).starProjection ∈ StarSubalgebra.centralizer ℂ S := by
  rw [StarSubalgebra.mem_centralizer_iff]
  intro g hg
  have hc : ∀ i, g * Q i = Q i * g ∧ star g * Q i = Q i * star g :=
    fun i => (StarSubalgebra.mem_centralizer_iff ℂ).1 (hQS i) g hg
  have h1 : ∀ x ∈ rangeSupClosure Q, g x ∈ rangeSupClosure Q :=
    fun x hx => map_mem_rangeSupClosure Q (fun i => (hc i).1) hx
  have h2 : ∀ x ∈ rangeSupClosure Q, star g x ∈ rangeSupClosure Q :=
    fun x hx => map_mem_rangeSupClosure Q (fun i => (hc i).2) hx
  refine ⟨mul_starProjection_comm h1 h2, mul_starProjection_comm h2 ?_⟩
  simpa only [star_star] using h1

theorem rangeSupClosure_isOrtho {κ' : Type} {Q' : κ' → H →L[ℂ] H}
    (hQ : ∀ i, IsSelfAdjoint (Q i)) (h : ∀ i j, Q i * Q' j = 0) :
    rangeSupClosure Q ⟂ rangeSupClosure Q' := by
  have h0 : rangeSup Q ⟂ rangeSup Q' := by
    rw [rangeSup, Submodule.isOrtho_iSup_left]
    intro i
    rw [rangeSup, Submodule.isOrtho_iSup_right]
    intro j
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hu
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hv
    change ⟪Q i a, Q' j b⟫_ℂ = 0
    rw [← (hQ i).star_eq, star_eq_adjoint, adjoint_inner_left, ← mul_apply_eq_comp, h i j,
      zero_apply, inner_zero_right]
  have h1 : rangeSupClosure Q ≤ (rangeSup Q')ᗮ :=
    Submodule.topologicalClosure_minimal _ (Submodule.isOrtho_iff_le.1 h0)
      (Submodule.isClosed_orthogonal _)
  have h2 : rangeSup Q' ≤ (rangeSupClosure Q)ᗮ :=
    Submodule.isOrtho_iff_le.1 (Submodule.isOrtho_iff_le.2 h1).symm
  exact (Submodule.isOrtho_iff_le.2 (Submodule.topologicalClosure_minimal _ h2
    (Submodule.isClosed_orthogonal _))).symm

omit [CompleteSpace H] in
theorem starProjection_mul_eq_zero_of_isOrtho {K K' : Submodule ℂ H}
    [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection] (h : K ⟂ K') :
    K.starProjection * K'.starProjection = 0 :=
  h.starProjection_comp_starProjection

end Supremum

end B0189

end
