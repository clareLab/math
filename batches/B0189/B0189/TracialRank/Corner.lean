module

public import B0189.TracialRank.Commutant

@[expose] public section

noncomputable section

namespace B0189

open Statements
open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap

section Isometry

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (V : E →L[ℂ] H)

def compression (X : H →L[ℂ] H) : E →L[ℂ] E := adjoint V ∘L (X ∘L V)

def extendByZero (T : E →L[ℂ] E) : H →L[ℂ] H := V ∘L (T ∘L adjoint V)

def rangeProjection : H →L[ℂ] H := V ∘L adjoint V

theorem compression_apply (X : H →L[ℂ] H) (y : E) :
    compression V X y = adjoint V (X (V y)) := rfl

theorem extendByZero_apply (T : E →L[ℂ] E) (x : H) :
    extendByZero V T x = V (T (adjoint V x)) := rfl

theorem rangeProjection_apply (x : H) : rangeProjection V x = V (adjoint V x) := rfl

variable {V} (hV : adjoint V ∘L V = ContinuousLinearMap.id ℂ E)

include hV

theorem adjoint_apply_apply (y : E) : adjoint V (V y) = y := by
  have h := DFunLike.congr_fun hV y
  rwa [comp_apply, id_apply] at h

omit hV in
theorem apply_comm {X : H →L[ℂ] H} (hX : X * rangeProjection V = rangeProjection V * X)
    (x : H) : X (V (adjoint V x)) = V (adjoint V (X x)) := by
  have h := DFunLike.congr_fun hX x
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, rangeProjection_apply, rangeProjection_apply] at h

theorem apply_apply_mem {X : H →L[ℂ] H} (hX : X * rangeProjection V = rangeProjection V * X)
    (y : E) : V (adjoint V (X (V y))) = X (V y) := by
  rw [← apply_comm hX, adjoint_apply_apply hV]

theorem adjoint_apply_comm {X : H →L[ℂ] H} (hX : X * rangeProjection V = rangeProjection V * X)
    (x : H) : adjoint V (X x) = compression V X (adjoint V x) := by
  rw [compression_apply, apply_comm hX, adjoint_apply_apply hV]

theorem compression_mul (X Y : H →L[ℂ] H)
    (hY : Y * rangeProjection V = rangeProjection V * Y) :
    compression V (X * Y) = compression V X * compression V Y :=
  ContinuousLinearMap.ext fun y => by
    simp only [mul_apply_eq_comp, compression_apply]
    rw [apply_apply_mem hV hY]

theorem extendByZero_mul (T U : E →L[ℂ] E) :
    extendByZero V (T * U) = extendByZero V T * extendByZero V U :=
  ContinuousLinearMap.ext fun x => by
    simp only [mul_apply_eq_comp, extendByZero_apply, adjoint_apply_apply hV]

theorem extendByZero_compression {X : H →L[ℂ] H}
    (hX : X * rangeProjection V = rangeProjection V * X) :
    extendByZero V (compression V X) = X * rangeProjection V :=
  ContinuousLinearMap.ext fun x => by
    rw [extendByZero_apply, compression_apply, mul_apply_eq_comp, rangeProjection_apply,
      apply_apply_mem hV hX]

omit hV

theorem compression_star (X : H →L[ℂ] H) : compression V (star X) = star (compression V X) := by
  rw [star_eq_adjoint, star_eq_adjoint, compression, compression, adjoint_comp, adjoint_comp,
    adjoint_adjoint, comp_assoc]

theorem extendByZero_star (T : E →L[ℂ] E) :
    extendByZero V (star T) = star (extendByZero V T) := by
  rw [star_eq_adjoint, star_eq_adjoint, extendByZero, extendByZero, adjoint_comp, adjoint_comp,
    adjoint_adjoint, comp_assoc]

theorem compression_zero : compression V 0 = 0 :=
  ContinuousLinearMap.ext fun y => by simp [compression_apply]

theorem extendByZero_one : extendByZero V 1 = rangeProjection V :=
  ContinuousLinearMap.ext fun x => by
    rw [extendByZero_apply, one_apply_eq_self, rangeProjection_apply]

theorem extendByZero_add (T U : E →L[ℂ] E) :
    extendByZero V (T + U) = extendByZero V T + extendByZero V U :=
  ContinuousLinearMap.ext fun x => by
    simp only [extendByZero_apply, add_apply, map_add]

theorem extendByZero_smul (c : ℂ) (T : E →L[ℂ] E) :
    extendByZero V (c • T) = c • extendByZero V T :=
  ContinuousLinearMap.ext fun x => by
    simp only [extendByZero_apply, smul_apply, map_smul]

include hV

theorem extendByZero_mul_comm {T : E →L[ℂ] E} {g : H →L[ℂ] H}
    (hg : g * rangeProjection V = rangeProjection V * g)
    (hT : T * compression V g = compression V g * T) :
    extendByZero V T * g = g * extendByZero V T :=
  ContinuousLinearMap.ext fun x => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, extendByZero_apply, extendByZero_apply,
      adjoint_apply_comm hV hg, ← mul_apply_eq_comp T (compression V g), hT,
      mul_apply_eq_comp, compression_apply, apply_apply_mem hV hg]

theorem compression_mem_centralizer {S : Set (H →L[ℂ] H)}
    (hp : rangeProjection V ∈ StarSubalgebra.centralizer ℂ S) {X : H →L[ℂ] H}
    (hX : X ∈ StarSubalgebra.centralizer ℂ S)
    (hXp : X * rangeProjection V = rangeProjection V * X) :
    compression V X ∈ StarSubalgebra.centralizer ℂ (compression V '' S) := by
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨g, hg, rfl⟩
  have hgp := (StarSubalgebra.mem_centralizer_iff ℂ).1 hp g hg
  have hgX := (StarSubalgebra.mem_centralizer_iff ℂ).1 hX g hg
  have hgp1 : g * rangeProjection V = rangeProjection V * g := hgp.1
  have hgp2 : star g * rangeProjection V = rangeProjection V * star g := hgp.2
  rw [← compression_star, ← compression_mul hV _ _ hXp, ← compression_mul hV _ _ hgp1, hgX.1,
    ← compression_mul hV _ _ hXp, ← compression_mul hV _ _ hgp2, hgX.2]
  exact ⟨rfl, rfl⟩

theorem extendByZero_mem_centralizer {S : Set (H →L[ℂ] H)}
    (hp : rangeProjection V ∈ StarSubalgebra.centralizer ℂ S) {T : E →L[ℂ] E}
    (hT : T ∈ StarSubalgebra.centralizer ℂ (compression V '' S)) :
    extendByZero V T ∈ StarSubalgebra.centralizer ℂ S := by
  rw [StarSubalgebra.mem_centralizer_iff]
  intro g hg
  have hgp := (StarSubalgebra.mem_centralizer_iff ℂ).1 hp g hg
  have hTg := (StarSubalgebra.mem_centralizer_iff ℂ).1 hT (compression V g) ⟨g, hg, rfl⟩
  refine ⟨(extendByZero_mul_comm hV hgp.1 hTg.1.symm).symm,
    (extendByZero_mul_comm hV hgp.2 ?_).symm⟩
  rw [compression_star]
  exact hTg.2.symm

theorem isStarProjection_rangeProjection : IsStarProjection (rangeProjection V) := by
  refine ⟨ContinuousLinearMap.ext fun x => ?_, ?_⟩
  · rw [mul_apply_eq_comp, rangeProjection_apply, rangeProjection_apply, adjoint_apply_apply hV]
  · rw [IsSelfAdjoint, star_eq_adjoint, rangeProjection, adjoint_comp, adjoint_adjoint]

end Isometry

section Corner

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {V : E →L[ℂ] H}

abbrev cornerAlgebra (V : E →L[ℂ] H) (S : Set (H →L[ℂ] H)) : StarSubalgebra ℂ (E →L[ℂ] E) :=
  StarSubalgebra.centralizer ℂ (compression V '' S)

theorem inner_rangeProjection_eq_re (S : Set (H →L[ℂ] H)) (ξ : H) (hξ : ⟪ξ, ξ⟫_ℂ = 1)
    (htr : ∀ T ∈ StarSubalgebra.centralizer ℂ S, ∀ U ∈ StarSubalgebra.centralizer ℂ S,
      ⟪ξ, (T * U) ξ⟫_ℂ = ⟪ξ, (U * T) ξ⟫_ℂ)
    (hp : rangeProjection V ∈ StarSubalgebra.centralizer ℂ S)
    (hpP : IsStarProjection (rangeProjection V)) :
    ⟪ξ, rangeProjection V ξ⟫_ℂ = (((⟪ξ, rangeProjection V ξ⟫_ℂ).re : ℝ) : ℂ) := by
  have h := (commutantState S ξ hξ htr).apply_eq_re (p := ⟨rangeProjection V, hp⟩)
    ⟨Subtype.ext hpP.isIdempotentElem.eq, Subtype.ext hpP.isSelfAdjoint.star_eq⟩
  rw [commutantState_apply] at h
  exact h

def cornerState (hV : adjoint V ∘L V = ContinuousLinearMap.id ℂ E)
    (S : Set (H →L[ℂ] H)) (ξ : H) (hξ : ⟪ξ, ξ⟫_ℂ = 1)
    (htr : ∀ T ∈ StarSubalgebra.centralizer ℂ S, ∀ U ∈ StarSubalgebra.centralizer ℂ S,
      ⟪ξ, (T * U) ξ⟫_ℂ = ⟪ξ, (U * T) ξ⟫_ℂ)
    (hp : rangeProjection V ∈ StarSubalgebra.centralizer ℂ S)
    (hpos : 0 < (⟪ξ, rangeProjection V ξ⟫_ℂ).re) : TracialState (cornerAlgebra V S) where
  toLinearMap :=
    { toFun := fun T =>
        (((⟪ξ, rangeProjection V ξ⟫_ℂ).re⁻¹ : ℝ) : ℂ) * ⟪ξ, extendByZero V T ξ⟫_ℂ
      map_add' := fun T U => by
        change _ * ⟪ξ, extendByZero V ((T : E →L[ℂ] E) + U) ξ⟫_ℂ = _
        rw [extendByZero_add, add_apply, inner_add_right, mul_add]
      map_smul' := fun c T => by
        change _ * ⟪ξ, extendByZero V (c • (T : E →L[ℂ] E)) ξ⟫_ℂ = _
        rw [extendByZero_smul, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul,
          mul_left_comm] }
  map_one := by
    change _ * ⟪ξ, extendByZero V (1 : E →L[ℂ] E) ξ⟫_ℂ = 1
    rw [extendByZero_one, inner_rangeProjection_eq_re S ξ hξ htr hp
      (isStarProjection_rangeProjection hV), ← Complex.ofReal_mul, Complex.ofReal_re,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  nonneg T := by
    change 0 ≤ _ * ⟪ξ, extendByZero V (star (T : E →L[ℂ] E) * T) ξ⟫_ℂ
    rw [extendByZero_mul hV, extendByZero_star, inner_star_mul_self]
    exact mul_nonneg (Complex.zero_le_real.2 (inv_nonneg.2 hpos.le)) (inner_self_nonneg_complex _)
  map_mul_comm T U := by
    change _ * ⟪ξ, extendByZero V ((T : E →L[ℂ] E) * U) ξ⟫_ℂ =
      _ * ⟪ξ, extendByZero V ((U : E →L[ℂ] E) * T) ξ⟫_ℂ
    rw [extendByZero_mul hV, extendByZero_mul hV,
      htr _ (extendByZero_mem_centralizer hV hp T.2) _ (extendByZero_mem_centralizer hV hp U.2)]

theorem cornerState_apply (hV : adjoint V ∘L V = ContinuousLinearMap.id ℂ E)
    (S : Set (H →L[ℂ] H)) (ξ : H) (hξ : ⟪ξ, ξ⟫_ℂ = 1)
    (htr : ∀ T ∈ StarSubalgebra.centralizer ℂ S, ∀ U ∈ StarSubalgebra.centralizer ℂ S,
      ⟪ξ, (T * U) ξ⟫_ℂ = ⟪ξ, (U * T) ξ⟫_ℂ)
    (hp : rangeProjection V ∈ StarSubalgebra.centralizer ℂ S)
    (hpos : 0 < (⟪ξ, rangeProjection V ξ⟫_ℂ).re) (T : cornerAlgebra V S) :
    (cornerState hV S ξ hξ htr hp hpos).toLinearMap T =
      (((⟪ξ, rangeProjection V ξ⟫_ℂ).re⁻¹ : ℝ) : ℂ) * ⟪ξ, extendByZero V T ξ⟫_ℂ := rfl

theorem div_mem_relationTracialValues_of_isometry {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : ι → ι → Prop} (hV : adjoint V ∘L V = ContinuousLinearMap.id ℂ E)
    (S : Set (H →L[ℂ] H)) (ξ : H) (hξ : ⟪ξ, ξ⟫_ℂ = 1)
    (htr : ∀ T ∈ StarSubalgebra.centralizer ℂ S, ∀ U ∈ StarSubalgebra.centralizer ℂ S,
      ⟪ξ, (T * U) ξ⟫_ℂ = ⟪ξ, (U * T) ξ⟫_ℂ)
    (hp : rangeProjection V ∈ StarSubalgebra.centralizer ℂ S)
    (hpos : 0 < (⟪ξ, rangeProjection V ξ⟫_ℂ).re) (Q : ι → H →L[ℂ] H)
    (hQS : ∀ v, Q v ∈ StarSubalgebra.centralizer ℂ S) (hQ : ∀ v, IsStarProjection (Q v))
    (hQK : ∀ v, rangeProjection V * Q v = Q v) (hR : ∀ v w, ¬ R v w → Q v * Q w = 0) {t : ℝ}
    (ht : 0 < t) (hle : ∀ v, t ≤ (⟪ξ, Q v ξ⟫_ℂ).re) :
    (⟪ξ, rangeProjection V ξ⟫_ℂ).re / t ∈ relationTracialValues R := by
  have hpP := isStarProjection_rangeProjection hV
  have hQp' : ∀ v, Q v * rangeProjection V = Q v := fun v => by
    have h := congrArg star (hQK v)
    rwa [star_mul, (hQ v).isSelfAdjoint.star_eq, hpP.isSelfAdjoint.star_eq] at h
  have hQp : ∀ v, Q v * rangeProjection V = rangeProjection V * Q v := fun v => by
    rw [hQp' v, hQK v]
  let Q' : ι → cornerAlgebra V S := fun v =>
    ⟨compression V (Q v), compression_mem_centralizer hV hp (hQS v) (hQp v)⟩
  have hQ' : ∀ v, IsStarProjection (Q' v) := fun v => by
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change compression V (Q v) * compression V (Q v) = compression V (Q v)
      rw [← compression_mul hV _ _ (hQp v), (hQ v).isIdempotentElem.eq]
    · change star (compression V (Q v)) = compression V (Q v)
      rw [← compression_star, (hQ v).isSelfAdjoint.star_eq]
  have hR' : ∀ v w, ¬ R v w → Q' v * Q' w = 0 := fun v w h => by
    refine Subtype.ext ?_
    change compression V (Q v) * compression V (Q w) = 0
    rw [← compression_mul hV _ _ (hQp w), hR v w h, compression_zero]
  have hval : ∀ v, ((cornerState hV S ξ hξ htr hp hpos).toLinearMap (Q' v)).re =
      (⟪ξ, rangeProjection V ξ⟫_ℂ).re⁻¹ * (⟪ξ, Q v ξ⟫_ℂ).re := fun v => by
    rw [cornerState_apply]
    change (_ * ⟪ξ, extendByZero V (compression V (Q v)) ξ⟫_ℂ).re = _
    rw [extendByZero_compression hV (hQp v), hQp' v, Complex.re_ofReal_mul]
  have hmain := inv_mem_relationTracialValues (cornerState hV S ξ hξ htr hp hpos) Q' hQ' hR'
    (t := t / (⟪ξ, rangeProjection V ξ⟫_ℂ).re) (div_pos ht hpos) fun v => by
      rw [hval v, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hle v) (inv_nonneg.2 hpos.le)
  rwa [inv_div] at hmain

end Corner

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_subtypeL_comp_subtypeL (K : Submodule ℂ H) [CompleteSpace K] :
    adjoint K.subtypeL ∘L K.subtypeL = ContinuousLinearMap.id ℂ K :=
  ContinuousLinearMap.ext fun y => by
    rw [comp_apply, Submodule.adjoint_subtypeL, id_apply]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y

theorem rangeProjection_subtypeL (K : Submodule ℂ H) [CompleteSpace K] :
    rangeProjection K.subtypeL = K.starProjection :=
  ContinuousLinearMap.ext fun x => by
    rw [rangeProjection_apply, Submodule.adjoint_subtypeL, Submodule.starProjection_apply]
    rfl

theorem div_mem_relationTracialValues_of_corner {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : ι → ι → Prop} (K : Submodule ℂ H) [CompleteSpace K] (S : Set (H →L[ℂ] H)) (ξ : H)
    (hξ : ⟪ξ, ξ⟫_ℂ = 1)
    (htr : ∀ T ∈ StarSubalgebra.centralizer ℂ S, ∀ U ∈ StarSubalgebra.centralizer ℂ S,
      ⟪ξ, (T * U) ξ⟫_ℂ = ⟪ξ, (U * T) ξ⟫_ℂ)
    (hp : K.starProjection ∈ StarSubalgebra.centralizer ℂ S)
    (hpos : 0 < (⟪ξ, K.starProjection ξ⟫_ℂ).re) (Q : ι → H →L[ℂ] H)
    (hQS : ∀ v, Q v ∈ StarSubalgebra.centralizer ℂ S) (hQ : ∀ v, IsStarProjection (Q v))
    (hQK : ∀ v, K.starProjection * Q v = Q v) (hR : ∀ v w, ¬ R v w → Q v * Q w = 0) {t : ℝ}
    (ht : 0 < t) (hle : ∀ v, t ≤ (⟪ξ, Q v ξ⟫_ℂ).re) :
    (⟪ξ, K.starProjection ξ⟫_ℂ).re / t ∈ relationTracialValues R := by
  rw [← rangeProjection_subtypeL] at hp hpos hQK ⊢
  exact div_mem_relationTracialValues_of_isometry (adjoint_subtypeL_comp_subtypeL K) S ξ hξ htr
    hp hpos Q hQS hQ hQK hR ht hle

end B0189

end
