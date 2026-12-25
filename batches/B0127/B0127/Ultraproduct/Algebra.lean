module

public import B0060.Basic.TensorGNS
public import B0127.Ultraproduct.ClosedRange
public import B0127.Ultraproduct.FaithfulTrace

@[expose] public section

namespace B0127

open Statements B0060.Statements B0060 Filter Topology
open scoped ComplexOrder ENNReal

universe u v

structure CoordinateMap {ι : Type u} (d : ι → ℕ) (A : Type u) [CStarAlgebra A] where
  hom : A →⋆ₐ[ℂ] ((i : ι) → Mat (d i))
  norm_le : ∀ a i, ‖hom a i‖ ≤ ‖a‖
  surjective : ∀ x : (i : ι) → Mat (d i), IsBoundedFamily x → ∃ a, hom a = x

theorem tendsto_re_of_tendsto_ofReal {ι : Type u} {U : Ultrafilter ι} {g : ι → ℝ} {z : ℂ}
    (h : Tendsto (fun i => (g i : ℂ)) (U : Filter ι) (𝓝 z)) :
    Tendsto g (U : Filter ι) (𝓝 z.re) := by
  have h2 := (Complex.continuous_re.tendsto z).comp h
  exact h2.congr fun i => by simp

theorem im_eq_zero_of_tendsto_ofReal {ι : Type u} {U : Ultrafilter ι} {g : ι → ℝ} {z : ℂ}
    (h : Tendsto (fun i => (g i : ℂ)) (U : Filter ι) (𝓝 z)) : z.im = 0 := by
  have h2 := (Complex.continuous_im.tendsto z).comp h
  have h3 : Tendsto (fun _ : ι => (0 : ℝ)) (U : Filter ι) (𝓝 z.im) :=
    h2.congr fun i => by simp
  exact tendsto_nhds_unique h3 tendsto_const_nhds

theorem not_isNullAlong_one {ι : Type u} {U : Ultrafilter ι} {d : ι → ℕ} [∀ i, NeZero (d i)] :
    ¬ IsNullAlong U d (1 : (i : ι) → Mat (d i)) := by
  intro h
  have h1 := h.tendsto_ntrace
  have h2 : Tendsto (fun i => ntrace ((1 : (i : ι) → Mat (d i)) i)) (U : Filter ι) (𝓝 1) :=
    tendsto_const_nhds.congr fun i => (ntrace_one (NeZero.ne (d i))).symm
  exact one_ne_zero (tendsto_nhds_unique h2 h1)

namespace CoordinateMap

variable {ι : Type u} {d : ι → ℕ} {A : Type u} [CStarAlgebra A] (κ : CoordinateMap d A)
  (U : Ultrafilter ι)

theorem isBoundedFamily (a : A) : IsBoundedFamily (κ.hom a) := ⟨‖a‖, κ.norm_le a⟩

theorem tendsto_limUnder (a : A) :
    Tendsto (fun i => ntrace (κ.hom a i)) (U : Filter ι)
      (𝓝 (limUnder (U : Filter ι) fun i => ntrace (κ.hom a i))) :=
  tendsto_nhds_limUnder ((κ.isBoundedFamily a).exists_tendsto_ntrace U)

noncomputable def trace : A →ₗ[ℂ] ℂ where
  toFun a := limUnder (U : Filter ι) fun i => ntrace (κ.hom a i)
  map_add' a b := by
    refine tendsto_nhds_unique (κ.tendsto_limUnder U (a + b)) ?_
    refine ((κ.tendsto_limUnder U a).add (κ.tendsto_limUnder U b)).congr fun i => ?_
    rw [map_add, Pi.add_apply, ntrace_add]
  map_smul' c a := by
    refine tendsto_nhds_unique (κ.tendsto_limUnder U (c • a)) ?_
    refine ((κ.tendsto_limUnder U a).const_mul c).congr fun i => ?_
    rw [map_smul, Pi.smul_apply, ntrace_smul]

theorem tendsto_trace (a : A) :
    Tendsto (fun i => ntrace (κ.hom a i)) (U : Filter ι) (𝓝 (κ.trace U a)) :=
  κ.tendsto_limUnder U a

theorem tendsto_trace_star_mul_self (a : A) :
    Tendsto (fun i => (hsNormSq (κ.hom a i) : ℂ)) (U : Filter ι)
      (𝓝 (κ.trace U (star a * a))) := by
  refine (κ.tendsto_trace U (star a * a)).congr fun i => ?_
  rw [map_mul, map_star, Pi.mul_apply, Pi.star_apply, ntrace_star_mul_self]

theorem trace_star_mul_self_nonneg (a : A) : 0 ≤ κ.trace U (star a * a) := by
  have h := κ.tendsto_trace_star_mul_self U a
  rw [Complex.nonneg_iff]
  exact ⟨ge_of_tendsto (tendsto_re_of_tendsto_ofReal h)
    (Eventually.of_forall fun i => hsNormSq_nonneg _), (im_eq_zero_of_tendsto_ofReal h).symm⟩

theorem trace_star_mul_self_eq_zero_iff (a : A) :
    κ.trace U (star a * a) = 0 ↔ IsNullAlong U d (κ.hom a) := by
  have h := κ.tendsto_trace_star_mul_self U a
  constructor
  · intro h0
    have h1 := tendsto_re_of_tendsto_ofReal h
    rwa [h0, Complex.zero_re] at h1
  · intro hx
    have h1 : Tendsto (fun i => (hsNormSq (κ.hom a i) : ℂ)) (U : Filter ι) (𝓝 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp ((isNullAlong_iff _).mp hx)
    exact tendsto_nhds_unique h h1

variable [PartialOrder A] [StarOrderedRing A]

noncomputable def tracePos : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (κ.trace U) fun x hx => by
    obtain ⟨p, hp, rfl⟩ := (StarOrderedRing.le_iff 0 x).mp hx
    clear hx
    rw [zero_add]
    induction hp using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      exact κ.trace_star_mul_self_nonneg U s
    | zero => rw [map_zero]
    | add y z _ _ hy hz =>
      rw [map_add]
      exact add_nonneg hy hz

noncomputable def rep : A →⋆ₐ[ℂ] ((κ.tracePos U).GNS →L[ℂ] (κ.tracePos U).GNS) :=
  (κ.tracePos U).gnsStarAlgHom

theorem gnsVec_eq_zero_iff (a : A) :
    gnsVec (κ.tracePos U) a = 0 ↔ IsNullAlong U d (κ.hom a) := by
  rw [← κ.trace_star_mul_self_eq_zero_iff]
  have h : ((‖gnsVec (κ.tracePos U) a‖ : ℝ) : ℂ) ^ 2 = κ.trace U (star a * a) :=
    norm_gnsVec_sq (f := κ.tracePos U) a
  rw [← h]
  constructor
  · intro h0
    rw [h0, norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero]
  · intro h0
    have h1 : ‖gnsVec (κ.tracePos U) a‖ = 0 := by
      exact_mod_cast pow_eq_zero_iff two_ne_zero |>.mp h0
    exact norm_eq_zero.mp h1

theorem rep_eq_zero_iff (a : A) : κ.rep U a = 0 ↔ IsNullAlong U d (κ.hom a) := by
  constructor
  · intro h
    have h1 := gns_apply_gnsVec (f := κ.tracePos U) a 1
    change κ.rep U a _ = _ at h1
    rw [h, mul_one, zero_apply] at h1
    exact (κ.gnsVec_eq_zero_iff U a).mp h1.symm
  · intro hx
    refine ContinuousLinearMap.ext fun v => ?_
    rw [zero_apply]
    refine (denseRange_gnsVec (f := κ.tracePos U)).induction_on v
      (isClosed_eq (κ.rep U a).continuous continuous_const) fun b => ?_
    change (κ.tracePos U).gnsStarAlgHom a (gnsVec _ b) = 0
    rw [gns_apply_gnsVec, κ.gnsVec_eq_zero_iff, map_mul]
    exact hx.mul_right (κ.isBoundedFamily b)

instance : IsClosed (((κ.rep U).range : StarSubalgebra ℂ _) :
    Set ((κ.tracePos U).GNS →L[ℂ] (κ.tracePos U).GNS)) := by
  have h : (((κ.rep U).range : StarSubalgebra ℂ _) :
      Set ((κ.tracePos U).GNS →L[ℂ] (κ.tracePos U).GNS)) = Set.range (κ.rep U) := by
    ext T
    exact AlgHom.mem_range (κ.rep U).toAlgHom
  rw [h]
  exact isClosed_range_starAlgHom _

abbrev Ultraproduct : Type u := ↥(κ.rep U).range

noncomputable instance instCStarAlgebraUltraproduct : CStarAlgebra (κ.Ultraproduct U) :=
  StarSubalgebra.cstarAlgebra _

noncomputable def proj : A →⋆ₐ[ℂ] κ.Ultraproduct U := (κ.rep U).rangeRestrict

theorem proj_surjective : Function.Surjective (κ.proj U) := by
  rintro ⟨T, hT⟩
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range (κ.rep U).toAlgHom).mp hT
  exact ⟨x, rfl⟩

theorem proj_eq_zero_iff (a : A) : κ.proj U a = 0 ↔ IsNullAlong U d (κ.hom a) := by
  rw [← κ.rep_eq_zero_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem proj_eq_iff (a b : A) :
    κ.proj U a = κ.proj U b ↔ IsNullAlong U d (κ.hom a - κ.hom b) := by
  rw [← sub_eq_zero, ← map_sub, κ.proj_eq_zero_iff, map_sub]

noncomputable def lift (T : κ.Ultraproduct U) : A := (κ.proj_surjective U T).choose

theorem proj_lift (T : κ.Ultraproduct U) : κ.proj U (κ.lift U T) = T :=
  (κ.proj_surjective U T).choose_spec

theorem null_of_proj_eq_zero {a : A} {y : (i : ι) → Mat (d i)} (hy : κ.hom a = y)
    (h : κ.proj U a = 0) : IsNullAlong U d y :=
  hy ▸ (κ.proj_eq_zero_iff U a).mp h

theorem ultraproduct_qaModel [∀ i, NeZero (d i)] : qaModel (κ.Ultraproduct U) := by
  have hnt : Nontrivial (κ.Ultraproduct U) := by
    refine ⟨⟨1, 0, fun h => not_isNullAlong_one (U := U) (d := d) ?_⟩⟩
    rw [← map_one (κ.proj U)] at h
    exact κ.null_of_proj_eq_zero U (map_one κ.hom) h
  refine qaModel_iff.mpr ⟨hnt, ⟨ι, U, d, fun T => κ.hom (κ.lift U T),
    fun i => Nat.pos_of_ne_zero (NeZero.ne (d i)), fun T => κ.isBoundedFamily _, ?_,
    fun S T => ?_, fun c T => ?_, fun S T => ?_, fun T => ?_⟩, fun T hT => ?_⟩
  · refine κ.null_of_proj_eq_zero U (a := κ.lift U 1 - 1) (by rw [map_sub, map_one]) ?_
    rw [map_sub, κ.proj_lift, map_one, sub_self]
  · refine κ.null_of_proj_eq_zero U (a := κ.lift U (S + T) - (κ.lift U S + κ.lift U T))
      (by rw [map_sub, map_add]) ?_
    rw [map_sub, map_add, κ.proj_lift, κ.proj_lift, κ.proj_lift, sub_self]
  · refine κ.null_of_proj_eq_zero U (a := κ.lift U (c • T) - c • κ.lift U T)
      (by rw [map_sub, map_smul]) ?_
    rw [map_sub, map_smul, κ.proj_lift, κ.proj_lift, sub_self]
  · refine κ.null_of_proj_eq_zero U (a := κ.lift U (S * T) - κ.lift U S * κ.lift U T)
      (by rw [map_sub, map_mul]) ?_
    rw [map_sub, map_mul, κ.proj_lift, κ.proj_lift, κ.proj_lift, sub_self]
  · refine κ.null_of_proj_eq_zero U (a := κ.lift U (star T) - star (κ.lift U T))
      (by rw [map_sub, map_star]) ?_
    rw [map_sub, map_star, κ.proj_lift, κ.proj_lift, sub_self]
  · rw [← κ.proj_lift U T]
    exact (κ.proj_eq_zero_iff U _).mpr hT

end CoordinateMap

section Hom

variable {𝒜 : Type u} [CStarAlgebra 𝒜] (φ : UltraproductHom.{u, v} 𝒜) {A : Type v} [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A] (κ : CoordinateMap φ.d A)

noncomputable def UltraproductHom.preimage (a : 𝒜) : A := (κ.surjective _ (φ.bdd a)).choose

omit [PartialOrder A] [StarOrderedRing A] in
theorem UltraproductHom.hom_preimage (a : 𝒜) : κ.hom (φ.preimage κ a) = φ.f a :=
  (κ.surjective _ (φ.bdd a)).choose_spec

theorem UltraproductHom.proj_preimage_eq_iff (a : 𝒜) (x : A) :
    κ.proj φ.U (φ.preimage κ a) = κ.proj φ.U x ↔ IsNullAlong φ.U φ.d (φ.f a - κ.hom x) := by
  rw [κ.proj_eq_iff, φ.hom_preimage]

noncomputable def UltraproductHom.toUltraproduct : 𝒜 →⋆ₐ[ℂ] κ.Ultraproduct φ.U where
  toFun a := κ.proj φ.U (φ.preimage κ a)
  map_one' := by
    rw [← _root_.map_one (κ.proj φ.U), φ.proj_preimage_eq_iff, _root_.map_one]
    exact φ.map_one
  map_mul' a b := by
    rw [← _root_.map_mul, φ.proj_preimage_eq_iff, _root_.map_mul, φ.hom_preimage,
      φ.hom_preimage]
    exact φ.map_mul a b
  map_zero' := by
    rw [← _root_.map_zero (κ.proj φ.U), φ.proj_preimage_eq_iff, _root_.map_zero, sub_zero]
    have h := φ.map_smul 0 0
    rwa [zero_smul, zero_smul, sub_zero] at h
  map_add' a b := by
    rw [← _root_.map_add, φ.proj_preimage_eq_iff, _root_.map_add, φ.hom_preimage,
      φ.hom_preimage]
    exact φ.map_add a b
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← _root_.map_one (κ.proj φ.U), ← _root_.map_smul, φ.proj_preimage_eq_iff,
      _root_.map_smul, _root_.map_one]
    have h := (φ.map_smul c 1).add (φ.map_one.smul c)
    rwa [smul_sub, sub_add_sub_cancel] at h
  map_star' a := by
    rw [← StarHomClass.map_star, φ.proj_preimage_eq_iff, StarHomClass.map_star, φ.hom_preimage]
    exact φ.map_star a

theorem UltraproductHom.toUltraproduct_apply (a : 𝒜) :
    φ.toUltraproduct κ a = κ.proj φ.U (φ.preimage κ a) := rfl

end Hom

section Linfty

variable {ι : Type u} (d : ι → ℕ)

def Linfty : Type u := lp (fun i : ι => Mat (d i)) ∞

noncomputable instance Linfty.instCStarAlgebra [∀ i, NeZero (d i)] : CStarAlgebra (Linfty d) where
  toNormedRing := lp.inftyNormedRing (B := fun i : ι => Mat (d i))
  toStarRing := lp.inftyStarRing (B := fun i : ι => Mat (d i))
  toCompleteSpace := lp.completeSpace (E := fun i : ι => Mat (d i))
  toCStarRing := lp.inftyCStarRing (B := fun i : ι => Mat (d i))
  toNormedAlgebra := lp.inftyNormedAlgebra (B := fun i : ι => Mat (d i))
  star_smul c x := lp.ext (funext fun i =>
    star_smul c ((show lp (fun i : ι => Mat (d i)) ∞ from x) i))

noncomputable instance Linfty.instPartialOrder [∀ i, NeZero (d i)] : PartialOrder (Linfty d) :=
  CStarAlgebra.spectralOrder _

instance Linfty.instStarOrderedRing [∀ i, NeZero (d i)] : StarOrderedRing (Linfty d) :=
  CStarAlgebra.spectralOrderedRing _

noncomputable def linftyCoordinateMap [∀ i, NeZero (d i)] : CoordinateMap d (Linfty d) where
  hom :=
    { toFun := fun x => ⇑(show lp (fun i : ι => Mat (d i)) ∞ from x)
      map_one' := lp.infty_coeFn_one (B := fun i : ι => Mat (d i))
      map_mul' := lp.infty_coeFn_mul (B := fun i : ι => Mat (d i))
      map_zero' := lp.coeFn_zero (fun i : ι => Mat (d i)) ∞
      map_add' := lp.coeFn_add (E := fun i : ι => Mat (d i))
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (lp.coeFn_smul (E := fun i : ι => Mat (d i)) c 1).trans
          (congrArg (c • ·) (lp.infty_coeFn_one (B := fun i : ι => Mat (d i))))
      map_star' := lp.coeFn_star (E := fun i : ι => Mat (d i)) }
  norm_le x i := lp.norm_apply_le_norm (E := fun i : ι => Mat (d i)) ENNReal.top_ne_zero x i
  surjective x hx := by
    obtain ⟨C, hC⟩ := hx
    exact ⟨(⟨x, memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; exact hC i⟩⟩ :
      lp (fun i : ι => Mat (d i)) ∞), rfl⟩

end Linfty

section Concrete

variable {ι : Type u} (U : Ultrafilter ι) (d : ι → ℕ) [∀ i, NeZero (d i)]

abbrev Ultraproduct : Type u := (linftyCoordinateMap d).Ultraproduct U


theorem ultraproduct_qaModel : qaModel (Ultraproduct U d) :=
  (linftyCoordinateMap d).ultraproduct_qaModel U

end Concrete

instance UltraproductHom.neZero {𝒜 : Type u} [CStarAlgebra 𝒜] (φ : UltraproductHom.{u, v} 𝒜)
    (i : φ.ι) : NeZero (φ.d i) :=
  ⟨(φ.pos i).ne'⟩

noncomputable def UltraproductHom.toStarAlgHom {𝒜 : Type u} [CStarAlgebra 𝒜]
    (φ : UltraproductHom.{u, v} 𝒜) : 𝒜 →⋆ₐ[ℂ] Ultraproduct φ.U φ.d :=
  φ.toUltraproduct (linftyCoordinateMap φ.d)

end B0127
