module

public import B0193.Arithmetic.RelativeAbelianization
public import B0193.Algebra.CoinvariantRank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

theorem relative_coinvariants : Statements.RelativeCoinvariants := by
  intro p d hp K Ω _ _ _ _ _ π cπ J cJ h N V X W i
  let G := Ω ≃ₐ[K] Ω
  let H := π.ker
  let U := unramifiedKernel K Ω p H
  let S := relativeRelations π J
  let : T2Space (Multiplicative (Fin d → PadicInt p)) :=
    inferInstanceAs (T2Space (Fin d → PadicInt p))
  have ch : IsClosed (H : Set G) := isClosed_eq cπ (continuous_const (y := 1))
  let : CompactSpace H := isCompact_iff_compactSpace.mp ch.isCompact
  let : CompactSpace J := isCompact_iff_compactSpace.mp cJ.isCompact
  obtain ⟨cn, hn, w, _, cw, hw⟩ := relative_abelianization p d K Ω π cπ J cJ h
  let : N.Normal := hn
  let : IsClosed (N : Set J) := cn
  let u : J →* Multiplicative ↥V :=
    { toFun := fun x => .ofAdd ⟨(π x.val).toAdd, Submodule.subset_span
        ⟨x.val, x.property, rfl⟩⟩
      map_one' := Multiplicative.toAdd.injective
        (Subtype.ext (congrArg Multiplicative.toAdd (map_one π)))
      map_mul' := fun x y => Multiplicative.toAdd.injective
        (Subtype.ext (congrArg Multiplicative.toAdd (map_mul π x.val y.val))) }
  have cu : Continuous u := continuous_ofAdd.comp
    ((continuous_toAdd.comp (cπ.comp continuous_subtype_val)).subtype_mk _)
  have su : Function.Surjective u := by
    intro x
    have hx : x.toAdd.val ∈ (latticeImage π J : Set (Fin d → PadicInt p)) := x.toAdd.property
    rw [latticeImage, compact_image_span p G _ π cπ J cJ] at hx
    obtain ⟨g, hg, eg⟩ := hx
    exact ⟨⟨g, hg⟩, Multiplicative.toAdd.injective (Subtype.ext eg)⟩
  have hu (x : J) : u x = 1 ↔ π x.val = 1 := by
    constructor
    · exact fun hx => Multiplicative.toAdd.injective (congrArg (fun z => z.toAdd.val) hx)
    · exact fun hx => Multiplicative.toAdd.injective
        (Subtype.ext (congrArg Multiplicative.toAdd hx))
  have hl : N ≤ u.ker := by
    rintro x ⟨y, _, ey⟩
    apply (hu x).mpr
    rw [← show y.val = x.val from ey]
    exact y.property
  let ρ := QuotientGroup.lift N u hl
  have cρ : Continuous ρ := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr cu
  have sρ : Function.Surjective ρ := QuotientGroup.lift_surjective_of_surjective N u su hl
  let f := ((QuotientGroup.mk' N).comp i).codRestrict ρ.ker
    (fun x => (hu (i x)).mpr x.property)
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have cf : Continuous f := (QuotientGroup.continuous_mk.comp ci).subtype_mk _
  have sf : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨⟨x.val, (hu x).mp hz⟩, rfl⟩
  have hk : U = f.ker := by
    ext x
    change x ∈ U ↔ f x = 1
    rw [← Subtype.val_inj]
    change x ∈ U ↔ (QuotientGroup.mk (i x) : J ⧸ N) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨z, hz, ez⟩ => (Subtype.ext ez : z = x) ▸ hz⟩
  let e := QuotientGroup.liftEquiv U sf hk
  have ce : Continuous e := (QuotientGroup.isQuotientMap_mk U).continuous_iff.mpr cf
  refine ⟨hn, ρ, cρ, sρ, fun _ => rfl, e, ce, fun _ => rfl, ?_⟩
  intro μ cμ ν cν D M R
  let : Module (PadicInt p) X := μ
  let : ContinuousSMul (PadicInt p) X := cμ
  let : Module (PadicInt p) W := ν
  let : ContinuousSMul (PadicInt p) W := cν
  let : CompactSpace X := inferInstanceAs (CompactSpace (H ⧸ U))
  let : TotallySeparatedSpace (J ⧸ abelianProPKernel p S) :=
    (abelian_pro_p_quotient p J S).2.2.2.1
  let : T2Space W := inferInstanceAs (T2Space (J ⧸ abelianProPKernel p S))
  obtain ⟨hm, a, ca, ha, fg, hr, hc, he⟩ :=
    coinvariant_rank p (J ⧸ N) ↥V X W ρ cρ sρ e ce w.symm cw
  refine ⟨hm, a, ca, fun x => ?_, fg, hr, hc, he⟩
  refine (ha _).trans ?_
  exact congrArg Additive.ofMul (w.symm_apply_eq.mpr (hw (i x)).symm)

end B0193
