module

public import B0193.Arithmetic.UnramifiedCokernel
public import B0193.Arithmetic.UnramifiedRestriction
public import B0193.Algebra.InertiaIntersectionRank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID

public section

namespace B0193

open Submodule

theorem restriction_generators : Statements.RestrictionGenerators := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ F _ _ _ _ δ cδ ℓ hℓ J _ cJ h hJ X Y j
  let G := Ω ≃ₐ[K] Ω
  let V := Fin d → PadicInt p
  let : T2Space (Multiplicative V) := inferInstanceAs (T2Space V)
  have hc : IsClosed (π.ker : Set G) := isClosed_eq cπ (continuous_const (y := 1))
  let : CompactSpace X := (unramified_module p K Ω π.ker hc).1
  let : T2Space Y := (unramified_module p K Ω J cJ).2.1
  obtain ⟨a, ⟨ca, ha⟩, _⟩ := (unramified_restriction p K Ω π.ker hc).2.2 J h
  let r : X →+ Y := a.toAdditive
  have cr : Continuous r := ca
  have hr (x : π.ker) : r (.ofMul (QuotientGroup.mk x)) = j (Subgroup.inclusion h x) :=
    congrArg Additive.ofMul (ha x)
  refine ⟨r, cr, (isCompact_range cr).isClosed, hr, ?_⟩
  intro μ cμ D
  let : Module (PadicInt p) Y := μ
  let : ContinuousSMul (PadicInt p) Y := cμ
  let : CompactSpace J := isCompact_iff_compactSpace.mp cJ.isCompact
  let q : J →* Multiplicative Y := QuotientGroup.mk' (unramifiedKernel K Ω p J)
  let H := (π.comp J.subtype).ker
  have cH : IsClosed (H : Set J) := hc.preimage continuous_subtype_val
  have hd : (D : Set Y) = j '' (H : Set J) :=
    compact_image_span p J Y q QuotientGroup.continuous_mk H cH
  obtain ⟨_, f, _, sf, hf, _⟩ := unramified_cokernel p d K Ω π cπ J cJ h μ cμ
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (unramifiedKernel K Ω p π.ker) x.toMul
      have he : (Additive.ofMul (QuotientGroup.mk t) : X) = x := congrArg Additive.ofMul ht
      exact ⟨Subgroup.inclusion h t, t.property, (hr t).symm.trans (congrArg r he)⟩
    · rintro ⟨x, hx, rfl⟩
      let t : π.ker := ⟨x.val, hx⟩
      exact ⟨_, hr t⟩
  · intro g x
    rw [← hf, ← hf]
    apply congrArg f
    apply Subtype.ext
    change (π (g * x.val * g⁻¹)).toAdd = (π x.val).toAdd
    rw [map_mul π, map_mul π, map_inv π, mul_comm (π g), mul_inv_cancel_right]
  · have hn : ∃ g ∈ (⊤ : Subgroup G), ℓ (π g).toAdd ≠ 0 := by
      by_contra! hz
      apply hℓ
      apply LinearMap.ext
      intro x
      obtain ⟨g, hg⟩ := sπ (.ofAdd x)
      have h := hz g (Subgroup.mem_top g)
      rw [hg] at h
      exact h
    have htop : latticeImage π ⊤ = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨g, hg⟩ := sπ (.ofAdd x)
      exact subset_span ⟨g, Subgroup.mem_top _, congrArg Multiplicative.toAdd hg⟩
    have hu := inertia_intersection_rank p d G F π cπ ℓ δ cδ ⊤ J isClosed_univ hJ hn
    rw [top_inf_eq, htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hu
    have hx : Module.finrank (PadicInt p) (latticeImage π J) = d - 1 := by omega
    let b := Module.finBasisOfFinrankEq (PadicInt p) (latticeImage π J) hx
    refine ⟨f ∘ b, ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      LinearMap.range_eq_top_of_surjective f sf]

end B0193
