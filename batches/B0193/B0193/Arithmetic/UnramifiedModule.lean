module

public import B0193.Algebra.AbelianProPLift
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

theorem unramified_module : Statements.UnramifiedModule := by
  intro p hp K Ω _ _ _ _ _ H hH
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let S := H.subtype ⁻¹' ordinaryRelations K Ω
  let Q := H ⧸ abelianProPKernel p S
  obtain ⟨_, _, _, ht, he⟩ := abelian_pro_p_quotient p H S
  have : TotallySeparatedSpace Q := ht
  have : T2Space Q := inferInstance
  have : TotallyDisconnectedSpace Q := inferInstance
  let X := Additive Q
  have : CompactSpace X := inferInstanceAs (CompactSpace Q)
  have : T2Space X := inferInstanceAs (T2Space Q)
  have : TotallyDisconnectedSpace X := inferInstanceAs (TotallyDisconnectedSpace Q)
  refine ⟨inferInstanceAs (CompactSpace X), inferInstanceAs (T2Space X),
    inferInstanceAs (TotallyDisconnectedSpace X), (padic_scalars p X).mpr ?_⟩
  intro U hu
  let f := QuotientGroup.mk' (abelianProPKernel p S)
  have hf : Continuous (fun x : H => Additive.ofMul (f x)) :=
    continuous_ofMul.comp QuotientGroup.continuous_mk
  obtain ⟨k, hk⟩ := he _ (hu.preimage hf) (by
    intro x hx
    change Additive.ofMul (f x) ∈ U
    rw [show f x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact U.zero_mem)
  refine ⟨k, fun x => ?_⟩
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (abelianProPKernel p S) x.toMul
  have h : Additive.ofMul (f (y ^ (p ^ k))) ∈ U := hk y
  rw [map_pow, show f y = x.toMul from hy, ofMul_pow] at h
  exact h

end B0193
