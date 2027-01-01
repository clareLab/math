module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open NumberField IntermediateField

theorem finite_inertia_detection : Statements.FiniteInertiaDetection := by
  classical
  intro K L _ _ _ _ _ P _ C hc dis M hm
  let G := Gal(L/K)
  let U (x : 𝓞 L) := {g : G | g • x - x ∉ P}
  have op (x : 𝓞 L) : IsOpen (U x) := by
    have h : IsLocallyConstant (fun g : G => g • x) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have cont : Continuous (fun h : G => g⁻¹ * h) := continuous_const.mul continuous_id
      have mem : g⁻¹ * g ∈ MulAction.stabilizer Gal(L/K) x.val := by
        rw [inv_mul_cancel]
        exact Subgroup.one_mem _
      filter_upwards [cont.continuousAt.preimage_mem_nhds
        ((stabilizer_isOpen_of_isIntegral x.val).mem_nhds mem)] with h hh
      have e : (g⁻¹ * h) • x = x := RingOfIntegers.ext (MulAction.mem_stabilizer_iff.mp hh)
      rw [mul_smul] at e
      exact inv_smul_eq_iff.mp e
    exact h {y | y - x ∉ P}
  have cover : C ⊆ ⋃ x, U x := by
    intro g hg
    by_contra hn
    exact dis g hg (fun x => by
      by_contra hx
      exact hn (Set.mem_iUnion.mpr ⟨x, hx⟩))
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U op cover
  let W := (M.fixingSubgroup : Set G) ∩
    ⋂ x ∈ s, (MulAction.stabilizer Gal(L/K) x.val : Set G)
  have ow : IsOpen W := M.fixingSubgroup_isOpen.inter
    (isOpen_biInter_finset fun x _ => stabilizer_isOpen_of_isIntegral x.val)
  have hw : (1 : G) ∈ W := ⟨M.fixingSubgroup.one_mem,
    Set.mem_iInter₂.mpr fun _ _ => Subgroup.one_mem _⟩
  obtain ⟨E, fin, nor, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L W).mp
    (ow.mem_nhds hw)
  have gal : IsGalois K E := ⟨⟩
  have fixed (x : L) (hx : ∀ g ∈ E.fixingSubgroup, g x = x) : x ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    exact (mem_fixedField_iff _ _).mpr hx
  refine ⟨E, fin, gal, fun x hx => fixed x (fun g hg =>
    (mem_fixingSubgroup_iff M g).mp (sub hg).1 x hx), ?_⟩
  intro g hg hin
  obtain ⟨x, hxs, nx⟩ := Set.mem_iUnion₂.mp (hs hg)
  have hx : x.val ∈ E := fixed x.val fun h hh =>
    MulAction.mem_stabilizer_iff.mp (Set.mem_iInter₂.mp (sub hh).2 x hxs)
  let y : 𝓞 E := ⟨⟨x.val, hx⟩, (isIntegral_algebraMap_iff (B := L)).mp x.property⟩
  have test := hin y
  change algebraMap (𝓞 E) (𝓞 L) (AlgEquiv.restrictNormalHom E g • y - y) ∈ P at test
  have e : algebraMap (𝓞 E) (𝓞 L) (AlgEquiv.restrictNormalHom E g • y) = g • x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply E g y.val)
  rw [map_sub, e] at test
  exact nx test

end B0198.RamifiedCharacters
