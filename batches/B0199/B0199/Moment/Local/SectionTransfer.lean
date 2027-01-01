module

public import B0198.RamifiedCharacters.Descent.OpenSubgroupTransfer
import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

namespace B0199.Moment.Local

open B0198.RamifiedCharacters

variable {G : Type} [Group G]

noncomputable def cosetReps (H : Subgroup G) (i : G ⧸ H) : G := by
  classical
  exact if i = (QuotientGroup.mk 1 : G ⧸ H) then 1 else Quotient.out i

noncomputable def sectionTransfer (H : Subgroup G) [Finite (G ⧸ H)] {M : Type} [AddCommGroup M]
    [DistribMulAction G M] (z : G → M) (g : G) : M :=
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  transfer (cosetReps H) z g

theorem sectionTransfer_map (H : Subgroup G) [Finite (G ⧸ H)] {M M' : Type} [AddCommGroup M]
    [DistribMulAction G M] [AddCommGroup M'] [DistribMulAction G M'] (f : M →+ M')
    (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) (z : G → M) (g : G) :
    f (sectionTransfer H z g) = sectionTransfer H (fun h => f (z h)) g := by
  unfold sectionTransfer transfer inducedCochain
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hf _ _

theorem sectionTransfer_add (H : Subgroup G) [Finite (G ⧸ H)] {M : Type} [AddCommGroup M]
    [DistribMulAction G M] (z z' : G → M) (g : G) :
    sectionTransfer H (fun h => z h + z' h) g = sectionTransfer H z g + sectionTransfer H z' g := by
  unfold sectionTransfer transfer inducedCochain
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => smul_add _ _ _

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem sectionTransfer_spec (H : Subgroup G) [Finite (G ⧸ H)] {M : Type} [AddCommGroup M]
    [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M] (z : G → M)
    (op : IsOpen (H : Set G)) (cont : Continuous (fun h : H => z h))
    (cross : ∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g + g • z h) :
    Continuous (sectionTransfer H z) ∧
      (∀ g h, sectionTransfer H z (g * h) = sectionTransfer H z g + g • sectionTransfer H z h) ∧
      (∀ U : Subgroup G, U ≤ H →
        (∀ u ∈ U, ∀ g ∉ H, g⁻¹ * u * g ∈ H → z (g⁻¹ * u * g) = 0) →
        ∃ b : M, ∀ u ∈ U, sectionTransfer H z u = z u + (u • b - b)) ∧
      ∀ U : Subgroup G, (∀ u ∈ U, ∀ g : G, g⁻¹ * u * g ∈ H → z (g⁻¹ * u * g) = 0) →
        ∃ b : M, ∀ u ∈ U, sectionTransfer H z u = u • b - b := by
  classical
  let I := G ⧸ H
  let : Fintype I := Fintype.ofFinite I
  let a : I := QuotientGroup.mk 1
  let r := cosetReps H
  have ra : r a = 1 := by
    change (if a = (QuotientGroup.mk 1 : G ⧸ H) then 1 else Quotient.out a) = 1
    exact ite_eq_left rfl
  have hr (i : I) : (QuotientGroup.mk (r i) : I) = i := by
    by_cases h : i = a
    · rw [h, ra]
    change (QuotientGroup.mk (if i = (QuotientGroup.mk 1 : G ⧸ H) then 1 else Quotient.out i) :
      I) = i
    rw [ite_eq_right h]
    exact Quotient.out_eq i
  have act (g : G) (i : I) : (QuotientGroup.mk (g * r i) : I) = g • i := by
    change g • (QuotientGroup.mk (r i) : I) = _
    rw [hr]
  have tr (g : G) (i : I) : transition r g i ∈ H := by
    rw [transition, mul_assoc]
    exact QuotientGroup.eq.mp ((hr _).trans (act g i).symm)
  have hc (i : I) : Continuous (fun g => inducedCochain r z g i) := by
    have loc : IsLocallyConstant (fun g : G => g • i) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have ht : Continuous (fun x : G => (g * r i)⁻¹ * (x * r i)) :=
        continuous_const.mul (continuous_id.mul continuous_const)
      have mem : (g * r i)⁻¹ * (g * r i) ∈ H := by simp
      filter_upwards [ht.continuousAt.preimage_mem_nhds (op.mem_nhds mem)] with x hx
      exact (act x i).symm.trans ((QuotientGroup.eq.mpr hx).symm.trans (act g i))
    have ht : Continuous (fun g : G => transition r g i) :=
      ((loc.comp r).continuous.inv.mul continuous_id).mul continuous_const
    have hz := cont.comp (ht.subtype_mk fun g => tr g i)
    have lz := (IsLocallyConstant.of_discrete (id : M → M)).comp_continuous hz
    exact ((loc.prodMk lz).comp (fun p => r p.1 • p.2)).continuous
  have eqT : sectionTransfer H z = transfer r z := rfl
  rw [eqT]
  refine ⟨continuous_finsetSum _ (fun i _ => hc i), (transfer_crossed H r z tr cross).1, ?_, ?_⟩
  · intro U sub vanish
    have fix (u : G) (hu : u ∈ U) : u • a = a := by
      rw [← act, ra, mul_one]
      exact (QuotientGroup.eq.mpr (by simpa using sub hu : (1 : G)⁻¹ * u ∈ H)).symm
    let f (u : G) (i : I) := if i = a then (0 : M) else inducedCochain r z u i
    have fm (g) (_ : g ∈ U) (h) (hh : h ∈ U) (i : I) :
        f (g * h) i = f g (h • i) + g • f h i := by
      have iff : h • i = a ↔ i = a := by
        refine ⟨fun e => ?_, fun e => e ▸ fix h hh⟩
        simpa using congrArg (fun x : I => h⁻¹ • x) (e.trans (fix h hh).symm)
      by_cases e : i = a
      · simp [f, e, fix h hh]
      simp [f, e, iff, induced_mul tr cross]
    have fz (u) (hu : u ∈ U) (i : I) (hi : u • i = i) : f u i = 0 := by
      by_cases e : i = a
      · simp [f, e]
      have ne : r i ∉ H := by
        intro h
        apply e
        rw [← hr i]
        exact (QuotientGroup.eq.mpr (by simpa using h : (1 : G)⁻¹ * r i ∈ H)).symm
      have h := tr u i
      rw [transition, hi] at h
      simp [f, e, inducedCochain, transition, hi, vanish u hu _ ne h]
    obtain ⟨b, hb⟩ := sum_coboundary U f fm fz
    refine ⟨b, ?_⟩
    intro u hu
    have eq (i : I) : inducedCochain r z u i = (if i = a then z u else 0) + f u i := by
      by_cases e : i = a
      · simp [e, f, inducedCochain, transition, fix u hu, ra]
      simp [f, e]
    simp only [transfer, eq, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hb u hu]
  intro U vanish
  apply transfer_restriction H U r z tr cross
  intro u hu i hi
  apply vanish u hu
  simpa only [transition, hi] using tr u i

end B0199.Moment.Local
