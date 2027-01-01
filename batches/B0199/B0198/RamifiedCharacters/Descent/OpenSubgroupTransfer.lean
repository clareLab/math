module

public import B0198.RamifiedCharacters.Descent.ContinuousTransfer
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

variable {G I M : Type} [Group G] [MulAction G I] [AddCommGroup M] [DistribMulAction G M]

theorem sum_coboundary [Fintype I] (U : Subgroup G) (f : G → I → M)
    (mul : ∀ g ∈ U, ∀ h ∈ U, ∀ i, f (g * h) i = f g (h • i) + g • f h i)
    (zero : ∀ g ∈ U, ∀ i, g • i = i → f g i = 0) :
    ∃ b : M, ∀ u ∈ U, ∑ i, f u i = u • b - b := by
  obtain ⟨a, v, hv, he, ha⟩ := orbit_representatives (I := I) U
  let b := fun i => f (v i) (a i)
  refine ⟨-(∑ i, b i), ?_⟩
  intro u hu
  have hi (i : I) : f u i = b (u • i) - u • b i := by
    let d := (v (u • i))⁻¹ * (u * v i)
    have hd : d ∈ U := U.mul_mem (U.inv_mem (hv _)) (U.mul_mem hu (hv i))
    have fix : d • a i = a i := by
      unfold d
      rw [mul_smul, mul_smul, he, ← ha u hu i]
      exact inv_smul_eq_iff.mpr (he _).symm
    have e := mul _ (hv (u • i)) d hd (a i)
    have eq : v (u • i) * d = u * v i := mul_inv_cancel_left _ _
    rw [eq, mul u hu _ (hv i), he, fix, zero d hd _ fix, smul_zero, add_zero] at e
    apply eq_sub_iff_add_eq.mpr
    unfold b
    rw [ha u hu]
    exact e
  simp only [hi, Finset.sum_sub_distrib, sum_action, smul_neg, Finset.smul_sum]
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]

theorem open_subgroup_transfer : Statements.OpenSubgroupTransfer := by
  classical
  intro G M _ _ _ _ _ _ _ H _ z op cont cross
  let I := G ⧸ H
  let : Fintype I := Fintype.ofFinite I
  let a : I := QuotientGroup.mk 1
  let r (i : I) := if i = a then (1 : G) else Quotient.out i
  have ra : r a = 1 := ite_eq_left rfl
  have hr (i : I) : (QuotientGroup.mk (r i) : I) = i := by
    by_cases h : i = a
    · rw [h, ra]
    rw [show r i = Quotient.out i from ite_eq_right h]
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
  refine ⟨transfer r z, continuous_finsetSum _ (fun i _ => hc i),
    (transfer_crossed H r z tr cross).1, ?_, ?_⟩
  · intro U sub vanish
    have fix (u : G) (hu : u ∈ U) : u • a = a := by
      rw [← act, ra, mul_one]
      exact (QuotientGroup.eq.mpr (by simpa using sub hu : (1 : G)⁻¹ * u ∈ H)).symm
    let f (u : G) (i : I) := if i = a then (0 : M) else inducedCochain r z u i
    have fm (g) (_ : g ∈ U) (h) (hh : h ∈ U) (i : I) :
        f (g * h) i = f g (h • i) + g • f h i := by
      have iff : h • i = a ↔ i = a := by
        refine ⟨fun e => ?_,
          fun e => e ▸ fix h hh⟩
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
    simp only [transfer, eq, Finset.sum_add_distrib, hb u hu]
    simp
  intro U vanish
  apply transfer_restriction H U r z tr cross
  intro u hu i hi
  apply vanish u hu
  simpa only [transition, hi] using tr u i

end B0198.RamifiedCharacters
