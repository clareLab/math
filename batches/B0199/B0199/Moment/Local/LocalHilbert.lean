module

public import B0199.Moment.Local.CupReciprocity
public import B0198.Cohomology.HilbertNinety
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.KrullTopology

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology NumberField B0199.Moment Topology

section Hilbert

variable {F L : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]

theorem restrictScalars_continuous (E : IntermediateField F L) :
    Continuous (fun σ : Gal(L/E) => ((E.fixingSubgroupEquiv.symm σ : E.fixingSubgroup) :
      Gal(L/F))) := by
  let ψ : Gal(L/E) →* Gal(L/F) := E.fixingSubgroup.subtype.comp
    E.fixingSubgroupEquiv.symm.toMonoidHom
  change Continuous ψ
  apply continuous_of_continuousAt_one
  intro U hU
  rw [map_one] at hU
  obtain ⟨M, hMfin, hMU⟩ := (krullTopology_mem_nhds_one_iff F L U).mp hU
  let b := Module.finBasis F M
  have hT : (⋂ i, (MulAction.stabilizer Gal(L/E) ((b i : M) : L) : Set Gal(L/E))) ∈
      𝓝 (1 : Gal(L/E)) :=
    (isOpen_iInter_of_finite fun i =>
      stabilizer_isOpen_of_isIntegral ((b i : M) : L)).mem_nhds
      (Set.mem_iInter.mpr fun i => one_mem _)
  refine Filter.mem_map.mpr (Filter.mem_of_superset hT fun σ hσ => hMU ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro m hm
  have hfix : ∀ i, ψ σ ((b i : M) : L) = (b i : M) := fun i =>
    MulAction.mem_stabilizer_iff.mp (Set.mem_iInter.mp hσ i)
  have e := b.sum_repr ⟨m, hm⟩
  have e' : m = ∑ i, (b.repr ⟨m, hm⟩ i) • ((b i : M) : L) := by
    have h := congrArg M.val e
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [e', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hfix i]

theorem subgroup_hilbert_ninety (H : Subgroup Gal(L/F)) (hH : IsClosed (H : Set Gal(L/F)))
    (f : H → Lˣ) (hf : IsLocallyConstant f)
    (hcoc : ∀ g h : H, f (g * h) = f g * ((g : Gal(L/F)) • f h)) :
    ∃ u : Lˣ, ∀ g : H, f g = u / ((g : Gal(L/F)) • u) := by
  set E := IntermediateField.fixedField H
  have hfix : E.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  let ψ : Gal(L/E) → H := fun σ => ⟨(E.fixingSubgroupEquiv.symm σ).1, by
    rw [← hfix]; exact (E.fixingSubgroupEquiv.symm σ).2⟩
  have hψmul : ∀ σ τ, ψ (σ * τ) = ψ σ * ψ τ := fun σ τ => by
    apply Subtype.ext
    change (E.fixingSubgroupEquiv.symm (σ * τ)).1 =
      (E.fixingSubgroupEquiv.symm σ).1 * (E.fixingSubgroupEquiv.symm τ).1
    rw [map_mul]
    rfl
  have hψc : Continuous ψ :=
    (restrictScalars_continuous E).subtype_mk _
  let f' : Gal(L/E) → Lˣ := fun σ => f (ψ σ)
  have hsmul : ∀ σ (u : Lˣ), σ • u = ((ψ σ : H) : Gal(L/F)) • u := fun σ u => by
    apply Units.ext
    rfl
  have hf'coc : ∀ σ τ, f' (σ * τ) = f' σ * (σ • f' τ) := by
    intro σ τ
    simp only [f']
    rw [hψmul, hcoc, hsmul]
  obtain ⟨u, hu⟩ := B0198.Cohomology.hilbertNinety E L f' (hf.comp_continuous hψc) hf'coc
  refine ⟨u, fun g => ?_⟩
  have hg : ψ (E.fixingSubgroupEquiv ⟨g.1, by rw [hfix]; exact g.2⟩) = g := by
    apply Subtype.ext
    change (E.fixingSubgroupEquiv.symm (E.fixingSubgroupEquiv ⟨g.1, _⟩)).1 = g.1
    rw [MulEquiv.symm_apply_apply]
  have h1 := hu (E.fixingSubgroupEquiv ⟨g.1, by rw [hfix]; exact g.2⟩)
  simp only [f', hg, hsmul] at h1
  exact h1

theorem subgroup_kummer [IsAlgClosed L] (H : Subgroup Gal(L/F))
    (hH : IsClosed (H : Set Gal(L/F))) {n : ℕ} (hn : 0 < n) (c : H → H → Lˣ)
    (hc : ∀ g h, c g h ^ n = 1) (m : H → Lˣ) (hm : IsLocallyConstant m)
    (hcm : ∀ g h, c g h = m g * ((g : Gal(L/F)) • m h) / m (g * h)) :
    ∃ β : H → Lˣ, IsLocallyConstant β ∧ (∀ g, β g ^ n = 1) ∧
      ∀ g h, c g h = β g * ((g : Gal(L/F)) • β h) / β (g * h) := by
  have hcoc : ∀ g h : H, m (g * h) ^ n = m g ^ n * ((g : Gal(L/F)) • m h ^ n) := by
    intro g h
    have e := hc g h
    rw [hcm, div_pow, mul_pow, ← smul_pow', div_eq_one] at e
    exact e.symm
  obtain ⟨u, hu⟩ := subgroup_hilbert_ninety H hH (fun g => m g ^ n)
    (hm.comp (· ^ n)) hcoc
  obtain ⟨w, hw⟩ : ∃ w : Lˣ, w ^ n = u := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (u : L) hn
    have hx0 : x ≠ 0 := fun h => u.ne_zero (by rw [← hx, h, zero_pow hn.ne'])
    exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩
  let β : H → Lˣ := fun g => m g * ((g : Gal(L/F)) • w) / w
  have hwlc : IsLocallyConstant (fun g : H => (g : Gal(L/F)) • w) := by
    have h := (apply_locallyConstant (K := F) (w : L)).comp_continuous
      (continuous_subtype_val (p := fun g => g ∈ H))
    refine locallyConstant_of_factor h fun x y hxy => ?_
    apply Units.ext
    exact hxy
  refine ⟨β, (hm.prodMk hwlc).comp (fun z => z.1 * z.2 / w), fun g => ?_, fun g h => ?_⟩
  · simp only [β, div_pow, mul_pow, ← smul_pow', hw]
    rw [hu g]
    rw [div_mul_cancel, div_self']
  · simp only [β, smul_div', smul_mul', Subgroup.coe_mul, mul_smul]
    rw [hcm]
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val]
    field_simp

end Hilbert

end B0199.Moment.Local
