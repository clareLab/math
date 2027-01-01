module

public import B0198.Moment.Means.ResidueFinite
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum} {T : Set (Space D.n)}

def residueKernel (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) : Subgroup Gal(D.L/D.F) where
  carrier := {g | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1}
  one_mem' := by
    intro y _
    rw [map_one, one_apply_eq_self, sub_self]
    exact zero_mem _
  mul_mem' := by
    intro g h hg hh y hy
    have h1 := scaled_stable hT g 1 (hh y hy)
    have h2 := hg y hy
    have e : D.ρ (g * h) y - y = D.ρ g (D.ρ h y - y) + (D.ρ g y - y) := by
      rw [map_mul, mul_apply_eq_comp, map_sub]
      abel
    rw [e]
    exact add_mem h1 h2
  inv_mem' := by
    intro g hg y hy
    have h1 := hg _ (lat_stable hT g⁻¹ y hy)
    have e : D.ρ g⁻¹ y - y = -(D.ρ g (D.ρ g⁻¹ y) - D.ρ g⁻¹ y) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      abel
    rw [e]
    exact neg_mem h1

theorem residueAction_eq_of_mem (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (g : Gal(D.L/D.F))
    (y : Lat D T) (hg : D.ρ g y - y ∈ scaled D T 1) :
    residueAction D T 1 g (toResidue D T 1 y) = toResidue D T 1 y := by
  rw [residueAction_mk hT]
  unfold toResidue
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have e : ((-latMap hT g y + y : Lat D T) : Space D.n) = -(D.ρ g y - y) := by
    change -D.ρ g y + y = -(D.ρ g y - y)
    abel
  rw [e]
  exact neg_mem hg

theorem mem_residueKernel_iff (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (g : Gal(D.L/D.F)) :
    g ∈ residueKernel hT ↔ ∀ x : Residue D T 1, residueAction D T 1 g x = x := by
  constructor
  · intro hg x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact residueAction_eq_of_mem hT g y (hg y y.2)
  · intro hg y hy
    have h := hg (toResidue D T 1 ⟨y, hy⟩)
    rw [residueAction_mk hT] at h
    unfold toResidue at h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
    have e : D.ρ g y - y = -((-latMap hT g ⟨y, hy⟩ + ⟨y, hy⟩ : Lat D T) : Space D.n) := by
      change D.ρ g y - y = -(-D.ρ g y + y)
      abel
    rw [e]
    exact neg_mem h

theorem scaled_eq_image (hT : IsStableLattice D.ρ T) :
    (scaled D T 1 : Set (Space D.n)) = (fun x => ((2 : ℕ) : ℚ_[2]) ^ 1 • x) '' T := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hv
    refine ⟨w, lat_eq_of_stable hT w hw, ?_⟩
    change ((2 : ℕ) : ℚ_[2]) ^ 1 • w = 2 ^ 1 • w
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  · rintro ⟨w, hw, rfl⟩
    refine AddSubgroup.mem_map.mpr ⟨w, AddSubgroup.subset_closure hw, ?_⟩
    change 2 ^ 1 • w = ((2 : ℕ) : ℚ_[2]) ^ 1 • w
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem isOpen_scaled (hT : IsStableLattice D.ρ T) : IsOpen (scaled D T 1 : Set (Space D.n)) := by
  obtain ⟨M, hM⟩ := hT.1
  rw [scaled_eq_image hT, hM]
  exact (B0198.RamifiedCharacters.open_lattice 2 D.n M).2.2 1

theorem isOpen_residueKernel (hT : IsStableLattice D.ρ T) :
    IsOpen (residueKernel hT.2 : Set Gal(D.L/D.F)) := by
  have := residue_finite hT
  choose y hy using fun x : Residue D T 1 => QuotientAddGroup.mk_surjective x
  let U : Set Gal(D.L/D.F) := ⋂ x, {g | D.ρ g (y x) - y x ∈ scaled D T 1}
  have hU : IsOpen U := by
    refine isOpen_iInter_of_finite fun x => ?_
    have hc : Continuous fun g : Gal(D.L/D.F) => D.ρ g (y x) - y x :=
      (D.cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    exact (isOpen_scaled hT).preimage hc
  have h1 : (1 : Gal(D.L/D.F)) ∈ U := by
    refine Set.mem_iInter.mpr fun x => ?_
    change D.ρ 1 (y x) - y x ∈ scaled D T 1
    rw [map_one, one_apply_eq_self, sub_self]
    exact zero_mem _
  have hsub : U ⊆ residueKernel hT.2 := by
    intro g hg
    rw [SetLike.mem_coe, mem_residueKernel_iff]
    intro x
    rw [← hy x]
    exact residueAction_eq_of_mem hT.2 g (y x) (Set.mem_iInter.mp hg x)
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hU.mem_nhds h1) hsub)

theorem fixingSubgroup_residualField (hT : IsStableLattice D.ρ T) :
    (residualField D T).fixingSubgroup = residueKernel hT.2 := by
  have : IsGalois D.F D.L := {}
  have hc : Subgroup.closure {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1} =
      residueKernel hT.2 := Subgroup.closure_eq (residueKernel hT.2)
  unfold residualField
  rw [hc]
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨residueKernel hT.2, (residueKernel hT.2).isClosed_of_isOpen (isOpen_residueKernel hT)⟩

end B0198.Moment.Means
