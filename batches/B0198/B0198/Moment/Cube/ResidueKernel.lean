module

public import B0198.Moment.Cube.ResidueAction
public import B0198.RamifiedCharacters.Algebra.OpenLattice
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum} {T : Set (Space D.n)}

theorem lowLattice_isStable (d : LowDatum D) : IsStableLattice D.ρ d.lattice :=
  (lowLattices_spec D).1 d.1.1 d.1.2

def latticeSubgroup (M : Space D.n ≃ₗ[ℚ_[2]] Space D.n) : AddSubgroup (Space D.n) where
  carrier := M '' integralPoints D.n
  zero_mem' := ⟨0, fun i => by simp, map_zero M⟩
  add_mem' hx hy := B0198.RamifiedCharacters.lattice_add_mem M hx hy
  neg_mem' {x} hx := by
    obtain ⟨s, hs, hsx⟩ := hx
    exact ⟨-s, fun i => by simpa using hs i, by rw [map_neg, hsx]⟩

theorem mem_of_mem_lat (hT : IsStableLattice D.ρ T) : ∀ y ∈ Lat D T, y ∈ T := by
  obtain ⟨⟨M, hM⟩, -⟩ := hT
  intro y hy
  have hle : Lat D T ≤ latticeSubgroup M :=
    (AddSubgroup.closure_le _).mpr fun x hx => by
      rw [hM] at hx
      exact hx
  have := hle hy
  rw [hM]
  exact this

theorem padic_digit (z : ℚ_[2]) (hz : ‖z‖ ≤ 1) :
    ∃ n : ℕ, n < 2 ∧ ∃ w : ℚ_[2], ‖w‖ ≤ 1 ∧ z - n = 2 * w := by
  obtain ⟨n, hn, h⟩ := PadicInt.exists_mem_range (p := 2) (x := ⟨z, hz⟩)
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨n, hn, a, a.2, ?_⟩
  have h2 : (a : ℚ_[2]) * ((2 : ℕ) : ℚ_[2]) = z - (n : ℚ_[2]) :=
    congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) ha
  linear_combination -h2

theorem residue_finite (hT : IsStableLattice D.ρ T) : Finite (Residue D T 1) := by
  obtain ⟨M, hM⟩ := hT.1
  have hmem : ∀ x ∈ integralPoints D.n, M x ∈ Lat D T := fun x hx =>
    AddSubgroup.subset_closure (by rw [hM]; exact ⟨x, hx, rfl⟩)
  have hε : ∀ ε : Fin D.n → Fin 2,
      (fun i => (((ε i : ℕ)) : ℚ_[2])) ∈ integralPoints D.n := fun ε i => by
    simpa using Padic.norm_int_le_one (p := 2) ((ε i : ℕ) : ℤ)
  let f : (Fin D.n → Fin 2) → Residue D T 1 := fun ε =>
    toResidue D T 1 ⟨M fun i => (((ε i : ℕ)) : ℚ_[2]), hmem _ (hε ε)⟩
  refine Finite.of_surjective f fun x => ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hyT := mem_of_mem_lat hT y y.2
  have hyM : (y : Space D.n) ∈ M '' integralPoints D.n := by
    rw [← hM]
    exact hyT
  obtain ⟨z, hz, hzy⟩ := hyM
  choose n hn w hw hzw using fun i => padic_digit (z i) (hz i)
  refine ⟨fun i => ⟨n i, hn i⟩, ?_⟩
  change toResidue D T 1 _ = toResidue D T 1 y
  unfold toResidue
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  refine AddSubgroup.mem_map.mpr ⟨M w, hmem w hw, ?_⟩
  change 2 ^ 1 • M w = -(M fun i => ((n i : ℕ) : ℚ_[2])) + (y : Space D.n)
  rw [← hzy, ← map_nsmul, ← map_neg, ← map_add]
  congr 1
  funext i
  simp only [pow_one, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, nsmul_eq_mul]
  linear_combination -(hzw i)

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
    refine ⟨w, mem_of_mem_lat hT w hw, ?_⟩
    change ((2 : ℕ) : ℚ_[2]) ^ 1 • w = 2 ^ 1 • w
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  · rintro ⟨w, hw, rfl⟩
    refine AddSubgroup.mem_map.mpr ⟨w, AddSubgroup.subset_closure hw, ?_⟩
    change 2 ^ 1 • w = ((2 : ℕ) : ℚ_[2]) ^ 1 • w
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem isOpen_scaled (hT : IsStableLattice D.ρ T) :
    IsOpen (scaled D T 1 : Set (Space D.n)) := by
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

theorem residueAction_one (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (x : Residue D T k) :
    residueAction D T k 1 x = x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueAction D T k 1 (toResidue D T k y) = toResidue D T k y
  rw [residueAction_mk hT]
  congr 1
  apply Subtype.ext
  change D.ρ 1 y = y
  rw [map_one, one_apply_eq_self]

theorem residueAction_mul (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (k : ℕ) (g h : Gal(D.L/D.F))
    (x : Residue D T k) :
    residueAction D T k (g * h) x = residueAction D T k g (residueAction D T k h x) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueAction D T k (g * h) (toResidue D T k y) =
    residueAction D T k g (residueAction D T k h (toResidue D T k y))
  rw [residueAction_mk hT, residueAction_mk hT, residueAction_mk hT]
  congr 1
  apply Subtype.ext
  change D.ρ (g * h) y = D.ρ g (D.ρ h y)
  rw [map_mul, mul_apply_eq_comp]

end B0198.Moment.Cube
