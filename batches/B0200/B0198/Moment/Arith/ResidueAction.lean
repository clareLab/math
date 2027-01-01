module

public import B0198.Moment.Arith.EnlargedSet

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment

variable {D : Datum}

theorem subset_lat (T : Set (Space D.n)) : T ⊆ Lat D T := AddSubgroup.subset_closure

theorem rho_mem_lat {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (g : Gal(D.L/D.F))
    {y : Space D.n} (hy : y ∈ Lat D T) : D.ρ g y ∈ Lat D T :=
  subset_lat T (hT.2 g y (mem_of_mem_lat D hT hy))

theorem toResidue_eq_iff {T : Set (Space D.n)} {k : ℕ} (y z : Lat D T) :
    toResidue D T k y = toResidue D T k z ↔
      ∃ w ∈ Lat D T, (z : Space D.n) - y = 2 ^ k • w := by
  constructor
  · intro h
    obtain ⟨w, hw, hwe⟩ :=
      AddSubgroup.mem_map.mp (AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq.mp h))
    refine ⟨w, hw, ?_⟩
    rw [sub_eq_neg_add]
    exact hwe.symm
  · rintro ⟨w, hw, h⟩
    refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr
      (AddSubgroup.mem_map.mpr ⟨w, hw, ?_⟩))
    change 2 ^ k • w = -(y : Space D.n) + z
    rw [← sub_eq_neg_add, h]

theorem toResidue_surjective (T : Set (Space D.n)) (k : ℕ) :
    Function.Surjective (toResidue D T k) :=
  QuotientAddGroup.mk_surjective

theorem residueAction_mk {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ)
    (g : Gal(D.L/D.F)) (y : Lat D T) :
    residueAction D T k g (toResidue D T k y) =
      toResidue D T k ⟨D.ρ g y, rho_mem_lat hT g y.2⟩ := by
  have hex : ∃ x', ∃ y' z : Lat D T, toResidue D T k y = toResidue D T k y' ∧
      x' = toResidue D T k z ∧ (z : Space D.n) = D.ρ g y' :=
    ⟨_, y, ⟨D.ρ g y, rho_mem_lat hT g y.2⟩, rfl, rfl, rfl⟩
  obtain ⟨y', z, h1, h2, h3⟩ := Classical.epsilon_spec hex
  unfold residueAction
  rw [h2, toResidue_eq_iff]
  obtain ⟨w, hw, hwe⟩ := (toResidue_eq_iff y y').mp h1
  refine ⟨-(D.ρ g w), neg_mem (rho_mem_lat hT g hw), ?_⟩
  have hy' : (y' : Space D.n) = y + 2 ^ k • w := by
    rw [← hwe]
    abel
  change D.ρ g y - z = _
  rw [h3, hy', map_add, map_nsmul, smul_neg]
  abel

theorem residueAction_one {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ)
    (x : Residue D T k) : residueAction D T k 1 x = x := by
  obtain ⟨y, rfl⟩ := toResidue_surjective T k x
  rw [residueAction_mk hT]
  congr 1
  ext
  simp

theorem residueAction_mul {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ)
    (g h : Gal(D.L/D.F)) (x : Residue D T k) :
    residueAction D T k (g * h) x = residueAction D T k g (residueAction D T k h x) := by
  obtain ⟨y, rfl⟩ := toResidue_surjective T k x
  rw [residueAction_mk hT, residueAction_mk hT, residueAction_mk hT]
  congr 1
  ext
  simp

theorem residueAction_add {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ)
    (g : Gal(D.L/D.F)) (x x' : Residue D T k) :
    residueAction D T k g (x + x') = residueAction D T k g x + residueAction D T k g x' := by
  obtain ⟨y, rfl⟩ := toResidue_surjective T k x
  obtain ⟨y', rfl⟩ := toResidue_surjective T k x'
  have e : toResidue D T k y + toResidue D T k y' = toResidue D T k (y + y') := rfl
  rw [e, residueAction_mk hT, residueAction_mk hT, residueAction_mk hT]
  change _ = toResidue D T k (_ + _)
  congr 1
  ext
  simp

theorem residueAction_eq_self {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    {g : Gal(D.L/D.F)} (hg : ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1)
    (x : Residue D T 1) : residueAction D T 1 g x = x := by
  obtain ⟨y, rfl⟩ := toResidue_surjective T 1 x
  rw [residueAction_mk hT, eq_comm, toResidue_eq_iff]
  obtain ⟨w, hw, hwe⟩ := AddSubgroup.mem_map.mp (hg y y.2)
  exact ⟨w, hw, hwe.symm⟩

theorem residueAction_eq_self_of_mem_closure {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    {g : Gal(D.L/D.F)}
    (hg : g ∈ Subgroup.closure {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1})
    (x : Residue D T 1) : residueAction D T 1 g x = x := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem h hh => exact residueAction_eq_self hT hh x
  | one => exact residueAction_one hT 1 x
  | mul a b _ _ iha ihb => rw [residueAction_mul hT, ihb, iha]
  | inv a _ iha =>
    calc residueAction D T 1 a⁻¹ x
        = residueAction D T 1 a (residueAction D T 1 a⁻¹ x) := (iha _).symm
      _ = x := by rw [← residueAction_mul hT, mul_inv_cancel, residueAction_one hT]

theorem residueAction_eq_self_of_mem_residualField {T : Set (Space D.n)}
    (hT : IsStableLattice D.ρ T) {g : Gal(D.L/D.F)}
    (hg : g ∈ (residualField D T).fixingSubgroup) (x : Residue D T 1) :
    residueAction D T 1 g x = x := by
  set N := Subgroup.closure
    {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1}
  have hc : IsClosed (N : Set Gal(D.L/D.F)) :=
    Subgroup.isClosed_of_isOpen _ (isOpen_closure_residual D hT)
  have he : (IntermediateField.fixedField N).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, hc⟩
  have hg' : g ∈ (IntermediateField.fixedField N).fixingSubgroup := hg
  rw [he] at hg'
  exact residueAction_eq_self_of_mem_closure hT hg' x

end B0198.Moment.Arith
