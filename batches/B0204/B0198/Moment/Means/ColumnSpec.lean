module

public import B0198.Moment.Means.ResidualKernel
public import B0198.Moment.Means.ExtendedAction
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum} {T : Set (Space D.n)}

theorem finite_lowColumns (hT : IsStableLattice D.ρ T) : {v | IsLowColumn D T v}.Finite := by
  have : IsGalois D.F D.L := {}
  have := residue_finite hT
  have hK := isOpen_residueKernel hT
  rw [← fixingSubgroup_residualField hT] at hK
  have := Subgroup.quotient_finite_of_isOpen _ hK
  let e : (Gal(D.L/D.F) ⧸ (residualField D T).fixingSubgroup → Residue D T 1) →
      Gal(D.L/D.F) → Residue D T 1 :=
    fun f g => f (QuotientGroup.mk g)
  refine (Set.finite_range e).subset fun v hv => ?_
  refine ⟨fun q => v q.out, funext fun g => ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (residualField D T).fixingSubgroup g
  change v (QuotientGroup.mk g : Gal(D.L/D.F) ⧸ (residualField D T).fixingSubgroup).out = v g
  rw [hh]
  exact hv.2.2 g h h.2

theorem lowColumns_spec (hT : IsStableLattice D.ρ T) (v : Gal(D.L/D.F) → Residue D T 1) :
    v ∈ lowColumns D T ↔ IsLowColumn D T v := by
  have ex : ∃ s : Finset (Gal(D.L/D.F) → Residue D T 1), ∀ v, v ∈ s ↔ IsLowColumn D T v :=
    ⟨(finite_lowColumns hT).toFinset, fun v => (finite_lowColumns hT).mem_toFinset⟩
  exact Classical.epsilon_spec ex v

theorem column_isLowColumn (d : LowDatum D) : IsLowColumn D d.lattice d.column :=
  (lowColumns_spec (lowLattice_isStable d) d.column).mp d.2.2

theorem column_crossed (d : LowDatum D) (g h : Gal(D.L/D.F)) :
    d.column (g * h) = d.column g + residueAction D d.lattice 1 g (d.column h) :=
  (column_isLowColumn d).2.1 g h

theorem column_zero_of_mem (d : LowDatum D) (h : Gal(D.L/D.F))
    (hh : h ∈ residueKernel (lowLattice_stable d)) : d.column h = 0 := by
  have hh' : h ∈ (residualField D d.lattice).fixingSubgroup := by
    rw [fixingSubgroup_residualField (lowLattice_isStable d)]
    exact hh
  have h1 := (column_isLowColumn d).2.2 1 h hh'
  rw [one_mul] at h1
  rw [h1]
  exact column_one d (column_crossed d)

end B0198.Moment.Means
