module

public import B0198.RamifiedCharacters.Algebra.CompactSpan
import Mathlib.Algebra.Module.Lattice.Full
import Mathlib.LinearAlgebra.Dimension.Free

public section

namespace B0198.RamifiedCharacters

open Module

theorem padic_lattice_basis : Statements.PadicLatticeBasis := by
  intro p _ n V B
  let f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] V :=
    { toFun := fun x i => (x i : ℚ_[p])
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  constructor
  · have eq : (f.range : Set V) = B := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩ i
        exact (y i).property
      intro hx
      exact ⟨fun i => ⟨x i, hx i⟩, rfl⟩
    refine ⟨f.range, eq, ?_, Submodule.fg_range f⟩
    have ball : IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1} := by
      simpa only [Metric.closedBall, dist_eq_norm_sub, sub_zero] using
        IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero
    have inter : B = ⋂ i : Fin n, {x : V | ‖x i‖ ≤ 1} := by
      ext x
      simp [B]
    rw [eq, inter]
    apply isOpen_iInter_of_finite
    intro i
    have h : Continuous (fun x : V => x i) := continuous_apply i
    exact ball.preimage h
  intro M fg full
  let _ : Submodule.IsLattice ℚ_[p] M := Submodule.IsLattice.of_fg ℚ_[p] fg
  let _ : Submodule.IsFullLattice ℚ_[p] M := { span_eq_top := full }
  let _ := Submodule.IsLattice.free ℚ_[p] M
  let _ := Submodule.IsLattice.finite ℚ_[p] M
  have rank : finrank ℤ_[p] M = n := by
    rw [Submodule.IsFullLattice.finrank_eq ℚ_[p] M]
    simp [V]
  let b := finBasisOfFinrankEq ℤ_[p] M rank
  let e := (b.extendOfIsFullLattice ℚ_[p]).equivFun.symm
  have eq (z : Fin n → ℤ_[p]) : e (f z) = (b.equivFun.symm z).val := by
    change (b.extendOfIsFullLattice ℚ_[p]).equivFun.symm (f z) = M.subtype (b.equivFun.symm z)
    rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Basis.extendOfIsFullLattice_apply, map_smul]
    exact IsScalarTower.algebraMap_smul ℚ_[p] (z i) (b i).val
  refine ⟨e, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    let y : M := ⟨x, hx⟩
    refine ⟨f (b.equivFun y), fun i => (b.equivFun y i).property, ?_⟩
    rw [eq, LinearEquiv.symm_apply_apply]
  rintro _ ⟨x, hx, rfl⟩
  let z : Fin n → ℤ_[p] := fun i => ⟨x i, hx i⟩
  change e (f z) ∈ M
  rw [eq]
  exact (b.equivFun.symm z).property

end B0198.RamifiedCharacters
