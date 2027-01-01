module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

namespace B0198.RamifiedCharacters

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lattice_add_mem (M : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p]))
    {x y : Fin n → ℚ_[p]} (hx : x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1})
    (hy : y ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}) : x + y ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1} := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨s + t, fun i => (IsUltrametricDist.norm_add_le_max (s i) (t i)).trans
    (max_le (hs i) (ht i)), map_add M s t⟩

theorem lattice_smul_mem (M : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p])) {r : ℚ_[p]}
    (hr : ‖r‖ ≤ 1) {x : Fin n → ℚ_[p]} (hx : x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}) :
    r • x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1} := by
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨r • s, fun i => ?_, map_smul M r s⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  calc ‖r‖ * ‖s i‖ ≤ 1 * 1 := mul_le_mul hr (hs i) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_prime_pow_le_one (k : ℕ) : ‖(p : ℚ_[p]) ^ k‖ ≤ 1 := by
  have h := Padic.norm_int_le_one (p := p) (p : ℤ)
  push_cast at h
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h

theorem isOpen_unit_ball : IsOpen {x : Fin n → ℚ_[p] | ∀ i, ‖x i‖ ≤ 1} := by
  have h : {x : Fin n → ℚ_[p] | ∀ i, ‖x i‖ ≤ 1} =
      Set.univ.pi fun _ => Metric.closedBall (0 : ℚ_[p]) 1 := by
    ext x
    simp [Set.mem_pi]
  rw [h]
  exact isOpen_set_pi Set.finite_univ fun _ _ => IsUltrametricDist.isOpen_closedBall 0 one_ne_zero

theorem open_lattice : Statements.OpenLattice := by
  intro p _ n M T
  refine ⟨fun x hx y hy => lattice_add_mem M hx hy, fun r hr x hx => lattice_smul_mem M hr hx,
    fun k => ?_⟩
  have hc : ((p : ℚ_[p]) ^ k) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  let E := (M.trans (LinearEquiv.smulOfNeZero ℚ_[p] (Fin n → ℚ_[p]) _ hc)).toContinuousLinearEquiv
  have h : (fun x => (p : ℚ_[p]) ^ k • x) '' T = E '' {x | ∀ i, ‖x i‖ ≤ 1} := by
    simp only [T, Set.image_image]
    rfl
  rw [h]
  exact E.isOpenMap _ isOpen_unit_ball

end B0198.RamifiedCharacters
