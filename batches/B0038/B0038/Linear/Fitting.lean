module

public import B0038.Linear.Defect

@[expose] public section

namespace B0038

open Module

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem ker_pow_mono [FiniteDimensional k V] (P : Module.End k V) {i j : ℕ} (h : i ≤ j) :
    LinearMap.ker (P ^ i) ≤ LinearMap.ker (P ^ j) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, mul_apply_eq_comp, hx, map_zero]

theorem finrank_ker_pow_inf_range_pow [FiniteDimensional k V] (P : Module.End k V) (j : ℕ) :
    finrank k ↥(LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) +
        finrank k (LinearMap.ker (P ^ j)) =
      finrank k (LinearMap.ker (P ^ (2 * j))) := by
  have h1 := finrank_map_add_finrank_inf_ker (P ^ j) (LinearMap.range (P ^ j))
  have h2 : (LinearMap.range (P ^ j)).map (P ^ j) = LinearMap.range (P ^ (2 * j)) := by
    rw [two_mul, pow_add, Module.End.mul_eq_comp, LinearMap.range_comp]
  have h3 := rk_add_finrank_ker (P ^ j)
  have h4 := rk_add_finrank_ker (P ^ (2 * j))
  rw [h2] at h1
  unfold rk at h3 h4
  omega

def layer (P : Module.End k V) (j : ℕ) : Submodule k V :=
  (LinearMap.ker (P ^ j)).map (P ^ (j - 1))

theorem layer_le_ker [FiniteDimensional k V] (P : Module.End k V) {j : ℕ}
    (hj : 1 ≤ j) : layer P j ≤ LinearMap.ker P := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hj]
  exact hx

theorem finrank_layer [FiniteDimensional k V] (P : Module.End k V) (j : ℕ) :
    finrank k (layer P j) + finrank k (LinearMap.ker (P ^ (j - 1))) =
      finrank k (LinearMap.ker (P ^ j)) := by
  have h := finrank_map_add_finrank_inf_ker (P ^ (j - 1)) (LinearMap.ker (P ^ j))
  have hle : LinearMap.ker (P ^ (j - 1)) ≤ LinearMap.ker (P ^ j) := ker_pow_mono P (Nat.sub_le j 1)
  rw [inf_eq_left.2 hle] at h
  exact h

@[simp] theorem ker_pow_zero [FiniteDimensional k V] (P : Module.End k V) : LinearMap.ker
    (P ^ 0) = ⊥ := by
  rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]

theorem sum_finrank_layer [FiniteDimensional k V] (P : Module.End k V) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, finrank k (layer P j) = finrank k (LinearMap.ker (P ^ J)) := by
  induction J with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ker_pow_zero, finrank_bot]
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 J), ih]
    have h := finrank_layer P (J + 1)
    rw [Nat.add_sub_cancel] at h
    omega

theorem finrank_ker_pow_le [FiniteDimensional k V] (P : Module.End k V) (m : ℕ) :
    finrank k (LinearMap.ker (P ^ m)) ≤ m * finrank k (LinearMap.ker P) := by
  induction m with
  | zero =>
    rw [ker_pow_zero, finrank_bot]
    exact Nat.zero_le _
  | succ m ih =>
    rw [pow_succ, Module.End.mul_eq_comp, add_mul, one_mul]
    have h := finrank_ker_comp_le P (P ^ m)
    omega

end

end B0038
