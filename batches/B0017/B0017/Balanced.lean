module

public import B0017.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0017.Balanced
open B0017.Statements
open Finset
noncomputable section

def drop (i : Fin 8) (h : SetFunction) : ℝ := h univ - h (univ.erase i)
def prune (i : Fin 8) (h : SetFunction) : SetFunction := h - drop i h • atom i

theorem drop_other (h : SetFunction) {i j : Fin 8} (ne : i ≠ j) :
    drop j (prune i h) = drop j h := by
  simp [prune, drop, atom, ne]
  ring

theorem prune_rank (i : Fin 8) {h : SetFunction} (rep : IsRankFunction h) :
    IsRankFunction (prune i h) := by
  classical
  obtain ⟨K, V, div, add, modu, fd, v, rfl⟩ := rep
  let U := (univ.erase i).sup v
  let g : Fin 8 → Submodule K V := Function.update v i (v i ⊓ U)
  have agree (s : Subsets) (off : i ∉ s) : s.sup g = s.sup v :=
    sup_congr rfl fun j hj => Function.update_of_ne (show j ≠ i by
      rintro rfl
      exact off hj) _ _
  refine ⟨K, V, div, add, modu, fd, g, ?_⟩
  funext s
  change dim (s.sup v) - (dim (univ.sup v) - dim U) * atom i s = dim (s.sup g)
  by_cases on_ : i ∈ s
  · have all : univ.sup v = v i ⊔ U := by
      conv_lhs => rw [← insert_erase (mem_univ i), sup_insert]
    have shift (f : Fin 8 → Submodule K V) : s.sup f = f i ⊔ (s.erase i).sup f := by
      conv_lhs => rw [← insert_erase on_, sup_insert]
    have le : (s.erase i).sup v ≤ U := sup_mono (erase_subset_erase i (subset_univ s))
    have same : (v i ⊓ U) ⊓ (s.erase i).sup v = v i ⊓ (s.erase i).sup v := by
      rw [inf_assoc, inf_of_le_right le]
    have trimmed : g i = v i ⊓ U := Function.update_self ..
    have dim' := balance (v i ⊓ U) ((s.erase i).sup v)
    rw [same] at dim'
    rw [all, shift v, shift g, trimmed, agree (s.erase i) (by simp), atom, ite_eq_left on_]
    linarith only [balance (v i) U, balance (v i) ((s.erase i).sup v), dim']
  rw [agree _ on_, atom, ite_eq_right on_, mul_zero, sub_zero]

def balanced (f : SetFunction →ₗ[ℝ] ℝ) : SetFunction →ₗ[ℝ] ℝ where
  toFun := fun h => f h - ∑ i, f (atom i) * drop i h
  map_add' x y := by
    simp only [map_add, drop, Pi.add_apply, add_sub_add_comm, mul_add, sum_add_distrib]
  map_smul' t x := by
    simp only [map_smul, drop, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sub]
    rw [mul_sub, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring

theorem on_atom (f : SetFunction →ₗ[ℝ] ℝ) (i : Fin 8) : balanced f (atom i) = 0 := by
  have delta (j : Fin 8) : drop j (atom i) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simp [drop, atom, h]
  change f (atom i) - ∑ j, f (atom j) * drop j (atom i) = 0
  simp [delta, mul_ite]

theorem subtract (f : SetFunction →ₗ[ℝ] ℝ) (valid : ∀ h, IsRankFunction h → f h ≤ 0)
    (s : Subsets) (h : SetFunction) (rep : IsRankFunction h) :
    f h - ∑ i ∈ s, f (atom i) * drop i h ≤ 0 := by
  induction s using Finset.induction_on generalizing h with
  | empty => simpa using valid h rep
  | @insert i s off ih =>
    have prev := ih _ (prune_rank i rep)
    have fixed : (∑ j ∈ s, f (atom j) * drop j (prune i h)) =
        ∑ j ∈ s, f (atom j) * drop j h := by
      refine sum_congr rfl fun j hj => ?_
      rw [drop_other h (show i ≠ j by rintro rfl; exact off hj)]
    rw [fixed, prune, map_sub, map_smul, smul_eq_mul] at prev
    rw [sum_insert off]
    linarith only [prev]

theorem nonpos (f : SetFunction →ₗ[ℝ] ℝ) (valid : ∀ h, IsRankFunction h → f h ≤ 0) :
    closedCone IsRankFunction ⊆ {h | balanced f h ≤ 0} := by
  apply closure_minimal
  · rintro _ ⟨n, a, h, cert, rfl⟩
    change balanced f (∑ i, a i • h i) ≤ 0
    rw [map_sum]
    refine sum_nonpos fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (cert i).1
      (subtract f valid univ (h i) (cert i).2)
  exact isClosed_le (balanced f).continuous_of_finiteDimensional continuous_const

open Witness

theorem drop_witness (i : Fin 8) : drop i witnessEntropy = 0 := by
  have same : ∀ j : Fin 8, bits univ = bits (univ.erase j) := by decide +kernel
  rw [drop, witnessEntropy_eq, witnessEntropy_eq, same i, sub_self]

theorem balanced_witness : balanced functional witnessEntropy = 1 := by
  change setScore witnessEntropy - ∑ i, functional (atom i) * drop i witnessEntropy = 1
  simp [drop_witness, separated.1]

def BalancedTests : Set SetFunction :=
  {h | ∀ f : SetFunction →ₗ[ℝ] ℝ, (∀ i, f (atom i) = 0) →
    (∀ v ∈ closedCone IsRankFunction, f v ≤ 0) → f h ≤ 0}

theorem outside : witnessEntropy ∉ BalancedTests := by
  intro hit
  have lower := hit (balanced functional) (on_atom functional)
    (fun v hv => nonpos functional (fun _ rep => rank_function_nonpos rep) hv)
  rw [balanced_witness] at lower
  exact one_pos.not_ge lower

theorem shifted_subset : shiftedCone ⊆ BalancedTests := by
  intro v hv f bal le
  have inside : shiftedCone ⊆ {r | f r ≤ 0} := by
    refine closure_minimal ?_ (isClosed_le f.continuous_of_finiteDimensional continuous_const)
    rintro _ ⟨h, d, mem, rfl⟩
    change f (h - ∑ i, d i • atom i) ≤ 0
    simpa only [map_sub, map_sum, map_smul, bal, smul_zero, sum_const_zero, sub_zero] using le h mem
  exact inside hv

theorem outside_shifted : witnessEntropy ∉ shiftedCone := fun h => outside (shifted_subset h)

end
end B0017.Balanced
