module

public import B0050.Counting
public import B0050.Elimination
public import B0050.Existence

@[expose] public section

namespace B0050

open Polynomial Module Finset

universe u v

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

open Classical in
theorem exists_kernel_summands [FiniteDimensional F V] (A B : Module.End F V) :
    ∃ (ι : Type u) (_ : Fintype ι) (D : CyclicDecomposition A ι) (L : Finset ι),
      (∀ k ∉ L, cyclicSubspace A (D.gen k) ≤ LinearMap.ker (A * B - B * A)) ∧
      ∀ i, (L.filter (fun k => D.prime k = D.prime i ∧ D.exponent k = D.exponent i)).card ≤
        finrank F (LinearMap.range (A * B - B * A)) := by
  obtain ⟨ι, hι, ⟨D0⟩⟩ := exists_cyclicDecomposition A
  obtain ⟨D, hp, he, L, hL, hc⟩ := D0.exists_decomposition_le_ker (A * B - B * A)
  refine ⟨ι, hι, D, L, hL, fun i => ?_⟩
  simp only [hp, he]
  exact hc i

theorem exists_commuting_approximation [FiniteDimensional F V] (A B : Module.End F V) :
    ∃ B' : Module.End F V, A * B' = B' * A ∧
      finrank F (LinearMap.range (B - B')) ≤
        ((minpoly F A).natDegree + 1).choose 2 * finrank F (LinearMap.range (A * B - B * A)) := by
  classical
  obtain ⟨ι, hι, D, L, hL, hc⟩ := exists_kernel_summands A B
  set r := finrank F (LinearMap.range (A * B - B * A))
  let y : ι → V := fun k => if k ∈ L then 0 else D.gen k
  have hy : ∀ k, aeval A (D.prime k ^ D.exponent k) (y k) = 0 := fun k => by
    by_cases hk : k ∈ L
    · simp [y, hk]
    · simp only [y, hk, ite_false]
      exact D.aeval_gen k
  have hyk : ∀ k, cyclicSubspace A (y k) ≤ LinearMap.ker (A * B - B * A) := fun k => by
    by_cases hk : k ∈ L
    · rintro _ ⟨w, rfl⟩
      simp [y, hk, cyclicMap_apply]
    · simp only [y, hk, ite_false]
      exact hL k hk
  refine ⟨B * D.lift y hy, ?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    obtain ⟨a, rfl⟩ := D.exists_sum v
    have hmem : ∑ k, aeval A (a k) (y k) ∈ LinearMap.ker (A * B - B * A) :=
      Submodule.sum_mem _ fun k _ => hyk k (aeval_mem_cyclicSubspace _ _)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hmem
    simp only [mul_apply_eq_comp]
    rw [D.lift_commute y hy, D.lift_sum y hy]
    exact hmem
  · refine (D.finrank_range_le (B - B * D.lift y hy) L fun k hk w => ?_).trans ?_
    · rw [LinearMap.sub_apply, mul_apply_eq_comp, D.lift_aeval_gen y hy]
      simp [y, hk]
    · rw [mul_comm]
      exact sum_natDegree_le D.prime D.exponent (fun i => ⟨D.monic i, D.irreducible i⟩)
        (minpoly F A) (minpoly.ne_zero (Algebra.IsIntegral.isIntegral A))
        (fun i => D.dvd_of_aeval_eq_zero _ (minpoly.aeval F A) i)
        (fun x => r * (x + 1).choose 2) (by simp)
        (fun a b => by rw [← mul_add]; exact Nat.mul_le_mul_left r (choose_two_add_le a b))
        (fun a b h => Nat.mul_le_mul_left r (Nat.choose_le_choose 2 (Nat.add_le_add_right h 1)))
        (fun _ _ => r) (fun E => by rw [← mul_sum, sum_range_id_eq_choose]) L hc

end B0050
