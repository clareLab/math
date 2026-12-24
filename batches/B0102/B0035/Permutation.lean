module

public import B0035.Defs

@[expose] public section

open Finset

namespace B0035
open Statements

noncomputable section

def pm (n : ℕ) (σ : Equiv.Perm (ZMod n)) : Matrix (ZMod n) (ZMod n) ℝ :=
  fun i u => if σ i = u then 1 else 0

end

variable {n a : ℕ} [NeZero n]

theorem sum_pm (σ : Equiv.Perm (ZMod n)) (i : ZMod n) (F : ZMod n → ℝ) :
    ∑ u, pm n σ i u * F u = F (σ i) := by
  simp [pm]

theorem pm_mem (σ : Equiv.Perm (ZMod n)) : pm n σ ∈ doublyStochastic ℝ (ZMod n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i u => by unfold pm; split_ifs <;> norm_num, fun i => ?_, fun u => ?_⟩
  · simpa using sum_pm σ i (fun _ => 1)
  · simp [pm, ← Equiv.eq_symm_apply]

omit [NeZero n] in
theorem pm_isBInt (σ : Equiv.Perm (ZMod n)) : IsBInt n 1 (pm n σ) := fun i u =>
  ⟨if σ i = u then 1 else 0, by unfold pm; split_ifs <;> simp⟩

omit [NeZero n] in
theorem pm_refl : pm n (Equiv.refl (ZMod n)) = 1 := by
  ext i u
  by_cases h : i = u <;> simp [pm, Matrix.one_apply, h]

theorem cost_pm (σ : Equiv.Perm (ZMod n)) :
    cost n a (pm n σ) = ∑ i, ∑ j, |(aadj n a i j : ℝ) - badj n a (σ i) (σ j)| := by
  unfold cost
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ u, ∑ v, pm n σ i u * pm n σ j v * |(aadj n a i j : ℝ) - badj n a u v|
      = pm n σ i u * |(aadj n a i j : ℝ) - badj n a u (σ j)| := by
    intro u
    calc ∑ v, pm n σ i u * pm n σ j v * |(aadj n a i j : ℝ) - badj n a u v|
        = pm n σ i u * ∑ v, pm n σ j v * |(aadj n a i j : ℝ) - badj n a u v| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ = pm n σ i u * |(aadj n a i j : ℝ) - badj n a u (σ j)| := by
          congr 1
          exact sum_pm σ j (fun v => |(aadj n a i j : ℝ) - badj n a u v|)
  rw [Finset.sum_congr rfl fun u _ => h u]
  exact sum_pm σ i (fun u => |(aadj n a i j : ℝ) - badj n a u (σ j)|)

end B0035
