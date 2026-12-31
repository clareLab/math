module

public import B0198.Statements.Main
public import Mathlib.NumberTheory.Padics.PadicIntegers

@[expose] public section

noncomputable section

namespace B0198.Twists

theorem norm_two_pow (m : ℕ) : ‖(2 : ℚ_[2]) ^ m‖ = (1 / 2 : ℝ) ^ m := by
  have h := Padic.norm_p (p := 2)
  rw [norm_pow]
  norm_num at h ⊢
  rw [h]

theorem exists_pow_smul_mem {n : ℕ} (T : Set (Space n))
    (hT : ∃ M : Space n ≃ₗ[ℚ_[2]] Space n, T = M '' integralPoints n)
    (R : Module.End ℚ_[2] (Space n)) : ∃ m : ℕ, ∀ x ∈ T, (2 : ℚ_[2]) ^ m • R x ∈ T := by
  obtain ⟨M, rfl⟩ := hT
  let R' := M.symm.toLinearMap ∘ₗ R ∘ₗ M.toLinearMap
  let q : Fin n → Fin n → ℚ_[2] := fun j i => R' (fun k => if j = k then 1 else 0) i
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∑ j, ∑ i, ‖q j i‖ < 2 ^ m :=
    pow_unbounded_of_one_lt _ (by norm_num)
  refine ⟨m, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(2 : ℚ_[2]) ^ m • R' y, fun i => ?_, by simp [R']⟩
  have e : ((2 : ℚ_[2]) ^ m • R' y) i = ∑ j, y j * ((2 : ℚ_[2]) ^ m * q j i) := by
    rw [LinearMap.pi_apply_eq_sum_univ R' y, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, q]
    ring
  rw [e]
  refine (PadicInt.mem_subring_iff 2).mp (Subring.sum_mem _ fun j _ => mul_mem
    ((PadicInt.mem_subring_iff 2).mpr (hy j)) ?_)
  rw [PadicInt.mem_subring_iff, norm_mul, norm_two_pow]
  have h1 : ‖q j i‖ ≤ 2 ^ m := by
    refine le_trans ?_ hm.le
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ i, ‖q j i‖)
      (fun j _ => Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun i => ‖q j i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)
  calc (1 / 2 : ℝ) ^ m * ‖q j i‖ ≤ (1 / 2) ^ m * 2 ^ m := by gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

end B0198.Twists
