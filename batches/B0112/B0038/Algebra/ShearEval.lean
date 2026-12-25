module

public import B0038.Algebra.Shear
public import B0038.Algebra.Resultant

@[expose] public section

namespace B0038

open Polynomial

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem ev2_C_mul [FiniteDimensional k V] (T U : Module.End k V) (q : k[X]) (Q : k[X][X]) :
    ev2 T U (C q * Q) = aeval T q * ev2 T U Q := by
  have hn : (C q * Q).natDegree < Q.natDegree + 1 := Nat.lt_succ_of_le (natDegree_C_mul_le q Q)
  rw [ev2_eq_sum T U hn, ev2_eq_sum T U (Nat.lt_succ_self _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_C_mul, map_mul, mul_assoc]

theorem ev2_X_pow [FiniteDimensional k V] (T U : Module.End k V) (D : ℕ) :
    ev2 T U (X ^ D) = U ^ D := by
  simp [ev2]

theorem boxLE_shearX (D : ℕ) : BoxLE (D + 1) (C X + X ^ D : k[X][X]) := by
  refine ⟨(natDegree_add_le _ _).trans ?_, fun b => ?_⟩
  · rw [natDegree_C, natDegree_X_pow]
    omega
  · rw [coeff_add, coeff_C, coeff_X_pow]
    refine (natDegree_add_le _ _).trans ?_
    split_ifs <;> simp

theorem rk_ev2_shear_sub_le [FiniteDimensional k V] (F G : Module.End k V) (D N : ℕ)
    (f : k[X][X]) (hf : BoxLE N f) :
    rk (ev2 F G f - ev2 (F - G ^ D) G (shear D f)) ≤
      (N + 1) * ((N + 1) * (N * (N * (D + 1) * (N * (D + 1) + 1) ^ 4 * rk (comm F G)))) := by
  set T := F - G ^ D with hT
  have hTG : comm T G = comm F G := by
    rw [hT, comm_sub_left, comm_pow_self, sub_zero]
  have hp : BoxLE (D + 1) (C X + X ^ D : k[X][X]) := boxLE_shearX D
  have hevp : ev2 T G (C X + X ^ D) = F := by
    rw [ev2_add, ev2_C, aeval_X, ev2_X_pow, hT, sub_add_cancel]
  have e1 : ev2 F G f = ∑ b ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1),
      (f.coeff b).coeff a • (F ^ a * G ^ b) := by
    rw [ev2_eq_sum F G hf.natDegree_lt]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aeval_eq_sum_range' (hf.coeff_lt b), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => smul_mul_assoc _ _ _
  have e2 : ev2 T G (shear D f) = ∑ b ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1),
      (f.coeff b).coeff a • (ev2 T G ((C X + X ^ D) ^ a) * G ^ b) := by
    conv_lhs => rw [f.as_sum_range' (N + 1) hf.natDegree_lt]
    rw [map_sum, ev2_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => rw [(f.coeff b).as_sum_range' (N + 1) (hf.coeff_lt b)]
    rw [map_sum, map_sum, ev2_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [shear_monomial, mul_assoc, ev2_C_mul, X_pow_eq_monomial b, ev2_mul_monomial, map_one,
      one_mul, aeval_C, ← Algebra.smul_def]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  have key : ∀ a ∈ Finset.range (N + 1), rk (ev2 T G ((C X + X ^ D) ^ a) - ev2 T G
  (C X + X ^ D) ^ a) ≤
      N * (N * (D + 1) * (N * (D + 1) + 1) ^ 4 * rk (comm F G)) := by
    intro a ha
    have ha' : a ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    refine (rk_ev2_pow_sub_le T G hp a).trans ?_
    rw [hTG]
    have h1 : a * (D + 1) ≤ N * (D + 1) := Nat.mul_le_mul_right _ ha'
    have h2 : (a * (D + 1) + 1) ^ 4 ≤ (N * (D + 1) + 1) ^ 4 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) 4
    exact Nat.mul_le_mul ha' (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2))
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _
    ((N + 1) * (N * (N * (D + 1) * (N * (D + 1) + 1) ^ 4 * rk (comm F G)))) fun b _ => ?_).trans
    (by simp))
  rw [← Finset.sum_sub_distrib]
  refine (rk_sum_le _ _).trans ((sum_le_of_le _ _
    (N * (N * (D + 1) * (N * (D + 1) + 1) ^ 4 * rk (comm F G))) fun a ha => ?_).trans (by simp))
  rw [← smul_sub, ← sub_mul, show F ^ a = ev2 T G (C X + X ^ D) ^ a by rw [hevp]]
  refine (rk_smul_le _ _).trans ((rk_mul_le_left _ _).trans ?_)
  rw [rk_sub_comm]
  exact key a ha

end

end B0038
