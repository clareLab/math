module

public import B0028.Maximum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0028
open Matrix Finset B0021.Statements
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

theorem exists_rank_sliceMatrix_kron4_ge (S : Tensor4 I K) (W : Tensor4 J K) {a b c d : J}
    (hne : W a b c d ≠ 0) (u v : I → K) :
    ∃ r s, (sliceMatrix S u v).rank ≤ (sliceMatrix (kron4 S W) r s).rank := by
  classical
  let r := fun x : I × J => if x.2 = c then u x.1 else 0
  let s := fun x : I × J => if x.2 = d then v x.1 else 0
  let M := sliceMatrix (kron4 S W) r s
  have eq : M.submatrix (fun i => (i, a)) (fun j => (j, b)) = (W a b c d) • sliceMatrix S u v := by
    ext i j
    change M (i, a) (j, b) = W a b c d * sliceMatrix S u v i j
    unfold M
    rw [sliceMatrix_apply, sliceMatrix_apply, Fintype.sum_prod_type_right, Fintype.sum_eq_single c]
    · rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [Fintype.sum_prod_type_right, Fintype.sum_eq_single d]
      · simp only [s, r, kron4, ite_true, mul_sum]
        exact sum_congr rfl fun _ _ => by ac_rfl
      · intro l ne
        simp [s, ne]
    · intro l ne
      simp [r, ne]
  refine ⟨r, s, ?_⟩
  have h := M.rank_submatrix_le (fun i => (i, a)) (fun j => (j, b))
  rw [eq, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hne)] at h
  exact h

omit [Fintype I] in
theorem tpow_append (S : Tensor4 I K) (n k : ℕ)
    (a b c d : (Fin n → I) × (Fin k → I)) :
    tpow S (n+k) (Fin.appendEquiv n k a) (Fin.appendEquiv n k b)
      (Fin.appendEquiv n k c) (Fin.appendEquiv n k d) =
        kron4 (tpow S n) (tpow S k) a b c d := by
  simp only [tpow, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left,
    Fin.append_right, kron4]

theorem rank_sliceMatrix_pow_le (S : Tensor I K) (n k r : ℕ) (pos : 0 < n) (kp : 0 < k)
    (p : ModePerm) (u v : (Fin n → I) → K)
    {m : ℕ} (hm : Bounded (tensorPower S (k*n+r)) m) :
    (sliceMatrix (curryPerm (tensorPower S n) p) u v).rank ^ k ≤ m := by
  let A := curryPerm S p
  rw [curryPerm_tensorPower]
  by_cases nz : ∃ a b c d, A a b c d ≠ 0
  · obtain ⟨a, b, c, d, hne⟩ := nz
    obtain ⟨u', v', rep⟩ := exists_rank_sliceMatrix_tpow (tpow A n) k u v
    have h₁ := rank_sliceMatrix_equiv _ _ (stack n k) (tpow_stack A n k) u' v'
    have h : tpow A r (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => d) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun _ _ => hne)
    obtain ⟨x, y, le⟩ := exists_rank_sliceMatrix_kron4_ge (tpow A (k*n)) (tpow A r) h
      (u' ∘ (stack n k).symm) (v' ∘ (stack n k).symm)
    have h₂ := rank_sliceMatrix_equiv _ _ (Fin.appendEquiv _ _) (tpow_append A (k*n) r) x y
    have h₃ := hm p (x ∘ (Fin.appendEquiv (k*n) r).symm)
      (y ∘ (Fin.appendEquiv (k*n) r).symm)
    rw [curryPerm_tensorPower] at h₃
    rw [h₁, rep, ← h₂] at le
    exact le.trans h₃
  push Not at nz
  have zero : sliceMatrix (tpow A n) u v = 0 := by
    ext a b
    rw [sliceMatrix_apply]
    have hz (c d : Fin n → I) : tpow A n a b c d = 0 :=
      prod_eq_zero (s := univ) (mem_univ ⟨0, pos⟩) (nz _ _ _ _)
    simp [hz]
  change (sliceMatrix (tpow A n) u v).rank ^ k ≤ _
  rw [zero, rank_zero, zero_pow kp.ne']
  exact Nat.zero_le _

end
end B0028
