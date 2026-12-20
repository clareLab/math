module

public import B0028.Maximum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0028
open Matrix Finset B0021.Statements
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

theorem discard (S : Quad I K) (W : Quad J K) {a b c d : J} (live : W a b c d ≠ 0)
    (u v : I → K) :
    ∃ r s, (cut S u v).rank ≤ (cut (joint S W) r s).rank := by
  classical
  let r := fun x : I × J => if x.2 = c then u x.1 else 0
  let s := fun x : I × J => if x.2 = d then v x.1 else 0
  let M := cut (joint S W) r s
  have eq : M.submatrix (fun i => (i, a)) (fun j => (j, b)) = (W a b c d) • cut S u v := by
    ext i j
    change M (i, a) (j, b) = W a b c d * cut S u v i j
    unfold M
    rw [cut_apply, cut_apply, Fintype.sum_prod_type_right, Fintype.sum_eq_single c]
    · rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [Fintype.sum_prod_type_right, Fintype.sum_eq_single d]
      · simp only [s, r, joint, ite_true, mul_sum]
        exact sum_congr rfl fun _ _ => by ac_rfl
      · intro l ne
        simp [s, ne]
    · intro l ne
      simp [r, ne]
  refine ⟨r, s, ?_⟩
  have h := M.rank_submatrix_le (fun i => (i, a)) (fun j => (j, b))
  rw [eq, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero live)] at h
  exact h

omit [Fintype I] in
theorem append (S : Quad I K) (n k : ℕ)
    (a b c d : (Fin n → I) × (Fin k → I)) :
    repeatQ S (n+k) (Fin.appendEquiv n k a) (Fin.appendEquiv n k b)
      (Fin.appendEquiv n k c) (Fin.appendEquiv n k d) =
        joint (repeatQ S n) (repeatQ S k) a b c d := by
  simp only [repeatQ, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left,
    Fin.append_right, joint]

theorem amplification (S : Tensor I K) (n k r : ℕ) (pos : 0 < n) (kp : 0 < k)
    (p : Frame) (u v : (Fin n → I) → K)
    {m : ℕ} (limit : Bounded (tensorPower S (k*n+r)) m) :
    (cut (read (tensorPower S n) p) u v).rank ^ k ≤ m := by
  let A := read S p
  rw [read_power]
  by_cases nz : ∃ a b c d, A a b c d ≠ 0
  · obtain ⟨a, b, c, d, live⟩ := nz
    obtain ⟨u', v', rep⟩ := multiply (repeatQ A n) k u v
    have grow := cut_rank_equiv _ _ (stack n k) (stack_power A n k) u' v'
    have h : repeatQ A r (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => d) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun _ _ => live)
    obtain ⟨x, y, le⟩ := discard (repeatQ A (k*n)) (repeatQ A r) h
      (u' ∘ (stack n k).symm) (v' ∘ (stack n k).symm)
    have back := cut_rank_equiv _ _ (Fin.appendEquiv _ _) (append A (k*n) r) x y
    have big := limit p (x ∘ (Fin.appendEquiv (k*n) r).symm)
      (y ∘ (Fin.appendEquiv (k*n) r).symm)
    rw [read_power] at big
    rw [grow, rep, ← back] at le
    exact le.trans big
  push Not at nz
  have zero : cut (repeatQ A n) u v = 0 := by
    ext a b
    rw [cut_apply]
    have stop (c d : Fin n → I) : repeatQ A n a b c d = 0 :=
      prod_eq_zero (s := univ) (mem_univ ⟨0, pos⟩) (nz _ _ _ _)
    simp [stop]
  change (cut (repeatQ A n) u v).rank ^ k ≤ _
  rw [zero, rank_zero, zero_pow kp.ne']
  exact Nat.zero_le _

end
end B0028
