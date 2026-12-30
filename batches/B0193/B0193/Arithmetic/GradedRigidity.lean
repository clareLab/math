module

public import B0193.Statements.Main
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

public section

namespace B0193

theorem graded_rigidity : Statements.GradedRigidity := by
  intro S G _ _ _ _ P _ hP σ b _ hb hunit hg x
  have hall (i : ℕ) (y : S) : σ • y - y ∈ P ^ i := by
    induction i generalizing y with
    | zero => simp
    | succ i ih =>
      let f := Ideal.Quotient.mk (P ^ (i + 1))
      have h (n : ℕ) : f (σ ^ n • y - y) = f (σ • y - y) * (n : S ⧸ P ^ (i + 1)) := by
        induction n with
        | zero => simp
        | succ n hn =>
          have he : f (σ • (σ ^ n • y - y)) = f (σ ^ n • y - y) := by
            apply Ideal.Quotient.eq.mpr
            apply hg
            clear hn
            induction n with
            | zero => simp
            | succ n h' =>
              rw [pow_succ' σ n, mul_smul, ← sub_add_sub_cancel _ (σ ^ n • y)]
              exact add_mem (ih _) h'
          rw [smul_sub, ← mul_smul, ← pow_succ' σ n] at he
          rw [← sub_add_sub_cancel (σ ^ (n + 1) • y) (σ • y) y, map_add, he, hn,
            Nat.cast_succ, mul_add, mul_one]
      have ht := h b
      rw [hb, one_smul, sub_self, map_zero, eq_comm, ← map_natCast f, ← map_mul] at ht
      by_contra hn
      exact hunit (Ideal.mem_prime_of_mul_mem_pow hP hn
        (Ideal.Quotient.eq_zero_iff_mem.mp ht))
  have hz : σ • x - x ∈ ⨅ i : ℕ, P ^ i := Ideal.mem_iInf.mpr fun i => hall i x
  rw [P.iInf_pow_eq_bot_of_isDomain Ideal.IsPrime.ne_top', Ideal.mem_bot, sub_eq_zero] at hz
  exact hz

end B0193
