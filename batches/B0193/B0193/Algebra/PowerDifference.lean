module

public import B0193.Statements.Main
import Mathlib.Algebra.CharP.Lemmas

public section

namespace B0193

theorem power_difference_mem {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {p : ℕ} (hp : p.Prime) (x : R) (n e : ℕ) (U : AddSubgroup M)
    (hu : ∀ y : M, ((1 + x) ^ p ^ n - 1) • y ∈ U)
    (he : ∀ y : M, p ^ e • y ∈ U) :
    ∀ y : M, x ^ (p ^ n * e) • y ∈ U := by
  induction e generalizing U with
  | zero => simpa using he
  | succ e ih =>
    let V := U.comap (nsmulAddMonoidHom p)
    have hv : ∀ y : M, ((1 + x) ^ p ^ n - 1) • y ∈ V :=
      fun y => U.nsmul_mem (hu y) p
    have hex : ∀ y : M, p ^ e • y ∈ V := by
      intro y
      change p • p ^ e • y ∈ U
      rw [← mul_smul, ← pow_succ']
      exact he y
    have hi := ih V hv hex
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (1 : R) x n
    rw [one_pow, mul_one, mul_assoc] at hr
    have hx : x ^ p ^ n = ((1 + x) ^ p ^ n - 1) - p * (x * r) := by
      rw [hr, add_comm (1 : R), add_right_comm, add_sub_cancel_right,
        add_sub_cancel_right]
    intro y
    rw [Nat.mul_succ, add_comm, pow_add, hx, sub_mul, sub_smul, mul_smul]
    apply U.sub_mem (hu _)
    rw [mul_assoc, mul_comm (x * r), mul_smul, Nat.cast_smul_eq_nsmul, mul_smul]
    exact hi _

end B0193
