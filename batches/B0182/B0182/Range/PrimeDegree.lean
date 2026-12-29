module

public import B0057.ProductDegree
public import B0057.PrimeMultiple
public import B0057.PadicDegree

@[expose] public section

namespace B0182

open Finset Function B0057 B0057.Statements

variable {V A : Type} [AddCommGroup V] [AddCommGroup A] {p : ℕ}

theorem prime_smul_fwdDiff_of_lt (hp : p.Prime) (ht : ∀ x : V, p • x = 0)
    {k : ℕ} (hk : k < p) {P : V → A} (hP : IsNonclassicalPoly k P) (v : V)
    (hc : ∀ x y, p • fwdDiff v P x = p • fwdDiff v P y) (x : V) :
    p • fwdDiff v P x = 0 := by
  have hsum : ∑ i ∈ range (p + 1), p.choose i • (fwdDiff v)^[i] P x = P x := by
    rw [← shift_eq_sum_fwdDiff_iter v P p x, ht, add_zero]
  have htop : (fwdDiff v)^[p] P x = 0 := by
    rw [fwdDiff_iter_eq_cubeDiff, cubeDiff_eq_mixedDiff]
    exact hP.mixedDiff_eq_zero (by simpa using hk) _ _
  have h2 : fwdDiff v (p • fwdDiff v P) = 0 := by
    funext y
    exact sub_eq_zero.2 (hc (y + v) y)
  have he (i : ℕ) (hi : 2 ≤ i) : p • (fwdDiff v)^[i] P x = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
    rw [iterate_succ_apply]
    have e : (fwdDiff v)^[j + 1] (p • fwdDiff v P) = 0 := by
      rw [iterate_succ_apply, h2]
      exact iterate_fixed (by funext _; simp [fwdDiff]) j
    rw [fwdDiff_iter_const_smul] at e
    exact congrFun e x
  have hp' := hp.two_le
  rw [sum_range_succ, htop, smul_zero, add_zero,
    show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hp.pos],
    sum_range_succ', Finset.sum_eq_single 0] at hsum
  · simpa using hsum
  · intro j hj hj0
    have hjp := mem_range.1 hj
    obtain ⟨c, hc'⟩ := hp.dvd_choose_self (Nat.succ_ne_zero j) (by omega : j + 1 < p)
    rw [hc', mul_comm, mul_smul, he _ (by omega), smul_zero]
  · simp
    omega

theorem isNonclassicalPoly_prime_smul (hp : p.Prime) (ht : ∀ x : V, p • x = 0)
    {k : ℕ} {P : V → A} (hP : IsNonclassicalPoly k P) :
    IsNonclassicalPoly (k + 1 - p) (fun x => p • P x) := by
  induction k generalizing P with
  | zero =>
    have e : (fun x => p • P x) = fun _ => p • P 0 :=
      funext fun x => congrArg (p • ·) (eq_of_isNonclassicalPoly_zero hP x 0)
    rw [e]
    exact isNonclassicalPoly_const _ _
  | succ k ih =>
    have h (v : V) := ih ((isNonclassicalPoly_succ_iff _).1 hP v)
    by_cases hk : k + 1 < p
    · have he (x : V) : p • P x = p • P 0 := by
        have h0 := h x
        rw [Nat.sub_eq_zero_of_le hk.le] at h0
        have e := prime_smul_fwdDiff_of_lt hp ht hk hP x
          (eq_of_isNonclassicalPoly_zero h0) 0
        simpa [fwdDiff, smul_sub, sub_eq_zero] using e
      simp_rw [he]
      exact isNonclassicalPoly_const _ _
    · rw [show k + 1 + 1 - p = (k + 1 - p) + 1 by omega, isNonclassicalPoly_succ_iff]
      intro v
      convert h v using 1
      funext y
      exact (smul_sub p (P (y + v)) (P y)).symm

end B0182
