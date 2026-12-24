module

public import B0103.Basic.Degree

@[expose] public section

namespace B0103

open Finset

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem hasDegreeAtMost_foldr {k : ℕ} {f : A → B} (hf : HasDegreeAtMost k f) (l : List A)
    (hl : k + 1 ≤ l.length) : l.foldr fwdDiff f = 0 := by
  rw [← List.take_append_drop (l.length - (k + 1)) l, List.foldr_append]
  obtain ⟨h, hh⟩ := exists_ofFn_eq (k + 1) (l.drop (l.length - (k + 1))) (by
    rw [List.length_drop]; omega)
  have h0 : (l.drop (l.length - (k + 1))).foldr fwdDiff f = 0 := by
    rw [← hh]
    funext x
    exact hf h x
  rw [h0, ← iteratedFwdDiff_apply, map_zero]

theorem foldr_replicate_append (h : A) (m : ℕ) (l : List A) (f : A → B) :
    (List.replicate m h ++ l).foldr fwdDiff f = (fwdDiff h)^[m] (l.foldr fwdDiff f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.foldr_cons, ih, Function.iterate_succ_apply']

theorem nsmul_fwdDiff_eq {N : ℕ} {h : A} (hN : N • h = 0) (hN1 : 1 ≤ N) (g : A → B) :
    N • fwdDiff h g =
      -∑ j ∈ range (N - 1), N.choose (j + 1 + 1) • (fwdDiff h)^[j + 1 + 1] g := by
  funext y
  have key := shift_eq_sum_fwdDiff_iter h g N y
  rw [hN, add_zero] at key
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.choose_zero_right, one_smul,
    Function.iterate_zero, id_eq, zero_add, Nat.choose_one_right, Function.iterate_one] at key
  have h3 : ∑ j ∈ range M, (M + 1).choose (j + 1 + 1) • (fwdDiff h)^[j + 1 + 1] g y +
      (M + 1) • fwdDiff h g y = 0 := by
    rw [← add_right_cancel_iff (a := g y), zero_add]
    exact key.symm
  rw [Pi.smul_apply, Pi.neg_apply, Finset.sum_apply, Nat.add_sub_cancel]
  simp only [Pi.smul_apply]
  exact eq_neg_of_add_eq_zero_right h3

theorem nsmul_pow_fwdDiff_foldr {k N : ℕ} (hN1 : 1 ≤ N) {f : A → B}
    (hf : HasDegreeAtMost k f) :
    ∀ t : ℕ, ∀ (h : A) (l : List A), N • h = 0 → k ≤ l.length + t →
      N ^ t • fwdDiff h (l.foldr fwdDiff f) = 0 := by
  intro t
  induction t with
  | zero =>
    intro h l _ hl
    rw [pow_zero, one_smul]
    exact hasDegreeAtMost_foldr hf (h :: l) (by simp; omega)
  | succ t ih =>
    intro h l hN hl
    rw [pow_succ, mul_smul, nsmul_fwdDiff_eq hN hN1, smul_neg, Finset.smul_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_comm, Function.iterate_succ_apply', ← foldr_replicate_append,
      ih h _ hN (by simp; omega), smul_zero]

theorem nsmul_pow_sub_eq_zero {k N : ℕ} (hN1 : 1 ≤ N) (hNA : ∀ a : A, N • a = 0) {f : A → B}
    (hf : HasDegreeAtMost k f) (x : A) : N ^ k • (f x - f 0) = 0 := by
  have h := congrFun (nsmul_pow_fwdDiff_foldr hN1 hf k x [] (hNA x) (by simp)) 0
  simpa [fwdDiff] using h

end B0103
