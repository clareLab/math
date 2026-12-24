module

public import B0055.TopForm
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

namespace B0055

open Finset Function Statements

variable {p : ℕ} [hp : Fact p.Prime] {V G : Type} [AddCommGroup V] [Module (ZMod p) V]
  [AddCommGroup G]

omit hp in
theorem sum_choose_fwdDiff_iter (p : ℕ) [Module (ZMod p) V] (f : V → G) (v y : V) :
    ∑ k ∈ range (p + 1), p.choose k • (fwdDiff v)^[k] f y = f y := by
  rw [← shift_eq_sum_fwdDiff_iter v f p y, nsmul_prime_eq_zero, add_zero]

omit [Module (ZMod p) V] hp in
theorem Statements.IsNonclassicalPoly.iterate_fwdDiff {D : ℕ} {P : V → G}
    (hP : IsNonclassicalPoly D P) (v : V) (n : ℕ) :
    IsNonclassicalPoly (D - n) ((_root_.fwdDiff v)^[n] P) := by
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    rw [iterate_succ']
    simpa [Nat.sub_sub] using ih.fwdDiff v

omit [Module (ZMod p) V] hp in
theorem fwdDiff_iter_eq_zero {D : ℕ} {P : V → G} (hP : IsNonclassicalPoly D P) (v : V) {n : ℕ}
    (hn : D < n) (y : V) : (fwdDiff v)^[n] P y = 0 := by
  rw [fwdDiff_iter_eq_cubeDiff, cubeDiff_eq_mixedDiff]
  exact hP.mixedDiff_eq_zero (by rw [card_univ, Fintype.card_fin]; exact hn) _ _

omit [Module (ZMod p) V] hp in
theorem isNonclassicalPoly_cubeDiff {D r : ℕ} {P : V → G} (hP : IsNonclassicalPoly D P)
    (w : Fin r → V) : IsNonclassicalPoly (D - r) (fun y => cubeDiff P w y) := by
  have := hP.diff w univ
  rw [card_univ, Fintype.card_fin] at this
  convert this using 1
  funext y
  exact cubeDiff_eq_mixedDiff _ _ _

theorem nsmul_fwdDiff_eq_zero (e : ℕ) : e ≤ p - 1 → ∀ (f : V → G), IsNonclassicalPoly e f →
    ∀ v y, p • fwdDiff v f y = 0 := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro he f hf v y
  have hp2 := hp.out.two_le
  have hsum := sum_choose_fwdDiff_iter p f v y
  rw [sum_eq_add_of_mem 0 1 (by simp only [mem_range]; omega) (by simp only [mem_range]; omega)
    (by norm_num)] at hsum
  · simpa using hsum
  · intro k hk ⟨hk0, hk1⟩
    have hkp := mem_range.1 hk
    by_cases hke : e < k
    · rw [fwdDiff_iter_eq_zero hf v hke, smul_zero]
    · obtain ⟨c, hc⟩ := hp.out.dvd_choose_self hk0 (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hc, mul_comm, mul_smul, iterate_succ_apply',
        ih (e - m) (by omega) (by omega) _ (hf.iterate_fwdDiff v m) v y, smul_zero]

theorem Statements.IsNonclassicalPoly.nsmul_prime {D : ℕ} {P : V → G}
    (hP : IsNonclassicalPoly D P) : IsNonclassicalPoly (D - (p - 1)) (fun x => p • P x) :=
  fun h x => by
  have hw : ∀ y, cubeDiff (fun x => p • P x) (Fin.tail h) y = p • cubeDiff P (Fin.tail h) y :=
    fun y => by rw [cubeDiff_eq_mixedDiff, mixedDiff_nsmul, cubeDiff_eq_mixedDiff]
  rw [← Fin.cons_self_tail h, cubeDiff_cons, cubeDiff_fwdDiff, hw, hw, ← smul_sub]
  exact nsmul_fwdDiff_eq_zero _ (by omega) _ (isNonclassicalPoly_cubeDiff hP _) (h 0) x

theorem cubeDiff_nsmul_cons {r : ℕ} {P : V → G} (hP : IsNonclassicalPoly (r + p) P) (v : V)
    (w : Fin r → V) (x : V) :
    cubeDiff (fun y => p • P y) (Fin.cons v w) x =
      -cubeDiff P (Fin.append (fun _ : Fin p => v) w) x := by
  have hp2 := hp.out.two_le
  have hw : ∀ y, cubeDiff (fun x => p • P x) w y = p • cubeDiff P w y :=
    fun y => by rw [cubeDiff_eq_mixedDiff, mixedDiff_nsmul, cubeDiff_eq_mixedDiff]
  have hf : IsNonclassicalPoly p (fun y => cubeDiff P w y) := by
    simpa using isNonclassicalPoly_cubeDiff hP w
  rw [cubeDiff_cons, cubeDiff_fwdDiff, hw, hw, ← smul_sub, cubeDiff_append,
    ← fwdDiff_iter_eq_cubeDiff]
  have hsum := sum_choose_fwdDiff_iter p (fun y => cubeDiff P w y) v x
  rw [sum_range_succ, sum_eq_add_of_mem 0 1 (by simp only [mem_range]; omega)
    (by simp only [mem_range]; omega) (by norm_num)] at hsum
  · simp only [Nat.choose_zero_right, iterate_zero, id_eq, one_smul, Nat.choose_one_right,
      iterate_one, Nat.choose_self] at hsum
    refine eq_neg_of_add_eq_zero_left ?_
    have := hsum.trans (add_zero _).symm
    rw [add_assoc] at this
    exact add_left_cancel this
  · intro k hk ⟨hk0, hk1⟩
    have hkp := mem_range.1 hk
    obtain ⟨c, hc⟩ := hp.out.dvd_choose_self hk0 hkp
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hc, mul_comm, mul_smul, iterate_succ_apply',
      nsmul_fwdDiff_eq_zero (p - m) (by omega) _ (hf.iterate_fwdDiff v m) v x, smul_zero]

theorem fwdDiff_iter_eq_zero_of_pow_nsmul (v : V) (j : ℕ) (g : V → G)
    (hg : ∀ y, p ^ j • g y = 0) (y : V) : (fwdDiff v)^[j * (p - 1) + 1] g y = 0 := by
  induction j generalizing g y with
  | zero =>
    simp only [pow_zero, one_smul] at hg
    simp [fwdDiff, hg]
  | succ j ih =>
    have hp2 := hp.out.two_le
    have hg' : ∀ y, p ^ j • (p • g) y = 0 := fun y => by
      rw [Pi.smul_apply, ← mul_smul, ← pow_succ]
      exact hg y
    have h0 : fwdDiff v (p • (fwdDiff v)^[j * (p - 1)] g) = 0 := by
      funext z
      rw [← fwdDiff_iter_const_smul, ← iterate_succ_apply' (fwdDiff v)]
      exact ih (p • g) hg' z
    have hk : ∀ k, 1 ≤ k → p • (fwdDiff v)^[k] ((fwdDiff v)^[j * (p - 1)] g) = 0 := by
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [← fwdDiff_iter_const_smul, iterate_succ_apply, h0]
      exact iterate_fixed (by funext z; simp [fwdDiff]) k
    have hsum := sum_choose_fwdDiff_iter p ((fwdDiff v)^[j * (p - 1)] g) v y
    rw [sum_range_succ, sum_eq_single 0] at hsum
    · rw [show (j + 1) * (p - 1) + 1 = p + j * (p - 1) by rw [add_mul, one_mul]; omega,
        iterate_add_apply]
      simpa using hsum
    · intro k hkr hk0
      obtain ⟨c, hc⟩ := hp.out.dvd_choose_self hk0 (mem_range.1 hkr)
      have hky := congrFun (hk k (by omega)) y
      rw [Pi.smul_apply, Pi.zero_apply] at hky
      rw [hc, mul_comm, mul_smul, hky, smul_zero]
    · intro h
      exact absurd (mem_range.2 hp.out.pos) h

end B0055
