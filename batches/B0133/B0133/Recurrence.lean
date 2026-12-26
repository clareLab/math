module

public import B0133.Statements.Main
public import B0057.CorrelationBound

@[expose] public section

namespace B0133

open Finset B0057
open scoped BigOperators

theorem binomialRecurrence_of_le {p j : ℕ} (h : p ≤ j) :
    binomialRecurrence p j = p * 2 ^ (j - p) := by
  rw [binomialRecurrence]
  simp only [h, ↓reduceIte]

theorem binomialRecurrence_of_lt {p j : ℕ} (h : j < p) :
    binomialRecurrence p j =
      2 ^ (j - 1) + ∑ m ∈ Ico 2 p, p.choose m / p * binomialRecurrence p (m + (j - 1)) := by
  rw [binomialRecurrence]
  simp only [show ¬p ≤ j by omega, ↓reduceIte]
  congr 1
  exact sum_attach (Ico 2 p) fun m => p.choose m / p * binomialRecurrence p (m + (j - 1))

theorem deviation_nsmul_le_binomialRecurrence (p : ℕ) [hp : Fact p.Prime] {Y : Type*}
    [Fintype Y] (g : ℕ → Y → UnitAddCircle)
    (hg : ∀ l, deviation (g (l + 1)) ≤ 2 * deviation (g l))
    (hbin : ∀ l w, ∑ m ∈ range (p + 1), p.choose m • g (m + l) w = g l w) :
    ∀ j, 1 ≤ j → deviation (fun w => p • g j w) ≤ binomialRecurrence p j * deviation (g p) := by
  have hp2 := hp.out.two_le
  suffices H : ∀ d j, p - j = d → 1 ≤ j →
      deviation (fun w => p • g j w) ≤ binomialRecurrence p j * deviation (g p) from
    fun j hj => H _ j rfl hj
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih j hd hj1
  by_cases hpj : p ≤ j
  · rw [binomialRecurrence_of_le hpj]
    push_cast
    have h1 := deviation_nsmul_le (g j) p
    have h2 := deviation_iterate_le g hg p (j - p)
    rw [Nat.add_sub_cancel' hpj] at h2
    calc deviation (fun w => p • g j w) ≤ p * deviation (g j) := h1
      _ ≤ p * (2 ^ (j - p) * deviation (g p)) := by gcongr
      _ = (p * 2 ^ (j - p) : ℝ) * deviation (g p) := by ring
  have hdvd : ∀ m ∈ Ico 2 p, p.choose m = p * (p.choose m / p) := fun m hm =>
    (Nat.mul_div_cancel' (hp.out.dvd_choose_self (by have := (mem_Ico.1 hm).1; omega)
      (mem_Ico.1 hm).2)).symm
  have hrel : ∀ w, p • g j w = -(g (p + (j - 1)) w + ∑ m ∈ Ico 2 p,
      (p.choose m / p) • (p • g (m + (j - 1)) w)) := by
    intro w
    have h := hbin (j - 1) w
    rw [sum_range_succ_eq_add_sum_Ico _ (by omega), Nat.choose_zero_right, one_smul,
      zero_add, sum_eq_sum_Ico_succ_bot (by omega), Nat.choose_one_right,
      Nat.choose_self, one_smul] at h
    have h' : p • g (1 + (j - 1)) w + ∑ m ∈ Ico 2 p, p.choose m • g (m + (j - 1)) w +
        g (p + (j - 1)) w = 0 := by
      have := sub_eq_zero.2 h
      rw [← this]
      abel
    rw [show 1 + (j - 1) = j by omega] at h'
    have hs : ∑ m ∈ Ico 2 p, p.choose m • g (m + (j - 1)) w =
        ∑ m ∈ Ico 2 p, (p.choose m / p) • (p • g (m + (j - 1)) w) := by
      refine sum_congr rfl fun m hm => ?_
      rw [smul_smul, mul_comm, ← hdvd m hm]
    rw [hs] at h'
    rw [eq_neg_iff_add_eq_zero, ← h']
    abel
  have hA := deviation_iterate_le g hg p (j - 1)
  have hK : ∀ m ∈ Ico 2 p, deviation (fun w => p • g (m + (j - 1)) w) ≤
      binomialRecurrence p (m + (j - 1)) * deviation (g p) := fun m hm =>
    ih (p - (m + (j - 1))) (by have := mem_Ico.1 hm; omega) (m + (j - 1)) rfl
      (by have := mem_Ico.1 hm; omega)
  have key : deviation (fun w => p • g j w) ≤ (2 ^ (j - 1) + ∑ m ∈ Ico 2 p,
      ((p.choose m / p : ℕ) : ℝ) * (binomialRecurrence p (m + (j - 1)) : ℝ)) *
        deviation (g p) :=
    calc deviation (fun w => p • g j w)
        = deviation (fun w => g (p + (j - 1)) w + ∑ m ∈ Ico 2 p,
            (p.choose m / p) • (p • g (m + (j - 1)) w)) := by
          simp only [hrel]
          exact deviation_neg _
      _ ≤ deviation (g (p + (j - 1))) + ∑ m ∈ Ico 2 p,
            deviation (fun w => (p.choose m / p) • (p • g (m + (j - 1)) w)) :=
          (deviation_add_le _ _).trans (add_le_add le_rfl (deviation_sum_le _ _))
      _ ≤ 2 ^ (j - 1) * deviation (g p) + ∑ m ∈ Ico 2 p,
            ((p.choose m / p : ℕ) : ℝ) *
              ((binomialRecurrence p (m + (j - 1)) : ℝ) * deviation (g p)) := by
          refine add_le_add hA (sum_le_sum fun m hm => ?_)
          refine (deviation_nsmul_le _ _).trans ?_
          gcongr
          exact hK m hm
      _ = _ := by
          rw [add_mul, sum_mul]
          congr 1
          refine sum_congr rfl fun m _ => ?_
          ring
  refine key.trans (le_of_eq ?_)
  rw [binomialRecurrence_of_lt (by omega)]
  push_cast
  ring

end B0133
