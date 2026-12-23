module

public import SelbergOrthogonality.GapTwo.StandardTwist

@[expose] public section

noncomputable section

open Real Complex Set Filter
open scoped Topology ComplexConjugate

namespace Selberg.GapTwo.Std

theorem finite_nonzero_gap (v : ℕ → ℝ) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n < N, v n ≠ 0 → ε ≤ |v n| := by
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ N ih =>
      obtain ⟨ε,hε,h⟩ := ih
      by_cases he : v N = 0
      · refine ⟨ε,hε,fun n hn hne => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact h n hlt hne
        · exact False.elim (hne he)
      · refine ⟨min ε |v N|,lt_min hε (abs_pos.2 he),fun n hn hne => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact (min_le_left _ _).trans (h n hlt hne)
        · exact min_le_right _ _

theorem log_nAlpha_gap (A : Archimedean) {α : ℝ} (hα : 0 < α) (hd : 0 < A.degree)
    {a : Coeff} (hs : ¬ Spec a A α) : ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, a n ≠ 0 → ε ≤ |rho A α n| / A.degree := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlog.eventually (eventually_ge_atTop (Real.log (nAlpha A α)+1)))
  obtain ⟨ε,hε,hgap⟩ := finite_nonzero_gap (rho A α) N
  refine ⟨min ε 1 / A.degree,div_pos (lt_min hε zero_lt_one) hd,fun n hn => ?_⟩
  have hτ : rho A α n ≠ 0 := by
    intro he
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
    have hx : 0 < nAlpha A α := by
      unfold nAlpha cond
      have hprod : 0 < ∏ j, A.weight j ^ (2*A.weight j) := Finset.prod_pos fun j _ => rpow_pos_of_pos (A.hw j) _
      have := A.hQ
      positivity
    have he' : Real.log (n:ℝ) = Real.log (nAlpha A α) := sub_eq_zero.mp he
    have he'' := Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast Nat.pos_of_ne_zero hn0 : (0:ℝ)<n)) (Set.mem_Ioi.2 hx) he'
    exact hs ⟨n,he'',hn⟩
  refine div_le_div_of_nonneg_right ?_ hd.le
  by_cases hnN : n < N
  · exact (min_le_left _ _).trans (hgap n hnN hτ)
  · have ht := hN n (Nat.le_of_not_gt hnN)
    exact (min_le_right _ _).trans (by unfold rho; linarith [le_abs_self (Real.log (n:ℝ)-Real.log (nAlpha A α))])

end Selberg.GapTwo.Std
