module

public import B0193.Arithmetic.LineClassCriterion

public section

open scoped MvPowerSeries.WithPiTopology

namespace B0193

theorem one_variable : Statements.OneVariable := by
  intro p hp K Ω _ _ _ _ _ π cπ sπ q X j R
  obtain ⟨h, ν, μ, cν, cμ, hc, hi, fg, he, ⟨b, hb⟩, ha⟩ :=
    line_class_criterion p K Ω π cπ sπ
  let : Module R X := μ
  let A := axisClassOrder q h
  have ht := ha b (hb b le_rfl)
  have hw : Statements.PseudoNull R X ↔ ∃ n, axisRamification q n ∧ A (n + 1) = A n := by
    constructor
    · intro hx
      obtain ⟨n, hn, e⟩ := ht.1.mp hx
      exact ⟨n, hb n hn, e.symm⟩
    · rintro ⟨n, hn, e⟩
      exact (ha n hn).1.mpr ⟨n, le_rfl, e.symm⟩
  have hs (n : ℕ) (hn : axisRamification q n) (e : A (n + 1) = A n) (k : ℕ) (hk : n ≤ k) :
      A k = A n := by
    have hu := (ha n hn).2.1 n le_rfl e.symm
    exact (hu k hk).trans (hu n le_rfl).symm
  refine ⟨h, ν, μ, cν, cμ, hc, hi, fg, he, ?_, ⟨b, hb⟩, hw,
    fun n hn e => (ha n hn).2.1 n le_rfl e.symm, fun hx n hn => (ha n hn).2.2 hx n le_rfl⟩
  constructor
  · intro hx
    obtain ⟨n, hn, e⟩ := hw.mp hx
    refine ⟨(Finset.range (n + 1)).sup A, ?_⟩
    intro k
    rcases le_total k n with hk | hk
    · exact Finset.le_sup (f := A) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · apply (hs n hn e k hk).le.trans
      exact Finset.le_sup (f := A) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  · rintro ⟨B, hB⟩
    by_contra hn
    have hl (k : ℕ) : k ≤ A (b + k) := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hg : A (b + k) ≤ A (b + k + 1) :=
          (Nat.le_mul_of_pos_left _ hp.out.pos).trans
            (ht.2.2 hn (b + k) (Nat.le_add_right _ _))
        have hd : A (b + k) ≠ A (b + k + 1) :=
          fun e => hn (ht.1.mpr ⟨_, Nat.le_add_right b k, e⟩)
        rw [← Nat.add_assoc]
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (lt_of_le_of_ne hg hd))
    exact Nat.not_succ_le_self B ((hl (B + 1)).trans (hB _))

end B0193
