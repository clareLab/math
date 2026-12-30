module

public import B0193.Arithmetic.ClassTraceComparison
public import B0193.Arithmetic.CyclicTraceLowerBound
public import B0193.Arithmetic.AxisTraceOrders
public import B0193.Arithmetic.AdjacentTraceCriterion
public import B0193.Arithmetic.LatticeInertia

public section

namespace B0193

theorem class_trace_orders : Statements.ClassTraceOrders := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq hw n hI τ r
  let h := fun i => (axis_fixed_field p K Ω D q cq i).2
  refine ⟨h, ?_⟩
  intro Y B
  let A := fun i => traceCokernel p r (axisSubgroup q (n + i)) (MulAut.conj τ).toMonoidHom
  have hc := axis_trace_card q cq h τ r
  have ht := axis_trace_orders p K Ω D q cq sq n hw hI τ r
  have he (k : ℕ) : (Finite (A k) ∧ Finite (A (k + 1)) ∧ Nat.card (A k) = Nat.card (A (k + 1))) ↔
      Nat.card (B (n + k)) = Nat.card (B (n + k + 1)) := by
    unfold A
    rw [← Nat.add_assoc, (hc _).2, (hc _).2]
    exact ⟨fun h => h.2.2, fun e => ⟨(hc _).1, (hc _).1, e⟩⟩
  refine ⟨ht.1.trans ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      exact ⟨n + i, Nat.le_add_right _ _, (he i).mp hi⟩
    · rintro ⟨k, hk, e⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact ⟨i, (he i).mpr e⟩
  · intro k hk e j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_assoc]
    exact (hc _).2.symm.trans (ht.2.1 i ((he i).mpr e) (i + l) (Nat.le_add_right _ _)).2
  · intro hy k hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hg := (ht.2.2 hy i (hc _).1).2
    change p * Nat.card (A i) ≤ Nat.card (A (i + 1)) at hg
    unfold A at hg
    rw [← Nat.add_assoc, (hc _).2, (hc _).2] at hg
    exact hg

theorem integral_growth : Statements.IntegralGrowth := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G X j R
  obtain ⟨ν, μ, cν, cμ, ha, hi, fg, lower⟩ :=
    cyclic_trace_lower_bound p d K Ω π cπ sπ
  refine ⟨ν, μ, cν, cμ, ha, hi, fg, ?_⟩
  intro hn m D _ _ q cq sq hk n hI τ hτ hd
  have hw := finite_inertia_image π q n (lattice_inertia p (d + 2) K Ω π cπ sπ (by omega)) hI
  let h := fun i => (axis_fixed_field p K Ω D q cq i).2
  refine ⟨(lower hn m q cq sq hk n hw hI τ hτ hd).1, h, ?_⟩
  intro B k hk'
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk'
  have hc := axis_trace_card q cq h τ p
  have hg := ((lower hn m q cq sq hk n hw hI τ hτ hd).2 i (hc _).1).2
  dsimp only at hg
  rw [← Nat.add_assoc, (hc _).2, (hc _).2] at hg
  exact hg

end B0193
