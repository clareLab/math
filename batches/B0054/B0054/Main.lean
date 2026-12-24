module

public import B0053.Encoding.Size
public import B0053.Graph.Exists
public import B0054.UpperBound

@[expose] public section

namespace B0054

open B0053

theorem le_mul_floor_quotient {k N : ℕ} (hk : 1 ≤ k) (hN : 1200 * k ≤ N) :
    N ≤ 4800 * k * (N / 100 / (6 * k) - 1) := by
  have hpos : 0 < 6 * k := by omega
  have h1 : 2 * (6 * k) ≤ N / 100 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have hy : 2 ≤ N / 100 / (6 * k) := (Nat.le_div_iff_mul_le hpos).2 h1
  have d1 := Nat.div_add_mod (N / 100) (6 * k)
  have d2 := Nat.mod_lt (N / 100) hpos
  have d3 := Nat.div_add_mod N 100
  have d4 := Nat.mod_lt N (show 0 < 100 by norm_num)
  generalize N / 100 / (6 * k) = y at hy d1 ⊢
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  have hP : k ≤ k * z := Nat.le_mul_of_pos_right k (by omega)
  have e1 : 6 * k * (z + 1) = 6 * (k * z) + 6 * k := by ring
  have e2 : 4800 * k * (z + 1 - 1) = 4800 * (k * z) := by rw [Nat.add_sub_cancel]; ring
  rw [e2]
  omega

theorem adaptive_single_tests : Statements.AdaptiveSingleTests := by
  intro k t N hk3 ht hN
  have hk : 1 ≤ k := by omega
  obtain ⟨G, hG⟩ := exists_robust (N := N) (by omega)
  refine ⟨numVars t G, formula t G, width_le_three t G, occurrences_le_five t G,
    (numVars_bounds t G ht).1, (numVars_bounds t G ht).2, fun b hb hbN => ⟨?_,
      fun m Γ hΓ T q f hrun hv => failures_ge G hk hb hbN hG ht Γ hΓ hrun hv⟩,
    le_mul_floor_quotient hk hN, fun m Γ => exists_refuting_run hk3 ht Γ⟩
  have := two_le_quotient hk hb hbN
  omega

end B0054
