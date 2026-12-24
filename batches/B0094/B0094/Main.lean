module

public import B0053.Main
public import B0094.Collapse.Main
public import B0094.CollapseAtThree.Main
public import B0094.Deletions.LowerBound
public import B0094.TestRuns.UpperBound

@[expose] public section

namespace B0094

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

theorem collapse_at_three {t N : ℕ} (ht : 1 ≤ t) (G : CycleUnion N) :
    ∃ (m : ℕ) (Γ : CNF (numVars t G + m)), m ≤ 294914 * (t * N ^ 2) ∧
      BoundedDefinitions (numVars t G) m (49153 * N) Γ ∧
        Vanishes (rounds (extend (formula t G) Γ) 3 1) :=
  ⟨numNew t G, extension t G, numNew_le t G, extension_definitions t G,
    rounds_one_vanish_three ht G⟩

theorem uniform_width_three_hierarchy : Statements.UniformWidthThreeHierarchy := by
  intro t N ht hN
  obtain ⟨G, hG⟩ := exists_robust (N := N) (by omega)
  have hun := rounds_vanish_extend (G := G) (k := 3) le_rfl ht ([] : CNF (numVars t G + 0))
  rw [extend_nil] at hun
  refine ⟨numVars t G, formula t G, unsatisfiable_of_vanishes hun, width_le_three t G,
    occurrences_le_five t G, (numVars_bounds t G ht).1, (numVars_bounds t G ht).2,
    (length_formula_bounds t G ht).1, (length_formula_bounds t G ht).2,
    fun k hk hkN => ⟨fun m Γ hΓ => ?_, fun b hb hbN => ⟨?_, fun m Γ hΓ =>
      ⟨fun T q f hrun hv => failures_ge G hk hb hbN hG ht Γ hΓ hrun hv,
        fun T g hrun hv => removals_ge G hk hb hbN hG ht Γ hΓ T g hrun hv⟩⟩,
      le_mul_floor_quotient hk hkN, fun hk3 m Γ => ?_,
      fun hk3 => (by subst hk3; exact collapse_at_three ht G), fun hk4 =>
      ⟨andFormula (k - 3) t G, andFormula_definitions (by omega) t G,
        rounds_one_vanish hk4 ht G⟩⟩⟩
  · have h := lower_bound hk hkN hG ht Γ hΓ
    exact ⟨h, fun hv => h fun U s hs => hv U s (rounds_sub_operator_iterate _ k _ U s hs)⟩
  · have := two_le_quotient hk hb hbN
    omega
  · obtain ⟨T, q, hr, hvan, hq⟩ := exists_refuting_run hk3 ht Γ
    exact ⟨rounds_vanish_extend hk3 ht Γ, operator_vanishes_extend hk3 ht Γ, ⟨T, q, hr, hvan, hq⟩,
      exists_deletionRun_vanishes hr hvan⟩

end B0094
