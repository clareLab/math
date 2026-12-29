module

public import B0185.Covering.Equivalence

@[expose] public section

noncomputable section

namespace B0185

open B0184 Finset Real Classical Filter Topology

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem zero_of_small_discrepancy (hP : IsLaw P) (h : SmallDiscrepancy P) : T P = 0 := by
  let d := cellCount P
  have hc : Continuous fun t : ℝ => 2 * entropyModulus d (2 * √((d : ℝ) * t)) :=
    continuous_const.mul ((continuous_entropyModulus _).comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))
  have ht := (hc.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat 1)
  simp only [mul_zero, Real.sqrt_zero, entropyModulus_zero] at ht
  refine le_antisymm (ge_of_tendsto ht ?_) (T_nonneg P)
  filter_upwards [eventually_gt_atTop 0] with k hk
  obtain ⟨m, hm, a, ha⟩ := h (1 / (k : ℝ)) (by positivity)
  obtain ⟨r, -, -, -, -, -, hr⟩ := extension_of_discrepancy hP hm a ha
  exact (T_le r).trans hr

theorem small_discrepancy_of_linear (hP : IsLaw P)
    (h : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ LinearTestsFeasible P k) : SmallDiscrepancy P := by
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_gt (26 / ε)
  obtain ⟨k, hk, hl⟩ := h n
  obtain ⟨a, -, ha⟩ := linear_array hP (by omega) hl
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ht := hn.trans (Nat.cast_lt.mpr hk)
  rw [div_lt_iff₀ he, mul_comm] at ht
  exact ⟨k, by omega, a, ha.trans ((div_lt_iff₀ hk').mpr ht).le⟩

theorem small_discrepancy_iff (hP : IsLaw P) : T P = 0 ↔ SmallDiscrepancy P :=
  ⟨fun h => small_discrepancy_of_linear hP fun n =>
    ⟨n + 4, by omega, linearTests_of_zero hP h _ (by omega)⟩, zero_of_small_discrepancy hP⟩

theorem covering_criterion : B0185.Statements.CoveringCriterion := by
  intro A B _ _ P hP
  obtain ⟨-, hl, ha, hs, hi, -, -⟩ := zero_cost P hP
  refine ⟨⟨simplex_cover_of_zero hP, T_zero_of_cover hP⟩, fun h => T_zero_of_cover hP h,
    ⟨?_, fun h => hl.mpr fun k hk => h k (by omega)⟩,
    ⟨fun h n => ⟨n + 4, by omega, hl.mp h _ (by omega)⟩,
      fun h => zero_of_small_discrepancy hP (small_discrepancy_of_linear hP h)⟩,
    ?_, hs, ha, small_discrepancy_iff hP, hi, fun _ hk h => linear_array hP hk h,
    fun _ hk a => extension_of_discrepancy hP hk a le_rfl⟩
  · intro h k _
    obtain ⟨w, hw, hsup, he, hp, hr, hc⟩ := sampling_law (fun _ => label_approximation hP h) k
    exact ⟨w, hw, hsup, he, hp, fun i => (hr i).test, fun j => (hc j).test⟩
  · intro h k _
    obtain ⟨w, hw, hsup, he, hp, hr, hc⟩ := sampling_law (fun _ => label_approximation hP h) k
    exact ⟨w, hw, hsup, he, hp, fun i => ⟨(hr i).test, hr i⟩, fun j => ⟨(hc j).test, hc j⟩⟩

theorem disjoint_row_bound (hP : IsLaw P) : DisjointRowBound P := by
  intro x y h
  refine ⟨?_, disjoint_rows_bound h⟩
  have := nonempty_extension hP
  apply le_T
  intro r
  let a := condMutualInfo r.μ r.X r.Y r.C
  let b := condMutualInfo r.μ r.X r.Y r.D
  let c := mutualInfo r.μ r.C r.D
  have ha : 0 ≤ a := condMutualInfo_nonneg r.isLaw _ _ _
  have hb : 0 ≤ b := condMutualInfo_nonneg r.isLaw _ _ _
  have hc : 0 ≤ c := mutualInfo_nonneg r.isLaw _ _
  have hd := pow_le_pow_left₀
    (mul_nonneg (sum_nonneg fun _ _ => hP.1 _) (sum_nonneg fun _ _ => hP.1 _))
    (disjoint_rows_bound h r) 2
  change _ ≤ (2 * √(a / 2) + 2 * √(b / 2) + 2 * √(c / 2)) ^ 2 at hd
  change _ ≤ a + b + c
  linarith only [hd,
    Real.sq_sqrt (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 2)),
    Real.sq_sqrt (div_nonneg hb (by norm_num : (0 : ℝ) ≤ 2)),
    Real.sq_sqrt (div_nonneg hc (by norm_num : (0 : ℝ) ≤ 2)),
    sq_nonneg (√(a / 2) - √(b / 2)), sq_nonneg (√(a / 2) - √(c / 2)),
    sq_nonneg (√(b / 2) - √(c / 2))]

theorem rate_bound (hP : IsLaw P) (n : ℕ) (hn : 0 < n) : rate P n ≤ T P := by
  rw [rate, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  have hn' : 1 ≤ n := hn
  clear hn
  induction n, hn' using Nat.le_induction with
  | base => simp [T_power_one]
  | succ n _ ih =>
    have h := T_power_add hP n 1
    rw [T_power_one] at h
    push_cast
    linarith

theorem component_criterion : B0185.Statements.ComponentCriterion := by
  intro A B _ _ P hP
  obtain ⟨-, hstab, hz, hc, hl, ha, hs, hv, hg, hd⟩ := equality_characterization P hP
  refine ⟨hz.trans (T_eq_componentEntropy_iff hP).symm,
    ⟨fun h => (hv h).2.1, ?_⟩, ?_, ?_, hc, hl, hs, ha,
    equality_iff_each hP fun _ h => small_discrepancy_iff h,
    disjoint_row_bound hP, disjoint_row_bound (isLaw_transpose hP),
    fun h d => hd h (.inr d), ?_, ?_⟩
  · intro h
    have hu : E P + componentEntropy P ≤ M P := by
      rw [E_components hP, M_components hP, add_comm]
      exact add_le_add le_rfl (sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (E_le_M (component_isLaw hP hj)) (component_pos hP hj).le)
    exact hstab.mpr (le_antisymm (by rw [h]; exact hu) (M_le_E_add_Tinf hP))
  · intro n hn
    constructor
    · intro h
      exact hstab.mpr (by linarith [Tinf_le_rate P hn, M_le_E_add_Tinf hP])
    · intro h
      linarith [rate_bound hP n hn, Tinf_le_rate P hn, M_le_E_add_Tinf hP]
  · intro h n hn
    have he : rate P n = componentEntropy P :=
      le_antisymm ((rate_bound hP n hn).trans_eq (hv h).1)
        ((hv h).2.1.ge.trans (Tinf_le_rate P hn))
    rw [mul_comm]
    exact (div_eq_iff (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne').mp he
  · intro j hj d
    apply hg.mpr
    refine (M_le_E_add_T hP).lt_of_ne fun e => ?_
    have ht := hz.mp e.symm j hj
    have hq := component_isLaw hP hj
    rcases d with d | d
    · exact disjointRows_T_ne_zero hq d ht
    · exact disjointRows_T_ne_zero (isLaw_transpose hq) d ((T_transpose _ hq).trans ht)
  · intro h
    have hs' := (uniform_gap_iff hP).mp (hg.mpr h)
    refine ⟨⟨sub_pos.mpr hs', fun n hn r => ?_⟩, ?_⟩
    · have hh := Tinf_le_rate P hn
      rw [rate, le_div_iff₀' (Nat.cast_pos.mpr hn)] at hh
      linarith only [hh, T_le r]
    · rintro δ ⟨-, hδ⟩
      have hu : M P - E P + δ ≤ Tinf P := by
        apply le_Tinf
        intro n hn
        have := nonempty_extension (isLaw_power hP n)
        rw [rate, le_div_iff₀' (Nat.cast_pos.mpr hn)]
        exact le_T (hδ n hn)
      linarith

end B0185
