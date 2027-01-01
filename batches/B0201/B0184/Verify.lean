module

public import B0184.Cost.Stabilization
public import B0184.Cost.Optimal
public import B0184.Bound.Average
public import B0184.Continuity.Correction
public import B0184.Bound.Final
public import B0184.Counter.Main
public import B0184.Region.Separation
public import B0184.Lists.Main
public import B0184.Alphabet.Main
public import B0184.Length.Main
public import B0184.Length.Convergence
public import B0184.Ratios.Addition
public import B0184.Ratios.Main
public import B0184.Extraction.Zero
public import B0184.Statements.Main
public import B0184.Rigidity.Erasure
public import B0184.Rigidity.Criterion

public section

namespace B0184

section

open Finset Real Classical Filter Topology

theorem component_optimality : Statements.ComponentOptimality := by
  intro A B _ _ P hP r hr
  obtain ⟨hx, hy⟩ := index_isFnOf r
  rw [Extension.costE_eq, hx.costE r.isLaw hy, index_support r hP, E_components hP] at hr
  let f := fun j => law r.μ r.index j * costEOf (given r.μ r.index j) r.X r.Y r.C
  let g := fun j => componentWeight P j * E (componentLaw P j)
  have hl : ∀ j ∈ components P, g j ≤ f j := by
    intro j hj
    unfold f g
    rw [index_law, ← component_weight hP hj]
    exact mul_le_mul_of_nonneg_left (E_le (r.restrict hP hj)) (component_pos hP hj).le
  have hs := sum_le_sum hl
  have he := entropy_le_pair r.isLaw.1 r.index r.C
  change entropy r.μ (fun i => (r.index i, r.C i)) - entropy r.μ r.C +
    ∑ j ∈ components P, f j = ∑ j ∈ components P, g j at hr
  have ht : ∑ j ∈ components P, g j = ∑ j ∈ components P, f j := by linarith
  refine ⟨show entropy r.μ (fun i => (r.index i, r.C i)) = entropy r.μ r.C by linarith, ?_⟩
  intro j hj
  have hj' := (sum_eq_sum_iff_of_le hl).mp ht j hj
  unfold g f at hj'
  rw [index_law, ← component_weight hP hj] at hj'
  exact (mul_left_cancel₀ (component_pos hP hj).ne' hj').symm

theorem R0476 : Statements.ComponentBounds :=
  ⟨optimal_auxiliary,
    ⟨fun _ _ hP hQ => ⟨E_tensor hP hQ, T_tensor_le hP hQ⟩,
      fun P hP => ⟨tendsto_rate hP, isLUB_deficitRate, M_le_E_add_Tinf hP, Tinf_le_T P,
        fun n _ => E_add_T_power hP n⟩⟩,
    fun _ hμ X Y W C D => markov_terms hμ X Y W C D, component_optimality,
    fun _ hP _ hj => component_Tinf_bound hP hj⟩

theorem R0477 : Statements.ExactRatios :=
  ⟨triple_ratios, entropy_ratios, regular_graph_bound⟩

theorem equality_criterion : Statements.EqualityCriterion := by
  intro A B _ _ P hP
  have hz : E P + Tinf P = M P ↔ EachComponent P (fun Q => T Q = 0) :=
    ⟨fun h _ hj => component_rigidity hP h hj, fun h => (equality_of_zero_components hP h).2.1⟩
  have he : E P + T P = M P ↔ E P + Tinf P = M P :=
    ⟨fun h => (equality_stabilizes hP h).1,
      fun h => (equality_of_zero_components hP (hz.mp h)).1⟩
  refine ⟨?_, Tinf_eq_zero_iff hP, he, hz,
    fun h => (equality_of_zero_components hP (hz.mp (he.mp h))).2.2, ?_, ?_⟩
  · intro Q hQ
    have h₁ := T_continuity_le hP hQ (le_refl (tv P Q))
    have h₂ := T_continuity_le hQ hP (tv_comm Q P).le
    change |T P - T Q| ≤ 6 * entropyModulus (cellCount P) (tv P Q)
    unfold cellCount at *
    rw [abs_le]
    constructor <;> linarith
  · rw [uniform_gap_iff hP]
    exact ⟨fun h => by linarith [Tinf_le_T P], fun h =>
      lt_of_le_of_ne (M_le_E_add_Tinf hP) fun e => h.ne (he.mpr e.symm).symm⟩
  · exact fun hc h => (uniform_gap_iff hP).mpr
      (connected_strict hP hc fun e => h.ne (E_eq_M_of_T_zero hP e))

theorem R0478 : Statements.BlockBoundAndCriterion := by
  refine ⟨single_copy_estimate, equality_criterion, four_cycle_free_criterion, ?_⟩
  intro A B _ _ P hP hc
  constructor
  · intro h
    exact (four_cycle_free_criterion.1 P hP hc).2.2.mp (equality_stabilizes hP h).1
  · intro h
    refine (equality_of_zero_components hP ?_).1
    intro j hj
    exact (four_cycle_free_zero (component_isLaw hP hj) (noFourCycle_component hP hc j)).1.mpr
      (h j hj)

theorem R0479 : Statements.IncidenceBounds := by
  refine ⟨incident_degree_bound, ?_, ?_⟩
  · intro A _ P hP d u L hd hdiag hu hu' hL hD r
    have : Nonempty A := ⟨(Classical.choose (exists_pos_of_isLaw hP)).1⟩
    exact average_incident_bound r hP hd hdiag hu hu' hL hD
  intro A _ P hP hdiag δ hδ hD r a ha
  have : Nonempty A := ⟨(Classical.choose (exists_pos_of_isLaw hP)).1⟩
  exact weighted_incident_bound r hP hdiag hδ hD a ha

theorem R0480 : Statements.AlphabetGrowth :=
  alphabet_growth

theorem R0481 : Statements.PositionListBounds :=
  position_list_bounds

theorem R0482 : Statements.StrictSubadditivity := by
  refine ⟨finite_counterexample, region_separation, ?_, ?_⟩
  · intro A B _ _ P hP
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (show (⨅ n : ℕ, rate P (n + 1)) < T P from h)
      have := nonempty_extension (isLaw_power hP (n + 1))
      have hp : (0 : ℝ) < ↑(n + 1 : ℕ) := Nat.cast_pos.mpr n.succ_pos
      rw [rate, div_lt_iff₀ hp] at hn
      obtain ⟨r, hr⟩ := exists_costT_lt (P := power P (n + 1)) (sub_pos.mpr hn)
      exact ⟨_, n.succ_pos, r, (div_lt_iff₀ hp).mpr (by linarith)⟩
    · rintro ⟨m, hm, r, hr⟩
      exact (Tinf_le_rate P hm).trans_lt
        ((div_le_div_of_nonneg_right (T_le r) (Nat.cast_nonneg m)).trans_lt hr)
  intro ε he h1 hL
  have h := Tinf_erasure_lt he hL
  exact ⟨h, regionsSeparate_of_lt (isLaw_erasure he.le h1.le) h⟩

theorem R0483 : Statements.BlockProfile := by
  refine ⟨?_, ?_, fun _ h => ⟨Length.E_normalized h, Length.profile_error h⟩,
    Length.normalized_convergence (fun ε => E (erasure ε)) ?_,
    fun _ hk _ ht _ he h1 hs _ hm hmk => Length.failure_threshold hk ht he h1 hs hm hmk,
    ?_, length_profile, uncertainty_gap_profile⟩
  · intro ε he h1 m k hm hk
    have h := Length.concatenate he h1 hm hk
    rwa [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right he] at h
  · intro ε he hlt
    have hL : 0 < logScale ε := Real.log_pos ((one_lt_div he).mpr (by linarith))
    unfold normalizedGapLimit erasureDeficitLimit deficitLimit
    exact div_pos (by linarith [erasure_strict he hlt]) (mul_pos he hL)
  · filter_upwards [Length.scale_large 0] with ε h
    exact Length.E_normalized h.1
  intro ε he h1 m hm
  refine ⟨Length.deficit_nonneg he h1, Length.single_le he h1 hm, ?_, ?_,
    Length.entropy_bounds he h1⟩
  · exact sub_le_sub_left (Tinf_le_rate (erasure ε) hm) _
  · unfold erasureDeficitLimit deficitLimit
    linarith [M_le_E_add_Tinf (isLaw_erasure he.le h1.le)]

end

#print axioms R0476
#print axioms R0477
#print axioms R0478
#print axioms R0479
#print axioms R0480
#print axioms R0481
#print axioms R0482
#print axioms R0483

end B0184
