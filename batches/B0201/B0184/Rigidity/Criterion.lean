module

public import B0184.Rigidity.Projection

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem component_Tinf_bound (hP : IsLaw P) {j : Finset (A × B)} (hj : j ∈ components P) :
    M P - E P + componentWeight P j *
        (Tinf (componentLaw P j) + E (componentLaw P j) - M (componentLaw P j)) ≤ Tinf P := by
  obtain ⟨r₀, hr₀, -⟩ := Posterior.minimum hP
  have hK := isChannel_optimal r₀
  have he := optimal_cost hP r₀ hr₀
  have hce := componentChannel_costE hP hj hK
  rw [he] at hce
  apply le_Tinf
  intro n hn
  have := nonempty_extension (isLaw_power hP n)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [rate, le_div_iff₀ hn0]
  apply le_T
  intro r
  have hb := projection_bound hP hK r (j := j)
  unfold blockGap at hb
  rw [Extension.costT_eq]
  set e' := costEOf (channelWeight P (componentChannel j (optimalChannel r₀))) (fun ω => ω.1.1)
    (fun ω => ω.1.2) (fun ω => ω.2)
  have h2 : (n : ℝ) * (e' - E P - componentWeight P j *
      (M (componentLaw P j) - E (componentLaw P j))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hn0.le (by linarith)
  have key : (M P - E P + componentWeight P j *
      (Tinf (componentLaw P j) + E (componentLaw P j) - M (componentLaw P j))) * n =
      n * M P - n * e' + n * componentWeight P j * Tinf (componentLaw P j) +
        n * (e' - E P - componentWeight P j *
          (M (componentLaw P j) - E (componentLaw P j))) := by ring
  rw [key]
  linarith

theorem component_rigidity (hP : IsLaw P) (hEq : E P + Tinf P = M P) {j : Finset (A × B)}
    (hj : j ∈ components P) : T (componentLaw P j) = 0 := by
  have hb := component_Tinf_bound hP hj
  have hQ := component_isLaw hP hj
  have h1 := M_le_E_add_Tinf hQ
  have hq := component_pos hP hj
  have h3 : Tinf (componentLaw P j) + E (componentLaw P j) - M (componentLaw P j) ≤ 0 := by
    by_contra hc
    have := mul_pos hq (lt_of_not_ge hc)
    linarith
  exact connected_rigidity hQ (componentLaw_connected hP hj) (by linarith)

theorem four_cycle_free_criterion : Statements.FourCycleFreeCriterion := by
  refine ⟨fun P hP hc => ⟨(four_cycle_free_zero hP hc).1, (four_cycle_free_zero hP hc).2,
    ⟨fun h j hj => ?_, components_star hP hc⟩⟩, fun n hn P hP hs => cycle_gap hn hP hs,
    fun ε he h1 => erasure_clauses he h1⟩
  exact (four_cycle_free_zero (component_isLaw hP hj) (noFourCycle_component hP hc j)).1.mp
    (component_rigidity hP h hj)

end B0184
