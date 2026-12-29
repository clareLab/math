module

public import B0184.Rigidity.Conclusion
public import B0184.FourCycle.Construction
public import B0184.Length.Convergence
public import B0184.Cost.Equality

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section General

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem connected_strict (hP : IsLaw P) (hc : ConnectedSupport P) (hT : T P ≠ 0) :
    M P < E P + Tinf P :=
  lt_of_le_of_ne (M_le_E_add_Tinf hP) fun h => hT (connected_rigidity hP hc h.symm)

end General

variable {ε : ℝ}

theorem erasure_values (ε : ℝ) :
    erasure ε (false, false) = ε ∧ erasure ε (true, false) = (1 - ε) / 2 ∧
      erasure ε (false, true) = (1 - ε) / 2 ∧ erasure ε (true, true) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem erasure_pos_iff (he : 0 < ε) (h1 : ε < 1) (z : Bool × Bool) :
    0 < erasure ε z ↔ z ≠ (true, true) := by
  obtain ⟨a, b⟩ := z
  cases a <;> cases b <;> simp [erasure] <;> linarith

theorem erasure_connected (he : 0 < ε) (h1 : ε < 1) : ConnectedSupport (erasure ε) := by
  have hp := erasure_pos_iff he h1
  have key : ∀ z, 0 < erasure ε z →
      component (erasure ε) z = component (erasure ε) (false, false) := by
    intro z hz
    have h0 : 0 < erasure ε (false, false) := (hp _).mpr (by decide)
    obtain ⟨a, b⟩ := z
    cases a <;> cases b
    · rfl
    · exact (component_eq (Relation.ReflTransGen.single ⟨h0, hz, Or.inl rfl⟩)).symm
    · exact (component_eq (Relation.ReflTransGen.single ⟨h0, hz, Or.inr rfl⟩)).symm
    · exact absurd rfl ((hp _).mp hz)
  unfold ConnectedSupport components
  rw [card_eq_one]
  refine ⟨component (erasure ε) (false, false), ?_⟩
  ext j
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact key z hz
  · rintro rfl
    exact ⟨(false, false), (hp _).mpr (by decide), rfl⟩

theorem erasure_noFourCycle (ε : ℝ) : NoFourCycle (erasure ε) := by
  intro x x' y y' hx hy
  cases x <;> cases x' <;> cases y <;> cases y' <;> simp_all [erasure]

theorem erasure_star_iff (he : 0 < ε) (h1 : ε < 1) :
    StarCriterion (erasure ε) ↔ 1 / 2 ≤ ε := by
  have hp := erasure_pos_iff he h1
  have hY : prob (erasure ε) (fun z => z.2 ≠ false) = (1 - ε) / 2 := by
    simp [prob, sum_filter, Fintype.sum_prod_type, erasure]
  have hX : prob (erasure ε) (fun z => z.1 ≠ false) = (1 - ε) / 2 := by
    simp [prob, sum_filter, Fintype.sum_prod_type, erasure]
  have hq : 0 ≤ (1 - ε) / 2 := by linarith
  constructor
  · rintro ⟨x, y, hxy, hcov, hsq⟩
    cases x <;> cases y
    · rw [hY, hX] at hsq
      have hs := Real.sq_sqrt hq
      nlinarith [Real.sqrt_nonneg ((1 - ε) / 2)]
    · exfalso
      rcases hcov (true, false) ((hp _).mpr (by decide)) with h | h <;> simp at h
    · exfalso
      rcases hcov (false, true) ((hp _).mpr (by decide)) with h | h <;> simp at h
    · exact absurd rfl ((hp _).mp hxy)
  · intro h
    refine ⟨false, false, (hp _).mpr (by decide), fun z hz => ?_, ?_⟩
    · obtain ⟨a, b⟩ := z
      cases a <;> cases b <;> simp_all
    · rw [hY, hX]
      have hle : √((1 - ε) / 2) ≤ 1 / 2 := by
        rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith

theorem erasure_T_ne (he : 0 < ε) (hlt : ε < 1 / 2) : T (erasure ε) ≠ 0 := by
  have h1 : ε < 1 := by linarith
  intro hT
  have := ((four_cycle_free_zero (isLaw_erasure he.le h1.le) (erasure_noFourCycle ε)).1.mp hT)
  rw [erasure_star_iff he h1] at this
  linarith

theorem erasure_strict (he : 0 < ε) (hlt : ε < 1 / 2) :
    M (erasure ε) < E (erasure ε) + Tinf (erasure ε) :=
  connected_strict (isLaw_erasure he.le (by linarith)) (erasure_connected he (by linarith))
    (erasure_T_ne he hlt)

theorem scale_half (h : ScaleAtLeastSixtyFour ε) : ε < 1 / 2 := by
  obtain ⟨he, h1, hL⟩ := h
  by_contra hc
  push Not at hc
  have hi : 1 / ε ≤ 2 := by
    rw [div_le_iff₀ he]
    linarith
  have := Real.log_le_sub_one_of_pos (one_div_pos.mpr he)
  unfold logScale at hL
  linarith

theorem uncertainty_gap_profile : Statements.UncertaintyGapProfile := by
  refine ⟨fun ε h => ⟨?_, ?_, fun m hm => ?_⟩, Length.gap_limit_zero,
    fun m hm => Length.gap_fixed hm, Length.ratio_limit⟩
  · have hs := erasure_strict h.1 (scale_half h)
    unfold normalizedGapLimit erasureDeficitLimit deficitLimit
    exact div_pos (by linarith) (mul_pos h.1 (by linarith [h.2.2]))
  · exact (Length.gap_limit_bounds h).2.trans
      (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
  · exact (Length.gap_uniform h hm).trans
      (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

end B0184
