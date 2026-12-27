module

public import B0152.Separation.Parameters
public import B0152.Gluing.Network

@[expose] public section

namespace B0152

open B0073 B0073.Construction Finset

namespace Separation

noncomputable section

variable {P : Finset ℕ} (hprime : ∀ p ∈ P, p.Prime) {k : ℕ}

include hprime in
theorem fieldSum_pos (hP : P.Nonempty) (hk : 2 ≤ k) : 1 ≤ fieldSum P k := by
  obtain ⟨p, hp⟩ := hP
  have : Fact p.Prime := ⟨hprime p hp⟩
  have h1 := sixtyfour_le_fieldOrder (Fact.out : p.Prime).one_lt hk
  have h2 := fieldOrder_le_fieldSum (k := k) p hp
  omega

theorem card_demand_le_slack (hk : 2 ≤ k) (i : {p // p ∈ P}) :
    Fintype.card (layerOf hprime k i).S ≤ slack P k := by
  have : Fact i.1.Prime := ⟨hprime _ i.2⟩
  have h1 : Fintype.card (layerOf hprime k i).S ≤ fieldOrder i.1 k ^ (k + 2) :=
    Layer.card_demand_le hk
  have h2 := fieldOrder_le_fieldSum (k := k) i.1 i.2
  have h3 : fieldOrder i.1 k ≤ maxDegree P k * (2 * P.card + 3) + 1 := by
    unfold maxDegree
    nlinarith
  calc Fintype.card (layerOf hprime k i).S ≤ fieldOrder i.1 k ^ (k + 2) := h1
    _ ≤ (maxDegree P k * (2 * P.card + 3) + 1) ^ (k + 2) := Nat.pow_le_pow_left h3 _
    _ ≤ slack P k := by
        unfold slack
        exact Nat.le_mul_of_pos_left _ (by unfold maxDegree; omega)

theorem slack_pos : 1 ≤ slack P k := by
  unfold slack
  have h1 : 1 ≤ (maxDegree P k * (2 * P.card + 3) + 1) ^ (k + 2) :=
    Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 3 * maxDegree P k := by
    unfold maxDegree
    omega
  exact Nat.mul_le_mul h2 h1

open Classical in
theorem card_coreEdge_le (hP : P.Nonempty) (hk : 2 ≤ k)
    (_σ : (data hprime hP hk).Assignment) :
    (Fintype.card (data hprime hP hk).CoreEdge : ℝ) ≤
      sessionCount P k * (5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkne : (k : ℝ) ≠ 0 := hk0.ne'
  have hMX : (sessionCount P k : ℝ) = k * slack P k := by
    unfold sessionCount
    push_cast
    ring
  have hIcard : Fintype.card (data hprime hP hk).I = P.card := card_I hprime hP hk
  have hlayer : ∀ i : (data hprime hP hk).I,
      ((data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).E : ℝ) ≤
        sessionCount P k * (3 + 1158 / k + 2304 / k / k) := by
    intro i
    have : Fact i.1.Prime := ⟨hprime _ i.2⟩
    have h1 : (Fintype.card ((data hprime hP hk).layer i).E : ℝ) ≤
        (3 + 1152 / k) * Fintype.card ((data hprime hP hk).layer i).S := by
      have h := card_coreEdge_le_mul_card_demand (p := i.1) hk
      have e : Fintype.card ((data hprime hP hk).layer i).E =
          Fintype.card (CoreBaseEdge i.1 k) + Fintype.card (PathIndex i.1 k) * pathLength k :=
        Layer.card_edge
      rw [e]
      exact h
    have h2 : ((data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).S : ℝ) ≤
        sessionCount P k + 2 * slack P k := by
      have h1 := copies_mul_le hprime (k := k) i
      have h2 := card_demand_le_slack hprime hk i
      have h : copiesOf hprime k i * Fintype.card (layerOf hprime k i).S ≤
          sessionCount P k + 2 * slack P k := by linarith
      exact_mod_cast h
    have hc0 : (0 : ℝ) ≤ (data hprime hP hk).copies i := by positivity
    have h3 : (0 : ℝ) ≤ 3 + 1152 / k := by positivity
    have hX : (0 : ℝ) ≤ slack P k := by positivity
    calc ((data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).E : ℝ)
        ≤ (data hprime hP hk).copies i *
            ((3 + 1152 / k) * Fintype.card ((data hprime hP hk).layer i).S) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ = (3 + 1152 / k) *
            ((data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).S) := by
          ring
      _ ≤ (3 + 1152 / k) * (sessionCount P k + 2 * slack P k) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = sessionCount P k * (3 + 1158 / k + 2304 / k / k) := by
          rw [hMX]
          field_simp
          ring
  have hcard := GluingData.card_coreEdge (G := data hprime hP hk)
  have hP1 : 1 ≤ P.card := Finset.card_pos.2 hP
  have hI : Fintype.card {i // i ≠ (data hprime hP hk).base} ≤ P.card - 1 := by
    have h := Fintype.card_subtype_lt (p := fun i => i ≠ (data hprime hP hk).base)
      (x := (data hprime hP hk).base) (by simp)
    rw [hIcard] at h
    omega
  have hI' : (Fintype.card {i // i ≠ (data hprime hP hk).base} : ℝ) ≤ P.card - 1 := by
    have e : ((P.card - 1 : ℕ) : ℝ) = P.card - 1 := by
      rw [Nat.cast_sub hP1]
      simp
    rw [← e]
    exact_mod_cast hI
  have hsum : (∑ i, ((data hprime hP hk).copies i : ℝ) *
      Fintype.card ((data hprime hP hk).layer i).E) ≤
        P.card * (sessionCount P k * (3 + 1158 / k + 2304 / k / k)) := by
    calc (∑ i, ((data hprime hP hk).copies i : ℝ) *
          Fintype.card ((data hprime hP hk).layer i).E)
        ≤ ∑ _i : (data hprime hP hk).I, (sessionCount P k : ℝ) * (3 + 1158 / k + 2304 / k / k) :=
          sum_le_sum fun i _ => hlayer i
      _ = _ := by
          rw [sum_const, card_univ, hIcard, nsmul_eq_mul]
  rw [hcard]
  push_cast
  calc (∑ i, ((data hprime hP hk).copies i : ℝ) * Fintype.card ((data hprime hP hk).layer i).E) +
        Fintype.card {i // i ≠ (data hprime hP hk).base} * (sessionCount P k * 2)
      ≤ P.card * (sessionCount P k * (3 + 1158 / k + 2304 / k / k)) +
          (P.card - 1) * (sessionCount P k * 2) :=
        add_le_add hsum (mul_le_mul_of_nonneg_right hI' (by positivity))
    _ = sessionCount P k * (5 * (P.card : ℝ) - 2 + (1158 / k + 2304 / k ^ 2) * P.card) := by
        ring

theorem card_vertex_le (hP : P.Nonempty) (hk : 2 ≤ k) :
    Fintype.card (data hprime hP hk).Vertex ≤
      99 * P.card * k ^ 2 * (6 * (2 * P.card + 3) * fieldSum P k) ^ (2 * k + 5) := by
  obtain ⟨T, hT⟩ : ∃ T, T = 6 * (2 * P.card + 3) * fieldSum P k := ⟨_, rfl⟩
  rw [← hT]
  have hQ := fieldSum_pos hprime hP hk
  have hσ : 1 ≤ P.card := Finset.card_pos.2 hP
  have hIcard : Fintype.card (data hprime hP hk).I = P.card := card_I hprime hP hk
  have hQT : fieldSum P k ≤ T := by
    rw [hT]
    nlinarith
  have hT1 : 1 ≤ T := le_trans hQ hQT
  have hΔ : maxDegree P k ≤ T := by
    unfold maxDegree
    rw [hT]
    nlinarith
  have hΔ2 : maxDegree P k * (2 * P.card + 3) + 1 ≤ T := by
    unfold maxDegree
    rw [hT]
    nlinarith
  have hX : slack P k ≤ 3 * T * T ^ (k + 2) := by
    unfold slack
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hΔ) (Nat.pow_le_pow_left hΔ2 _)
  have hM : sessionCount P k ≤ k * (3 * T * T ^ (k + 2)) := Nat.mul_le_mul_left k hX
  have hS1 := slack_pos (P := P) (k := k)
  have hXM : slack P k ≤ sessionCount P k := by
    unfold sessionCount
    nlinarith
  have hM1 : 1 ≤ sessionCount P k := le_trans hS1 hXM
  have hV : ∀ i : (data hprime hP hk).I,
      Fintype.card ((data hprime hP hk).layer i).V ≤ 10 * k * T ^ (k + 2) := by
    intro i
    have : Fact i.1.Prime := ⟨hprime _ i.2⟩
    have h1 : Fintype.card ((data hprime hP hk).layer i).V ≤ 10 * k * fieldOrder i.1 k ^ (k + 2) :=
      Layer.card_vertex_le hk
    have h2 := fieldOrder_le_fieldSum (k := k) i.1 i.2
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h2.trans hQT) _))
  have hc : ∀ i : (data hprime hP hk).I, (data hprime hP hk).copies i ≤ 3 * sessionCount P k := by
    intro i
    have := copies_le hprime (k := k) i
    show copiesOf hprime k i ≤ _
    omega
  have hsum : ∑ i, (data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).V ≤
      P.card * (3 * sessionCount P k * (10 * k * T ^ (k + 2))) := by
    calc ∑ i, (data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).V
        ≤ ∑ _i : (data hprime hP hk).I, 3 * sessionCount P k * (10 * k * T ^ (k + 2)) :=
          sum_le_sum fun i _ => Nat.mul_le_mul (hc i) (hV i)
      _ = _ := by rw [sum_const, card_univ, hIcard, smul_eq_mul]
  have h1 := GluingData.card_vertex_le (G := data hprime hP hk)
  have hpos : 1 ≤ P.card * k * T ^ (k + 2) :=
    Nat.mul_pos (Nat.mul_pos hσ (by omega)) (pow_pos hT1 _)
  have hprod := Nat.mul_le_mul hpos (le_refl (sessionCount P k))
  have step : Fintype.card (data hprime hP hk).Vertex ≤
      33 * (P.card * k * T ^ (k + 2) * sessionCount P k) := by
    have e1 : P.card * (3 * sessionCount P k * (10 * k * T ^ (k + 2))) =
        30 * (P.card * k * T ^ (k + 2) * sessionCount P k) := by ring
    have h1' : Fintype.card (data hprime hP hk).Vertex ≤
        1 + (∑ i, (data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).V) +
          2 * sessionCount P k := h1
    rw [e1] at hsum
    nlinarith
  calc Fintype.card (data hprime hP hk).Vertex
      ≤ 33 * (P.card * k * T ^ (k + 2) * sessionCount P k) := step
    _ ≤ 33 * (P.card * k * T ^ (k + 2) * (k * (3 * T * T ^ (k + 2)))) := by
        gcongr
    _ = 99 * P.card * k ^ 2 * T ^ (2 * k + 5) := by ring

end

end Separation

end B0152
