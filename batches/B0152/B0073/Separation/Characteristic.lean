module

public import B0073.Achievability.Schedule
public import B0073.Code.Scalars
public import B0073.Routing.Bound
public import B0073.Construction.Asymptotics
public import B0073.Construction.Cycle
public import B0073.GirthBound
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

universe u

namespace B0073

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem card_demand_pos (hk : 2 ≤ k) : 0 < Fintype.card (Demand p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [card_demand hk, card_deletedCell hk]
  have h8 := eight_mul_earlyCount hp hk
  have hq := sixtyfour_le_fieldOrder hp hk
  have hf := pow_le_fiberSize (p := p) hk
  have h0 : 0 < fieldOrder p k ^ (k - 1) := pow_pos (by omega) _
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (h0.trans_le hf)

theorem fractionalFlowRate_le (hk : 2 ≤ k) :
    (network p k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + 1152 / k) / (k + 3)) := by
  unfold Network.fractionalFlowRate
  refine iSup_le fun r => iSup_le fun _ => iSup_le fun ⟨f, hf⟩ => ENNReal.ofReal_le_ofReal ?_
  have h1 := flow_mul_le hk hf
  have h2 := card_coreEdge_le_mul_card_demand (p := p) hk
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  push_cast at h2
  rw [le_div_iff₀ hk3]
  have h3 : r * (k + 3) * Fintype.card (Demand p k) ≤
      (3 + 1152 / k) * Fintype.card (Demand p k) := by
    rw [mul_assoc]
    exact h1.trans h2
  exact le_of_mul_le_mul_right h3 hH

theorem network_achievesRate_charP (hk : 2 ≤ k) (K : Type*) [Field K] [CharP K p] :
    (network p k).AchievesRate K (2 * exponent p k) (2 * exponent p k) :=
  (network p k).achievesRate_of_basis
    (Module.finBasisOfFinrankEq (ZMod p) (codingField p k)
      (GaloisField.finrank p (by have := exponent_pos (p := p) (k := k); omega)))
    (network_achievesRate hk) K

theorem network_capacity_charP (hk : 2 ≤ k) (K : Type*) [Field K] [CharP K p] :
    (network p k).linearCodingCapacity K = 1 ∧ ∃ n, 0 < n ∧ (network p k).AchievesRate K n n := by
  have hn : 0 < 2 * exponent p k := by
    have := exponent_pos (p := p) (k := k)
    omega
  obtain ⟨d⟩ : Nonempty (Demand p k) := Fintype.card_pos_iff.mp (card_demand_pos hk)
  exact ⟨(network p k).linearCodingCapacity_eq_one network_hasLeafTerminals (fun _ => rfl) d hn
    (network_achievesRate_charP hk K), _, hn, network_achievesRate_charP hk K⟩

theorem mul_card_demand_le (hk : 2 ≤ k) {K : Type u} [Field K] [CharZero K] {m n : ℕ}
    (h : (network p k).AchievesRate K m n) :
    (k + 3) * (Fintype.card (Demand p k) * m) ≤
      (Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k) * n := by
  obtain ⟨C, hC, hload⟩ := achievesRate_core h
  have hg := girth_bound (coreNetwork p k) K (Demand p k × Fin m) Prod.fst C hC (k + 4)
    (fun _ _ _ hcv => le_of_isCycle hk hcv)
  rw [Fintype.card_prod, Fintype.card_fin, show k + 4 - 1 = k + 3 by omega] at hg
  refine hg.trans ((Finset.sum_le_sum fun e _ => hload e).trans (le_of_eq ?_))
  rw [← card_coreEdge]
  show ∑ _e : (coreNetwork p k).E, 1 * n = _
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, one_mul]

theorem network_capacity_charZero (hk : 2 ≤ k) (K : Type u) [Field K] [CharZero K] :
    (network p k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 1152 / k) / (k + 3)) := by
  unfold Network.linearCodingCapacity
  refine iSup₂_le fun m n => iSup₂_le fun hn h => ?_
  have h1 := mul_card_demand_le hk h
  have h2 := card_coreEdge_le_mul_card_demand (p := p) hk
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1' : ((k : ℝ) + 3) * (Fintype.card (Demand p k) * m) ≤
      ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
        ℝ) * n := by exact_mod_cast h1
  have hreal : (m : ℝ) ≤ (3 + 1152 / k) / (k + 3) * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk3]
    refine le_of_mul_le_mul_left ?_ hH
    calc (Fintype.card (Demand p k) : ℝ) * (m * (k + 3))
        = ((k : ℝ) + 3) * (Fintype.card (Demand p k) * m) := by ring
      _ ≤ _ := h1'
      _ ≤ (3 + 1152 / k) * Fintype.card (Demand p k) * n :=
        mul_le_mul_of_nonneg_right h2 hn'.le
      _ = Fintype.card (Demand p k) * ((3 + 1152 / k) * n) := by ring
  refine ENNReal.div_le_of_le_mul ?_
  have hx : (0 : ℝ) ≤ (3 + 1152 / k) / (k + 3) := by positivity
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_natCast m]
  exact ENNReal.ofReal_le_ofReal hreal

end

end Construction

open Construction

theorem characteristic_separation : Statements.CharacteristicSeparation.{u} := by
  intro p hp
  have := Fact.mk hp
  exact ⟨fun k => network p k, fun k => 1152 / k, 6, 15 + 4 * Real.log p / Real.log 2, by norm_num,
    tendsto_const_div_atTop_nhds_zero_nat 1152, fun k hk => ⟨network_isSimple hk,
    network_connected hk, fun _ => rfl, network_hasLeafTerminals, log_card_vertex_ge hk,
    log_card_vertex_le hk, fun K _ _ => network_capacity_charP hk K,
    fun K _ _ => network_capacity_charZero hk K, fractionalFlowRate_le hk⟩⟩

end B0073
