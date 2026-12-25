module

public import B0073.Achievability.Schedule
public import B0073.Code.Scalars
public import B0073.Separation.Characteristic
public import B0083.DegreeReduction.Card
public import B0083.DegreeReduction.Code
public import B0083.DegreeReduction.Connected
public import B0083.DegreeReduction.Contraction
public import B0083.Statements.Main
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

universe u

namespace B0083

open B0073 B0073.Network B0073.Construction

namespace Construction

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem degreeReduction_achievesRate_codingField (hk : 2 ≤ k) :
    (Network.degreeReduction (network p k)).AchievesRate (codingField p k) 1 1 := by
  refine Network.degreeReduction_achievesRate (N := network p k) (direction := edgeDirection p k)
    (vector := edgeVector p k) (stage := edgeStage p k)
    (fun e => edgeVector_mem_knowledgeAt hk e) (fun j => ?_)
  obtain ⟨d, a⟩ := j
  refine ⟨.inr (.inr (d, false)), rfl, ?_⟩
  rw [Subsingleton.elim a 0]
  rfl

theorem degreeReduction_achievesRate_charP (hk : 2 ≤ k) (K : Type*) [Field K] [CharP K p] :
    (Network.degreeReduction (network p k)).AchievesRate K (2 * exponent p k) (2 * exponent p k) :=
  (Network.degreeReduction (network p k)).achievesRate_of_basis
    (Module.finBasisOfFinrankEq (ZMod p) (codingField p k)
      (GaloisField.finrank p (by have := exponent_pos (p := p) (k := k); omega)))
    (degreeReduction_achievesRate_codingField hk) K

theorem degreeReduction_capacity_charP (hk : 2 ≤ k) (K : Type*) [Field K] [CharP K p] :
    (Network.degreeReduction (network p k)).linearCodingCapacity K = 1 ∧
      ∃ n, 0 < n ∧ (Network.degreeReduction (network p k)).AchievesRate K n n := by
  have hn : 0 < 2 * exponent p k := by
    have := exponent_pos (p := p) (k := k)
    omega
  obtain ⟨d⟩ : Nonempty (Demand p k) := Fintype.card_pos_iff.mp (card_demand_pos hk)
  exact ⟨(Network.degreeReduction (network p k)).linearCodingCapacity_eq_one
    (Network.degreeReduction_hasLeafTerminals network_hasLeafTerminals) (fun _ => rfl) d hn
    (degreeReduction_achievesRate_charP hk K), _, hn, degreeReduction_achievesRate_charP hk K⟩

theorem card_le_card_degreeReduction_network (hk : 2 ≤ k) :
    Fintype.card (network p k).V ≤ Fintype.card (Network.degreeReduction (network p k)).V := by
  obtain ⟨d⟩ : Nonempty (Demand p k) := Fintype.card_pos_iff.mp (card_demand_pos hk)
  exact Network.card_le_card_degreeReduction fun v => Network.exists_edge_of_connected
    (network_connected hk) (network_hasLeafTerminals.2.2.1 d d) v

theorem card_vertex_pos (hk : 2 ≤ k) : 0 < Fintype.card (network p k).V := by
  obtain ⟨d⟩ : Nonempty (Demand p k) := Fintype.card_pos_iff.mp (card_demand_pos hk)
  exact Fintype.card_pos_iff.mpr ⟨(network p k).src d⟩

theorem log_card_degreeReduction_ge (hk : 2 ≤ k) :
    6 * (k * Real.log k) ≤ Real.log (Fintype.card (Network.degreeReduction (network p k)).V) := by
  have hV : (0 : ℝ) < Fintype.card (network p k).V := by exact_mod_cast card_vertex_pos hk
  have h1 : (Fintype.card (network p k).V : ℝ) ≤
      Fintype.card (Network.degreeReduction (network p k)).V := by
    exact_mod_cast card_le_card_degreeReduction_network hk
  exact (log_card_vertex_ge hk).trans (Real.log_le_log hV h1)

theorem log_card_degreeReduction_le (hk : 2 ≤ k) :
    Real.log (Fintype.card (Network.degreeReduction (network p k)).V) ≤
      (4 * (15 + 4 * Real.log p / Real.log 2) + 2) * (k * Real.log k) := by
  have hV : (0 : ℝ) < Fintype.card (network p k).V := by exact_mod_cast card_vertex_pos hk
  have hX : (0 : ℝ) < Fintype.card (Network.degreeReduction (network p k)).V :=
    hV.trans_le (by exact_mod_cast card_le_card_degreeReduction_network hk)
  have h1 : (Fintype.card (Network.degreeReduction (network p k)).V : ℝ) ≤
      11 * (Fintype.card (network p k).V : ℝ) ^ 4 := by
    exact_mod_cast Network.card_degreeReduction_le (network_isSimple hk)
  have h2 := Real.log_le_log hX h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
  push_cast at h2
  have h3 := log_card_vertex_le (p := p) hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hκ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h11 : Real.log 11 ≤ 2 * (k * Real.log k) := by
    have h16' : Real.log 11 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    nlinarith
  calc Real.log (Fintype.card (Network.degreeReduction (network p k)).V)
      ≤ Real.log 11 + 4 * Real.log (Fintype.card (network p k).V) := h2
    _ ≤ 2 * (k * Real.log k) + 4 * ((15 + 4 * Real.log p / Real.log 2) * (k * Real.log k)) := by
        linarith
    _ = (4 * (15 + 4 * Real.log p / Real.log 2) + 2) * (k * Real.log k) := by ring

end

end Construction

open Construction

open Classical in
theorem characteristic_separation_degree_three :
    Statements.CharacteristicSeparationDegreeThree.{u} := by
  intro p hp
  have := Fact.mk hp
  refine ⟨fun k => Network.degreeReduction (network p k), fun k => 1152 / k, 6,
    4 * (15 + 4 * Real.log p / Real.log 2) + 2, by norm_num,
    tendsto_const_div_atTop_nhds_zero_nat 1152, fun k hk => ?_⟩
  obtain ⟨d⟩ : Nonempty (Demand p k) := Fintype.card_pos_iff.mp (card_demand_pos hk)
  refine ⟨Network.degreeReduction_isSimple (network_isSimple hk),
    Network.degreeReduction_connected (network_isSimple hk) network_hasLeafTerminals
      (network_connected hk) d, fun _ => rfl,
    Network.degreeReduction_hasLeafTerminals network_hasLeafTerminals, fun v => ?_,
    log_card_degreeReduction_ge hk, log_card_degreeReduction_le hk,
    fun K _ _ => degreeReduction_capacity_charP hk K,
    fun K _ _ => (Network.linearCodingCapacity_degreeReduction_le (fun _ => rfl) K).trans
      (network_capacity_charZero hk K),
    (Network.fractionalFlowRate_degreeReduction_le (fun _ => rfl)).trans (fractionalFlowRate_le hk)⟩
  convert Network.degreeReduction_degree_le_three (N := network p k) network_hasLeafTerminals v

end B0083
