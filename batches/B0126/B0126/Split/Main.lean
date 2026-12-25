module

public import B0126.Split.Code
public import B0126.Split.Flow
public import B0126.Statements.Main
public import B0083.DegreeReduction.Card
public import B0083.DegreeReduction.Connected
public import B0083.DegreeReduction.Simple

@[expose] public section

universe u

namespace B0126

open B0073 B0073.Network
open scoped ENNReal

namespace Network

variable {N : B0073.Network} {k n : ℕ}

theorem achievesRate_degreeReduction_splitNetwork_of_achievesRate (hcap : ∀ e, N.cap e = 1)
    {K : Type*} [Field K] (h : N.AchievesRate K k n) :
    (B0083.Network.degreeReduction (splitNetwork N k n)).AchievesRate K 1 1 := by
  obtain ⟨C, hC, hload⟩ := h
  exact achievesRate_degreeReduction_splitNetwork hC fun e => by simpa [hcap] using hload e

theorem linearCodingCapacity_degreeReduction_splitNetwork_le (hcap : ∀ e, N.cap e = 1)
    (hn : 0 < n) (K : Type*) [Field K] :
    (k : ℝ≥0∞) * (B0083.Network.degreeReduction (splitNetwork N k n)).linearCodingCapacity K ≤
      n * N.linearCodingCapacity K :=
  (mul_le_mul_right (B0083.Network.linearCodingCapacity_degreeReduction_le (fun _ => rfl) K)
    _).trans (linearCodingCapacity_splitNetwork_le hcap hn K)

theorem fractionalFlowRate_degreeReduction_splitNetwork_le (hcap : ∀ e, N.cap e = 1)
    (hn : 0 < n) :
    (k : ℝ≥0∞) * (B0083.Network.degreeReduction (splitNetwork N k n)).fractionalFlowRate ≤
      n * N.fractionalFlowRate :=
  (mul_le_mul_right (B0083.Network.fractionalFlowRate_degreeReduction_le (fun _ => rfl))
    _).trans (fractionalFlowRate_splitNetwork_le hcap hn)

theorem scalar_realization : Statements.ScalarRealization.{u} := by
  intro N k n hk hn hcap hloop
  have hsimple := splitNetwork_isSimple (k := k) (n := n) hloop
  have hleaf := splitNetwork_hasLeafTerminals (N := N) (k := k) (n := n)
  refine ⟨B0083.Network.degreeReduction (splitNetwork N k n),
    B0083.Network.degreeReduction_isSimple hsimple, fun _ => rfl,
    B0083.Network.degreeReduction_hasLeafTerminals hleaf,
    fun v => by convert B0083.Network.degreeReduction_degree_le_three hleaf v,
    card_splitNetwork_session (n := n), ?_, fun hedge => ?_, fun hc hS => ?_,
    fun K _ h => achievesRate_degreeReduction_splitNetwork_of_achievesRate hcap h,
    fun K _ => linearCodingCapacity_degreeReduction_splitNetwork_le hcap hn K,
    fractionalFlowRate_degreeReduction_splitNetwork_le hcap hn⟩
  · rw [← card_splitNetwork_vertex]
    exact B0083.Network.card_degreeReduction_le hsimple
  · exact card_le_card_splitNetwork.trans
      (B0083.Network.card_le_card_degreeReduction (splitNetwork_exists_edge hn hedge))
  · obtain ⟨i⟩ := hS
    exact B0083.Network.degreeReduction_connected hsimple hleaf (splitNetwork_connected hn hc)
      (i, ⟨0, hk⟩)

end Network

end B0126
