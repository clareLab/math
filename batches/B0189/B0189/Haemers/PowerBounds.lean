module

public import B0189.Haemers.Amplification

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G : Graph} {s d : ℕ}

theorem power_ratios_of_code (hG : 0 < G.n)
    (h : MaximallyEntangledInDimension d (edgeless s) G) (l : ℕ) :
    ((s : ℝ) / haemersBound G) ^ l ≤
      (independenceNumber MaximallyEntangled (strongPower G l) : ℝ) /
        haemersBound (strongPower G l) ∧
    ((s : ℝ) / haemersBound G) ^ l ≤ shannonCapacity EntanglementAssisted (strongPower G l) /
      shannonCapacity CommutingQuantumCohomomorphism (strongPower G l) := by
  have hp := (h.power l).comp_classical (classicalCohomomorphism_edgeless_power s l)
  have he : (s : ℝ) ^ l ≤ independenceNumber MaximallyEntangled (strongPower G l) := by
    exact_mod_cast le_maximallyEntangledIndependenceNumber hp
  have hpos : 0 < (strongPower G l).n := by rw [order_strongPower]; positivity
  have hh := haemersBound_strongPower_le G l
  have hcc := (commutingQuantumCapacity_le (strongPower G l)).trans
    (fractionalHaemersBound_le_haemersBound _)
  have hm : (independenceNumber MaximallyEntangled (strongPower G l) : ℝ) ≤
      independenceNumber EntanglementAssisted (strongPower G l) := by
    exact_mod_cast maximallyEntangledIndependenceNumber_le _
  rw [div_pow]
  have hb := he.trans (hm.trans (entanglementAssistedIndependenceNumber_le_capacity _))
  exact ⟨div_le_div₀ (by positivity) he (one_pos.trans_le (one_le_haemersBound hpos)) hh,
    div_le_div₀ (le_trans (by positivity) hb) hb
      (one_pos.trans_le (one_le_commutingQuantumCapacity hpos)) (hcc.trans hh)⟩

theorem capacitySeparation_of_code {k : ℕ} (hk : 0 < k) (hG : 0 < G.n)
    (h : MaximallyEntangledInDimension (6 ^ k) (edgeless s) G) (hs : haemersBound G < s) :
    CapacitySeparation :=
  ⟨G, k, s, hG, hk, h, quantumCapacity_le_commutingQuantumCapacity G, commutingQuantumCapacity_le G,
    fractionalHaemersBound_le_haemersBound G, hs, le_maximallyEntangledIndependenceNumber h,
    maximallyEntangledIndependenceNumber_le G, entanglementAssistedIndependenceNumber_le_capacity G,
    fun l => power_ratios_of_code hG h l⟩

end B0189

end
