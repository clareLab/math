module

public import B0073.GirthBound
public import B0073.BravermanHe.Girth
public import B0073.BravermanHe.Code

@[expose] public section

universe u

namespace B0073.BravermanHe

open scoped ENNReal NNReal

theorem capacity_le (K : Type u) [Field K] [CharZero K] :
    network.linearCodingCapacity K ≤ 147 / 157 := by
  unfold Network.linearCodingCapacity
  refine iSup_le fun k => iSup_le fun n => iSup_le fun hn => iSup_le fun ⟨C, hC, hload⟩ => ?_
  have h := girth_bound.{u} network K (network.S × Fin k) Prod.fst C hC 6 cycle_length_ge_six
  have hsum : ∑ e, network.load C e ≤ 735 * n := by
    calc ∑ e, network.load C e ≤ ∑ _e : network.E, n := Finset.sum_le_sum fun e _ => by
          have := hload e
          rw [show network.cap e = 1 from rfl, one_mul] at this
          exact this
      _ = 735 * n := by rw [Finset.sum_const, Finset.card_univ, card_edges, smul_eq_mul]
  rw [Fintype.card_prod, card_sessions, Fintype.card_fin] at h
  have h2 : k * 157 ≤ 147 * n := by omega
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (k : ℝ≥0∞) / n = (((k : ℝ≥0) / n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div hn']
    simp
  have e2 : (147 / 157 : ℝ≥0∞) = (((147 : ℝ≥0) / 157 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  rw [e1, e2, ENNReal.coe_le_coe, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h2

theorem braverman_he_capacity : Statements.BravermanHeCapacity.{u} :=
  ⟨achievesRate, fun K _ _ => capacity_le K⟩

end B0073.BravermanHe
