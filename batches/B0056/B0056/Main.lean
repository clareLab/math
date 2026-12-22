module

public import B0056.ManyFactors

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

theorem two_factor_cut_norm : Statements.TwoFactorCutNorm := by
  intro s m hs _ A B _ _ _ _ hA hB f hf δ hδ hδf
  classical
  obtain ⟨u, v, hu, hv, h⟩ := exists_cut_of_gowersAvg m hA hB s hs f hf
  refine ⟨u, v, hu, hv, le_trans ?_ h⟩
  have h1 := pow_le_norm_gowersAvg s f δ hδ hδf
  have h1' : δ ^ 2 ^ s ≤ 1 := h1.trans (norm_gowersAvg_le_one f hf)
  rw [norm_gowersAvg (by omega)] at h1
  rw [pow_mul]
  exact (pow_le_pow_of_le_one (by positivity) h1'
    (Nat.pow_le_pow_left (forty_mul_largeFiberExponent_add_five_le m) _)).trans
      (pow_le_pow_left₀ (by positivity) h1 _)

theorem coprime_factor_cut_norm : Statements.CoprimeFactorCutNorm := by
  intro n s _ hs m _ hcop A _ _ hA f hf δ hδ hδf
  classical
  have hε0 : δ ^ 2 ^ s ≤ ‖gowersInner s (fun _ => f)‖ := pow_le_norm_gowersAvg s f δ hδ hδf
  have hε1 : δ ^ 2 ^ s ≤ 1 := hε0.trans (norm_gowersInner_le_one _ fun _ => hf)
  obtain ⟨u, hu, hIP⟩ := exists_pow_le_norm_gowersInner_prod hs m hcop A hA f hf (δ ^ 2 ^ s)
    (by positivity) hε0 (univ.erase fun _ => false) (notMem_erase _ _)
  have hcard : #(univ.erase (fun _ => false : Fin s → Bool)) = 2 ^ s - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  rw [hcard] at hIP
  rw [gowersInner, Finset.expect_comm] at hIP
  obtain ⟨h, hh⟩ := exists_norm_expect_le (fun h : Fin s → (∀ i, A i) => 𝔼 x, cubeProduct
    (fun ω => if ω ∈ univ.erase (fun _ => false) then (fun x => ∏ i, u ω i (x i)) else f) x h)
  refine ⟨fun i a => ∏ ω ∈ univ.erase (fun _ => false), conjPow #{j | ω j}
    (u ω i (a + cubeSum ω h i)), fun i a => norm_prod_le_one _ _ fun ω _ => by
      rw [norm_conjPow]; exact hu ω i _, ?_⟩
  have hexp : (∏ i, 2 ^ (s + 1) * (40 * largeFiberExponent (m i) + 5) ^ (s - 2)) ^ (2 ^ s - 1) ≤
      (∏ i, 2 ^ (s + 1) *
        min (40 * m i + 45) (240 * (1 + Nat.log 2 (m i))) ^ (s - 2)) ^ (2 ^ s - 1) := by
    gcongr with i
    exact forty_mul_largeFiberExponent_add_five_le (m i)
  rw [pow_mul]
  refine le_trans (pow_le_pow_of_le_one (by positivity) hε1 hexp) ?_
  refine hIP.trans (hh.trans (le_of_eq (congrArg _ (Finset.expect_congr rfl fun x _ => ?_))))
  rw [cubeProduct, ← Finset.mul_prod_erase univ _ (mem_univ (fun _ => false : Fin s → Bool))]
  have h0 : #{i | (fun _ => false : Fin s → Bool) i} = 0 := by simp
  have h1 : cubeSum (fun _ => false : Fin s → Bool) h = 0 := by simp [cubeSum]
  rw [h0, h1, conjPow_zero, add_zero,
    ite_eq_right_iff.2 (fun h => absurd h (notMem_erase _ _))]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ω hω => ?_
  rw [ite_eq_left_iff.2 (fun h => absurd hω h), conjPow_prod]
  rfl

end

end B0056
