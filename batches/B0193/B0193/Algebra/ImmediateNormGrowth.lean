module

public import B0193.Algebra.NormImage
public import B0193.Algebra.ScalarImages

public section

namespace B0193

open Submodule

theorem immediate_norm_growth : Statements.ImmediateNormGrowth := by
  intro p n₀ hp M _ _ _ J hfin hrec R t a ht
  let I := Ideal.span {(p : R)}
  let N := Ideal.span {normElement p n₀}
  have : Finite (M ⧸ (N • J n₀)) := by
    rw [show N • J n₀ = J (n₀ + 1) from (hrec n₀ le_rfl).symm]
    exact hfin _ (by omega)
  obtain ⟨hq, ha⟩ := card_quotient_smul (J n₀) N
  have : Module.Finite R (J n₀) := .of_fg (IsNoetherian.noetherian _)
  obtain ⟨he, hu⟩ := norm_image p n₀ (J n₀)
  obtain ⟨hv, hd⟩ := he.mp ⟨hq, ht⟩
  have step (i : ℕ) (hi : n₀ ≤ i) : J (i + 1) = I • J i := by
    obtain ⟨f, hf⟩ := scalar_image_chain J (fun j => normElement p j) hrec i hi
    have h := norm_image_of_rank p i (J n₀)
      (hd.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos hi)))
    have hm := congrArg (Submodule.map f) h
    unfold multiples at hm
    rw [map_smul'', map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf] at hm
    have heq := congrArg (Submodule.map (J i).subtype) hm
    rw [map_smul'', map_smul'', Submodule.map_top, range_subtype] at heq
    exact (hrec _ hi).trans heq
  constructor
  · have hc : Nat.card (J n₀ ⧸ (N • (⊤ : Submodule R (J n₀)))) = p ^ t := by
      rw [show N • (⊤ : Submodule R (J n₀)) = multiples p R (J n₀) from hu hq ht]
      exact (small_norm_cokernel p n₀ (J n₀) hq ht).2.1
    unfold a
    rw [hrec _ le_rfl, ← hc]
    exact ha.symm
  · intro n hn
    obtain ⟨f, hf⟩ := surjection_of_scalar_image _ _ _ (step n hn)
    have := hfin (n + 1) (by omega)
    have := hfin (n + 2) (by omega)
    exact ⟨step n hn, scalar_quotient_card I _ _ _ (step n hn) (step (n + 1) (by omega)) f hf⟩

end B0193
