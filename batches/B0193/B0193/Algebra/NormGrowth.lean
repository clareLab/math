module

public import B0193.Algebra.ScalarImages

public section

namespace B0193

open Submodule

theorem norm_growth : Statements.NormGrowth := by
  intro p n₀ hp M _ _ _ J hfin hrec R t a ht
  let I := Ideal.span {(p : R)}
  let N := fun i => Ideal.span {normElement p i}
  have hfinite (i : ℕ) (hi : n₀ ≤ i) : Finite (M ⧸ (N i • J i)) := by
    rw [show N i • J i = J (i + 1) from (hrec i hi).symm]
    exact hfin _ (by omega)
  have := hfinite n₀ le_rfl
  have hq := (card_quotient_smul (J n₀) (N n₀)).1
  have : Module.Finite R (J n₀) := .of_fg (IsNoetherian.noetherian _)
  have hx := (small_norm_cokernel p n₀ (J n₀) hq ht).2.2
  have step (i : ℕ) (hi : n₀ + 2 ≤ i) :
      J (i + 1) = I • J i ∧ a (i + 1) ≤ p ^ t * a i := by
    obtain ⟨f, hf⟩ := scalar_image_chain J (fun j => normElement p j) hrec i (by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have htk : t ≤ p ^ k := by
      refine ht.le.trans (le_trans ?_ (Nat.pow_le_pow_right hp.out.pos
        (show n₀ + 1 ≤ k by omega)))
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    obtain ⟨he, _, hb⟩ := hx _ f hf k htk
    have hu : N (k + 1) • J (k + 1) = I • J (k + 1) := by
      have hm := congrArg (Submodule.map (J (k + 1)).subtype) he
      unfold multiples at hm
      rw [map_smul'', map_smul'', Submodule.map_top, range_subtype] at hm
      exact hm
    have := hfinite (k + 1) (by omega)
    have ha := (card_quotient_smul (J (k + 1)) (N (k + 1))).2
    unfold a
    rw [hrec (k + 1) (by omega)]
    exact ⟨hu, ha.ge.trans (Nat.mul_le_mul_right _ hb)⟩
  intro n hn
  obtain ⟨he, hb⟩ := step n hn
  have he' := (step (n + 1) (by omega)).1
  obtain ⟨f, hf⟩ := surjection_of_scalar_image _ _ _ he
  have := hfin (n + 1) (by omega)
  have := hfin (n + 2) (by omega)
  exact ⟨he, hb, scalar_quotient_card I _ _ _ he he' f hf⟩

end B0193
