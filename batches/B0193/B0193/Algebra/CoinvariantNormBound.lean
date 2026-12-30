module

public import B0193.Algebra.TruncatedNorm

public section

namespace B0193

open Submodule

private theorem filtration_increment {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [IsNoetherianRing R] [Module.Finite R M]
    (p : ℕ) [Fact p.Prime] (I : Ideal R) (hi : I ≤ Ring.jacobson R)
    (J : ℕ → Submodule R M) (hj : ∀ i, J (i + 1) = I • J i)
    (k : ℕ) (hk : Infinite (M ⧸ multiples p R M) ∨ k ≤ quotientRank p (⊥ : Submodule R M))
    (d : ℕ) [hfin : Finite (M ⧸ (J d ⊔ multiples p R M))] :
    quotientRank p (J 0) ≤ quotientRank p (J d) ∧
      min k (d + quotientRank p (J 0)) ≤ quotientRank p (J d) := by
  let Z := multiples p R M
  revert hfin
  induction d with
  | zero => intro; simp
  | succ d ih =>
    intro hfin
    have hl : J (d + 1) ⊔ Z ≤ J d ⊔ Z :=
      sup_le_sup (by rw [hj]; exact smul_le_right) le_rfl
    have := finite_quotient_of_le hl
    have hr := quotientRank_mono (U := J (d + 1)) (V := J d) p hl
    obtain ⟨h₁, h₂⟩ := ih
    refine ⟨h₁.trans hr, ?_⟩
    rcases hr.eq_or_lt with he | hlt
    · have hcard : Nat.card (M ⧸ (J (d + 1) ⊔ Z)) = Nat.card (M ⧸ (J d ⊔ Z)) := by
        unfold Z
        rw [card_reduction, card_reduction, he]
      have hzero : J d ≤ Z := by
        rw [hj] at hcard
        have : Finite (M ⧸ (I • J d ⊔ Z)) := by rwa [← hj]
        exact (index_eq_iff_le (J d) Z I (IsNoetherian.noetherian _) hi).mp hcard
      have hf : Finite (M ⧸ Z) := finite_quotient_of_le (sup_le hzero le_rfl)
      have hk' := hk.resolve_left fun h => h.false
      exact (min_le_left _ _).trans (hk'.trans ((quotientRank_mono p
        (show J d ⊔ Z ≤ ⊥ ⊔ Z by rw [bot_sup_eq]; exact sup_le hzero le_rfl)).trans hr))
    · omega

theorem coinvariant_norm_bound : Statements.CoinvariantNormBound := by
  intro p hp M _ _ _ n k U T c hk hf
  let R := Series p 1
  let Z := multiples p R M
  let D := (p - 1) * p ^ n
  let J (i : ℕ) := Ideal.span {T ^ (i + 1)} • (⊤ : Submodule R M)
  have hj (i : ℕ) : J (i + 1) = Ideal.span {T} • J i := by
    unfold J
    rw [← Submodule.smul_assoc]
    change _ = (Ideal.span {T} * Ideal.span {T ^ (i + 1)}) • (⊤ : Submodule R M)
    rw [Ideal.span_singleton_mul_span_singleton, pow_succ' T (i + 1)]
  have hi : Ideal.span {T} ≤ Ring.jacobson R := by
    rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.ringJacobson_eq_maximalIdeal,
      IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (MvPowerSeries.X (0 : Fin 1) : Series p 1)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have hd : 1 ≤ D := Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos _)
  have hle : U ⊔ Z ≤ J (D - 1) ⊔ Z := by
    apply sup_le _ le_sup_right
    have hin : Ideal.span {normElement p n} ≤ Ideal.span {T ^ D} ⊔ Ideal.span {(p : R)} := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact Submodule.mem_sup.mpr ⟨T ^ D, Ideal.mem_span_singleton_self _, _,
        norm_sub_power_mem p n, add_sub_cancel _ _⟩
    unfold J Z multiples
    rw [Nat.sub_add_cancel hd, ← Submodule.sup_smul]
    exact Submodule.smul_mono hin le_rfl
  have : Finite (M ⧸ (U ⊔ Z)) := finite_quotient_of_le le_sup_left
  have := finite_quotient_of_le hle
  obtain ⟨h₁, h₂⟩ := filtration_increment p _ hi J hj k hk (D - 1)
  have he : quotientRank p (J 0) = c := by simp only [J, zero_add, pow_one, c]
  have h₃ := quotientRank_mono (U := U) (V := J (D - 1)) p hle
  have h₄ : min D k ≤ quotientRank p U := truncated_norm p M n k hf hk
  change max c (min k (D + (c - 1))) ≤ quotientRank p U
  omega

end B0193
