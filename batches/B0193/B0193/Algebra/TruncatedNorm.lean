module

public import B0193.Algebra.NormFiltration
public import B0193.Algebra.NormReduction

public section

namespace B0193

open Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem card_zmod_space (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] : Nat.card V = p ^ Module.finrank (ZMod p) V := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := V), Nat.card_zmod]

theorem card_reduction (p : ℕ) [Fact p.Prime] (N : Submodule R M)
    [Finite (M ⧸ (N ⊔ multiples p R M))] :
    Nat.card (M ⧸ (N ⊔ multiples p R M)) = p ^ quotientRank p N := by
  unfold quotientRank
  dsimp only
  let U := N ⊔ multiples p R M
  let : Module (ZMod p) (M ⧸ U) :=
    QuotientAddGroup.zmodModule (H := U.toAddSubgroup) (fun x => by
      change p • x ∈ N ⊔ multiples p R M
      apply Submodule.mem_sup_right
      rw [← Nat.cast_smul_eq_nsmul R]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  have : Finite (M ⧸ U) := by assumption
  change Nat.card (M ⧸ U) = p ^ Module.finrank (ZMod p) (M ⧸ U)
  exact card_zmod_space p (M ⧸ U)

theorem quotientRank_mono (p : ℕ) [hp : Fact p.Prime] {U V : Submodule R M}
    (h : U ⊔ multiples p R M ≤ V ⊔ multiples p R M)
    [Finite (M ⧸ (U ⊔ multiples p R M))] :
    quotientRank p V ≤ quotientRank p U := by
  have := finite_quotient_of_le h
  have hc := index_le_of_le h
  rw [card_reduction p V, card_reduction p U] at hc
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hc

theorem rank_filtration (p : ℕ) [hp : Fact p.Prime] [IsNoetherianRing R]
    [Module.Finite R M] (I : Ideal R) (hi : I ≤ Ring.jacobson R)
    (J : ℕ → Submodule R M) (hj : ∀ i, J (i + 1) = I • J i)
    (k : ℕ) (hk : Infinite (M ⧸ multiples p R M) ∨ k ≤ quotientRank p (⊥ : Submodule R M))
    (d : ℕ) [hfin : Finite (M ⧸ (J d ⊔ multiples p R M))] :
    min d k ≤ quotientRank p (J d) := by
  let Z := multiples p R M
  revert hfin
  induction d with
  | zero => intro; simp
  | succ d ih =>
    intro hfin
    have hle : J (d + 1) ⊔ Z ≤ J d ⊔ Z :=
      sup_le_sup (by rw [hj]; exact smul_le_right) le_rfl
    have := finite_quotient_of_le hle
    have hr := quotientRank_mono (U := J (d + 1)) (V := J d) p hle
    rcases hr.eq_or_lt with he | hl
    · have hcard : Nat.card (M ⧸ (J (d + 1) ⊔ Z)) = Nat.card (M ⧸ (J d ⊔ Z)) := by
        unfold Z
        rw [card_reduction, card_reduction, he]
      have hzero : J d ≤ Z := by
        rw [hj] at hcard
        have hfinite : Finite (M ⧸ (I • J d ⊔ Z)) := by rwa [← hj]
        exact (index_eq_iff_le (J d) Z I (IsNoetherian.noetherian _) hi).mp hcard
      have hf : Finite (M ⧸ Z) := finite_quotient_of_le (sup_le hzero le_rfl)
      have hk' : k ≤ quotientRank p (⊥ : Submodule R M) :=
        hk.resolve_left fun h => h.false
      rw [← he]
      exact (min_le_right _ _).trans (hk'.trans (quotientRank_mono p
        (show J d ⊔ Z ≤ ⊥ ⊔ Z by rw [bot_sup_eq]; exact sup_le hzero le_rfl)))
    · have hd : min d k ≤ quotientRank p (J d) := ih
      omega

theorem truncated_norm : Statements.TruncatedNorm := by
  intro p hp Y _ _ _ n k U hf hk
  let R := Series p 1
  let T : R := MvPowerSeries.X 0
  let Z := multiples p R Y
  let D := (p - 1) * p ^ n
  let J (i : ℕ) := Ideal.span {T ^ i} • (⊤ : Submodule R Y)
  have hj (i : ℕ) : J (i + 1) = Ideal.span {T} • J i := by
    unfold J
    rw [← Submodule.smul_assoc]
    change _ = (Ideal.span {T} * Ideal.span {T ^ i}) • (⊤ : Submodule R Y)
    rw [Ideal.span_singleton_mul_span_singleton, pow_succ']
  have hi : Ideal.span {T} ≤ Ring.jacobson R := by
    rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.ringJacobson_eq_maximalIdeal,
      IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (MvPowerSeries.X (0 : Fin 1) : Series p 1)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have hu : U ⊔ Z ≤ J D ⊔ Z := by
    apply sup_le _ le_sup_right
    have hin : Ideal.span {normElement p n} ≤ Ideal.span {T ^ D} ⊔ Ideal.span {(p : R)} := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact Submodule.mem_sup.mpr ⟨T ^ D, Ideal.mem_span_singleton_self _, _,
        norm_sub_power_mem p n, add_sub_cancel _ _⟩
    unfold J Z multiples
    rw [← Submodule.sup_smul]
    exact Submodule.smul_mono hin le_rfl
  have : Finite (Y ⧸ (U ⊔ Z)) := finite_quotient_of_le le_sup_left
  have := finite_quotient_of_le hu
  exact (rank_filtration p _ hi J hj k hk D).trans (quotientRank_mono p hu)

end B0193
