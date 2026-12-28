module

public import B0176.Valuation.CoherentKernel
public import B0176.Valuation.HahnCounterexample
public import B0176.Valuation.RankOne
public import B0176.Valuation.SmallWitness

@[expose] public section

noncomputable section

namespace B0176

universe u w

def RealValueGroupLift : Prop :=
  ∀ (K : Type u) [Field K] (Γ : AddSubgroup ℝ) (v : AddValuation K (WithTop Γ)),
    (∀ γ : Γ, ∃ x, v x = γ) → Γ = ⊤ → BoundedBallChainsIntersect v → ∀ (X : Type w) [Nonempty X],
      HasFreeRightKernels (Series (integer v) X) ∧ InnerRanksPreserved v X

theorem realCriterion_of (h : RealValueGroupLift.{u, w}) : Statements.RealCriterion.{u, w} := by
  intro K _ Γ _ v hsurj X _
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t, ht, htop⟩ := exists_val_pos hsurj
  have htV : t ∈ integer v := ht.le
  have ht0 : (⟨t, htV⟩ : integer v) ≠ 0 := fun h0 =>
    (v.ne_top_iff).mp htop (congrArg Subtype.val h0)
  have htu : ¬ IsUnit (⟨t, htV⟩ : integer v) := by
    rintro ⟨u, hu⟩
    have h1 : (u : integer v) * ↑u⁻¹ = 1 := u.mul_inv
    have h2 := congrArg (fun y : integer v => v (y : K)) h1
    simp only [Subring.coe_mul, Subring.coe_one, v.map_mul, v.map_one] at h2
    have h3 : v ((u : integer v) : K) = v t := by rw [hu]
    have h5 : 0 < v ((u : integer v) : K) + v ((↑u⁻¹ : integer v) : K) := by
      rw [h3]
      exact lt_of_lt_of_le ht (le_add_of_nonneg_right (↑u⁻¹ : integer v).2)
    rw [h2] at h5
    exact lt_irrefl _ h5
  intro P
  have hsuff : P → HasFreeRightKernels (Series (integer v) X) ∧ InnerRanksPreserved v X := by
    rintro ⟨hd | htop', hb⟩
    · obtain ⟨d, hd, hmin⟩ := hd
      have := isPrincipalIdealRing_integer (v := v) hd hmin
      have := isFractionRing_integer (v := v)
      exact ⟨Series.hasFreeRightKernels, fun A => (Series.innerRank_map_eq (K := K) A).symm⟩
    · exact h K Γ v hsurj htop' hb X
  have hnec : ¬ P → ¬ WeakDimensionLETwo (Series (integer v) X) ∧
      ¬ IsSylvesterDomain (Series (integer v) X) ∧ ¬ InnerRanksPreserved v X := by
    intro hP
    refine not_criterion_properties hsurj (fun hc => hP ?_) X x
    by_contra hP'
    by_cases hb : BoundedBallChainsIntersect v
    · have hnd : ¬ ((∃ d : Γ, 0 < d ∧ ∀ g : Γ, 0 < g → d ≤ g) ∨ Γ = ⊤) := fun h' => hP' ⟨h', hb⟩
      push Not at hnd
      exact not_interpolationOver_of_dense (by push Not; exact hnd.1) hnd.2 hc.1
    · exact not_nestedBallsCondition hb hc.2
  have hfree : HasFreeRightKernels (Series (integer v) X) → P := by
    intro hF
    by_contra hP
    exact (hnec hP).1 (weakDimensionLETwo_of_hasFreeRightKernels hF)
  have hdim : HasWeakGlobalDimension (Series (integer v) X) 2 →
      WeakDimensionLETwo (Series (integer v) X) := by
    rintro (⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h', -⟩)
    · exact absurd h' (by norm_num)
    · exact absurd h' (by norm_num)
    · exact h'
  refine ⟨⟨⟨fun hW => ?_, fun hP => ?_⟩, ⟨fun hS => ?_, fun hP => ?_⟩, ⟨fun hR => ?_, fun hP => ?_⟩,
    fun hP hW => (hnec hP).1 hW⟩,
    ⟨fun hC => hfree (Series.hasFreeRightKernels_of_isRightCoherent hC), fun hP => ?_⟩,
    ⟨fun hC => hfree ?_, fun hP => ?_⟩, fun hP => ?_⟩
  · by_contra hP
    exact (hnec hP).1 (hdim hW)
  · exact Or.inr (Or.inr ⟨rfl, weakDimensionLETwo_of_hasFreeRightKernels (hsuff hP).1,
      Series.not_weakDimensionLEOne x ht0 htu⟩)
  · by_contra hP
    exact (hnec hP).2.1 hS
  · exact Series.isSylvesterDomain_of_innerRanksPreserved (hsuff hP).2
  · by_contra hP
    exact (hnec hP).2.2 hR
  · exact (hsuff hP).2
  · obtain ⟨hF, -⟩ := hsuff hP
    intro a b A
    obtain ⟨l, U, hU, -⟩ := hF A
    exact ⟨l, U, hU⟩
  · exact HasFreeRightKernels.of_ringEquiv Series.reverse.symm
      (Series.hasFreeRightKernels_op_of_isRightCoherent hC)
  · obtain ⟨hF, -⟩ := hsuff hP
    have hF' : HasFreeRightKernels (Series (integer v) X)ᵐᵒᵖ :=
      HasFreeRightKernels.of_ringEquiv Series.reverse hF
    intro a b A
    obtain ⟨l, U, hU, -⟩ := hF' A
    exact ⟨l, U, hU⟩
  · obtain ⟨hF, -⟩ := hsuff hP
    exact ⟨hF, HasFreeRightKernels.of_ringEquiv Series.reverse hF⟩

end B0176
