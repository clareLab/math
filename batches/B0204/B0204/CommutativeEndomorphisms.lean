module

public import B0204.Commutative

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) {𝒜 : RealizationClass}

theorem vanishes_skew (hG : B0198.Statements.GeneratingClasses)
    (hE : SemisimpleAbelianHypotheses 𝒜) (hA𝒜 : A ∈ 𝒜 F L)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    {e : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsPrimitiveIdempotent A e)
    (hsa : IsWeilAdjoint A e e)
    (hu : ∃ u, ¬ IsWeilAdjoint A (e * A.endAction u) (e * A.endAction u)) :
    Vanishes Set.univ (componentRank A e) := by
  have hA := hE.equivariance F L A hA𝒜
  have hF := hE.faltings F L A hA𝒜
  have hP := hE.polarisation F L A hA𝒜
  have heR := mem_endSpan_of_commute A hF e (commute_apply A he.1.2)
  have hfield := field_of_primitive A hA hF hc he
  obtain ⟨u0, hu0⟩ := hu
  obtain ⟨w, hw⟩ : ∃ w : Module.End ℚ_[2] (Space (2 * A.dimension)),
      w = e * A.endAction u0 - A.endAction (A.rosati u0) * e := ⟨_, rfl⟩
  have h1 : IsWeilAdjoint A (e * A.endAction u0) (A.endAction (A.rosati u0) * e) :=
    weilAdjoint_mul A hsa (hP.2.2.2.2 u0)
  have h2 := weilAdjoint_symm A hP h1
  have hws : IsWeilAdjoint A w (-w) := by
    rw [hw, neg_sub]
    exact weilAdjoint_sub A h1 h2
  have hwR : w ∈ endSpan A := by
    rw [hw]
    exact sub_mem (mul_mem_endSpan A heR (endAction_mem A u0))
      (mul_mem_endSpan A (endAction_mem A _) heR)
  have hew : e * w = w := by
    rw [hw, mul_sub, ← mul_assoc, he.1.1, ← mul_assoc,
      mul_comm_endSpan A hc heR (endAction_mem A (A.rosati u0)), mul_assoc, he.1.1]
  have hw0 : w ≠ 0 := by
    intro h0
    apply hu0
    have h3 : e * A.endAction u0 = A.endAction (A.rosati u0) * e :=
      sub_eq_zero.mp (hw ▸ h0)
    intro x y
    rw [h1 x y, h3]
  obtain ⟨s, β, hH⟩ := skew_hypotheses A hE hA𝒜 he.1 hsa hwR hws hew hw0
  refine vanishes_of_generating hG hH _ (fun a ha => ?_) (fun a => ?_)
  · have := componentSelmer_finiteDimensional A hG hE hA𝒜 e a
    obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ_[2])
      (M := componentSelmer A e a)).mp (Nat.pos_of_ne_zero ha)
    exact isGenerating_single A he.1 s hF x.2 fun f hf k h0 =>
      eq_zero_of_endH1_eq_zero A hA he.1 heR hfield x.2 (fun h => hx (Subtype.ext h)) hf k h0
  · have := selmer_finiteDimensional hG hH a
    have := componentRank_le_selmerRank A he.1 s a
    omega

theorem vanishes_pair (hG : B0198.Statements.GeneratingClasses)
    (hE : SemisimpleAbelianHypotheses 𝒜) (hA𝒜 : A ∈ 𝒜 F L)
    (hc : ∀ x y : A.Endomorphisms, x * y = y * x)
    {e e' : Module.End ℚ_[2] (Space (2 * A.dimension))} (he : IsPrimitiveIdempotent A e)
    (h : IsWeilAdjoint A e e') (hne : e' ≠ e) :
    Vanishes Set.univ fun a => min (componentRank A e a) (componentRank A e' a) := by
  have hA := hE.equivariance F L A hA𝒜
  have hF := hE.faltings F L A hA𝒜
  have hK := hE.kummerDescent F L A hA𝒜
  have hP := hE.polarisation F L A hA𝒜
  have he' := primitive_of_weilAdjoint A hA hF hP hc he h
  have heR := mem_endSpan_of_commute A hF e (commute_apply A he.1.2)
  have he'R := mem_endSpan_of_commute A hF e' (commute_apply A he'.1.2)
  have hfield := field_of_primitive A hA hF hc he
  have hfield' := field_of_primitive A hA hF hc he'
  have hcomm : e * e' = e' * e := mul_comm_endSpan A hc heR he'R
  have horth : e' * e = 0 := by
    rcases he.2.2 e' he'.1 with h1 | h1
    · exfalso
      rcases he'.2.2 e he.1 with h2 | h2
      · exact hne (by rw [← h2, hcomm, h1])
      · exact he.2.1 (by rw [← h1, ← hcomm, h2])
    · exact h1
  have hee' : e * e' = 0 := by rw [hcomm, horth]
  obtain ⟨E, hEdef⟩ : ∃ E : Module.End ℚ_[2] (Space (2 * A.dimension)), E = e + e' := ⟨_, rfl⟩
  have hER : E ∈ endSpan A := by
    rw [hEdef]
    exact add_mem heR he'R
  have hEidem : E * E = E := by
    rw [hEdef, add_mul, mul_add, mul_add, he.1.1, he'.1.1, hee', horth, add_zero, zero_add]
  have hEci := isCommutantIdempotent_of_mem A hA hER hEidem
  have hEs : IsWeilAdjoint A E E := by
    have := weilAdjoint_add A h (weilAdjoint_symm A hP h)
    rwa [add_comm e' e, ← hEdef] at this
  obtain ⟨u, hudef⟩ : ∃ u : Module.End ℚ_[2] (Space (2 * A.dimension)), u = e - e' := ⟨_, rfl⟩
  have huR : u ∈ endSpan A := by
    rw [hudef]
    exact sub_mem heR he'R
  have hus : IsWeilAdjoint A u (-u) := by
    rw [hudef, neg_sub]
    exact weilAdjoint_sub A h (weilAdjoint_symm A hP h)
  have hEu : E * u = u := by
    rw [hEdef, hudef, add_mul, mul_sub, mul_sub, he.1.1, he'.1.1, hee', horth]
    abel
  have hu0 : u ≠ 0 := by
    rw [hudef]
    exact sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨s, β, hH⟩ := skew_hypotheses A hE hA𝒜 hEci hEs huR hus hEu hu0
  have hEe : E * e = e := by rw [hEdef, add_mul, he.1.1, horth, add_zero]
  have hEe' : E * e' = e' := by rw [hEdef, add_mul, hee', he'.1.1, zero_add]
  have hcm : ∀ {f : Module.End ℚ_[2] (Space (2 * A.dimension))}, f ∈ endSpan A →
      ∀ g x, f (A.rep g x) = A.rep g (f x) := fun hf => endSpan_commute A hA hf
  refine vanishes_of_generating hG hH _ (fun a ha => ?_) (fun a => ?_)
  · have h1 : componentRank A e a ≠ 0 := fun h0 => ha (by simp [h0])
    have h2 : componentRank A e' a ≠ 0 := fun h0 => ha (by simp [h0])
    have := componentSelmer_finiteDimensional A hG hE hA𝒜 e a
    have := componentSelmer_finiteDimensional A hG hE hA𝒜 e' a
    obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ_[2])
      (M := componentSelmer A e a)).mp (Nat.pos_of_ne_zero h1)
    obtain ⟨x', hx'⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ_[2])
      (M := componentSelmer A e' a)).mp (Nat.pos_of_ne_zero h2)
    have hmono := componentSelmer_mono A hA hK hF he.1 hEci hEe a
    have hmono' := componentSelmer_mono A hA hK hF he'.1 hEci hEe' a
    refine isGenerating_single A hEci s hF (add_mem (hmono x.2) (hmono' x'.2))
      fun f hf k h0 => ?_
    have hfR := componentSpan_le A hER hf
    have hfE : f * E = f := by
      rw [mul_comm_endSpan A hc hfR hER]
      exact mul_of_mem_componentSpan A hEidem hf
    have hfeR := mul_mem_endSpan A hfR heR
    have hfe'R := mul_mem_endSpan A hfR he'R
    have hfe : f * e ∈ componentSpan A e := by
      have : e * (f * e) = f * e := by
        rw [← mul_assoc, ← mul_comm_endSpan A hc hfR heR, mul_assoc, he.1.1]
      rw [← this]
      exact mul_mem_componentSpan A e hfeR
    have hfe' : f * e' ∈ componentSpan A e' := by
      have : e' * (f * e') = f * e' := by
        rw [← mul_assoc, ← mul_comm_endSpan A hc hfR he'R, mul_assoc, he'.1.1]
      rw [← this]
      exact mul_mem_componentSpan A e' hfe'R
    have hX : endH1 A.rep (quadraticCharacter L a) f k x =
        endH1 A.rep (quadraticCharacter L a) (f * e) (hcm hfeR) x := by
      conv_lhs => rw [← endH1_of_mem_componentSelmer A he.1.2 a x.2]
      exact (endH1_mul _ k (commute_apply A he.1.2) _ _).symm
    have hY : endH1 A.rep (quadraticCharacter L a) f k x' =
        endH1 A.rep (quadraticCharacter L a) (f * e') (hcm hfe'R) x' := by
      conv_lhs => rw [← endH1_of_mem_componentSelmer A he'.1.2 a x'.2]
      exact (endH1_mul _ k (commute_apply A he'.1.2) _ _).symm
    rw [map_add, hX, hY] at h0
    have hXe : endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.1.2)
        (endH1 A.rep (quadraticCharacter L a) (f * e) (hcm hfeR) x) =
        endH1 A.rep (quadraticCharacter L a) (f * e) (hcm hfeR) x := by
      rw [← endH1_mul _ (commute_apply A he.1.2) (hcm hfeR) (hcm (mul_mem_endSpan A heR hfeR))]
      exact endH1_congr A (by rw [← mul_assoc, ← mul_comm_endSpan A hc hfR heR, mul_assoc,
        he.1.1]) _ _ _
    have hYe : endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.1.2)
        (endH1 A.rep (quadraticCharacter L a) (f * e') (hcm hfe'R) x') = 0 := by
      rw [← endH1_mul _ (commute_apply A he.1.2) (hcm hfe'R) (hcm (mul_mem_endSpan A heR hfe'R))]
      rw [endH1_congr A (show e * (f * e') = 0 by
        rw [← mul_assoc, ← mul_comm_endSpan A hc hfR heR, mul_assoc, hee', mul_zero]) _
        (hcm (zero_mem _)), endH1_zero]
    have hX0 : endH1 A.rep (quadraticCharacter L a) (f * e) (hcm hfeR) x = 0 := by
      have := congrArg (endH1 A.rep (quadraticCharacter L a) e (commute_apply A he.1.2)) h0
      rwa [map_add, hXe, hYe, add_zero, map_zero] at this
    have hY0 : endH1 A.rep (quadraticCharacter L a) (f * e') (hcm hfe'R) x' = 0 := by
      rwa [hX0, zero_add] at h0
    have hf1 := eq_zero_of_endH1_eq_zero A hA he.1 heR hfield x.2 (fun h => hx (Subtype.ext h))
      hfe _ hX0
    have hf2 := eq_zero_of_endH1_eq_zero A hA he'.1 he'R hfield' x'.2
      (fun h => hx' (Subtype.ext h)) hfe' _ hY0
    rw [← hfE, hEdef, mul_add, hf1, hf2, add_zero]
  · have := selmer_finiteDimensional hG hH a
    have h1 := componentRank_le_selmerRank A hEci s a
    have := componentSelmer_finiteDimensional A hG hE hA𝒜 E a
    have h2 : componentRank A e a ≤ componentRank A E a :=
      Submodule.finrank_mono (componentSelmer_mono A hA hK hF he.1 hEci hEe a)
    have h3 : min (componentRank A e a) (componentRank A e' a) ≤ componentRank A e a :=
      min_le_left _ _
    omega

theorem commutativeSelmerComponents (hG : B0198.Statements.GeneratingClasses) :
    Statements.CommutativeSelmerComponents := by
  intro 𝒜 hE F L _ _ _ _ _ A e U hA𝒜 hc he hU
  have hA := hE.equivariance F L A hA𝒜
  have hF := hE.faltings F L A hA𝒜
  exact ⟨fun hsa => vanishes_of_density hU (vanishes_component A hG hE hA𝒜 hc he.1 hsa
      (field_of_primitive A hA hF hc he)),
    fun hsa hu => vanishes_of_density hU (vanishes_skew A hG hE hA𝒜 hc he hsa hu),
    fun e' h hne => vanishes_of_density hU (vanishes_pair A hG hE hA𝒜 hc he h hne)⟩

end B0204
