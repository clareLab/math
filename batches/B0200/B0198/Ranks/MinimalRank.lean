module

public import B0198.Realizations.RankLaws
public import B0198.Realizations.TotallyReal
public import B0198.Densities.Limits

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField Filter Topology

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) {𝒜 : RealizationClass}

theorem rosati_mul (hP : Polarisation A) (hF : Faltings A) (u v : A.Endomorphisms) :
    A.rosati (u * v) = A.rosati v * A.rosati u := by
  apply endAction_injective A hF
  refine LinearMap.ext fun y => ?_
  have := weil_eq_zero_right A hP (y := A.endAction (A.rosati (u * v)) y -
    A.endAction (A.rosati v * A.rosati u) y) fun x => by
    rw [map_sub, ← hP.2.2.2.2, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      hP.2.2.2.2, hP.2.2.2.2, sub_self]
  exact sub_eq_zero.mp this

theorem isTotallyRealField_of_rosati (hE : SemisimpleAbelianHypotheses 𝒜) (hA : A ∈ 𝒜 F L)
    (h : ∀ u, A.rosati u = u) : IsTotallyRealField A.Endomorphisms := by
  have hP := hE.polarisation F L A hA
  have hF := hE.faltings F L A hA
  have := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  refine isTotallyRealField_of_trace (fun x y => ?_) fun x hx => ?_
  · have := rosati_mul A hP hF x y
    rw [h, h, h] at this
    exact this
  · have := hE.rosatiPositive F L A hA x hx
    rwa [h] at this

theorem vanishes_excess (hG : Statements.GeneratingClasses) (hE : SemisimpleAbelianHypotheses 𝒜)
    (hA : A ∈ 𝒜 F L) : Vanishes Set.univ fun a => A.rankOver a - A.minimalRank := by
  by_cases hT : IsTotallyRealField A.Endomorphisms
  · have h1 : A.minimalRank = 1 := by
      unfold AbelianRealization.minimalRank
      rw [ite_eq_left hT]
    rw [h1]
    exact vanishes_rankOver A hG hE hA
  · have h0 : A.minimalRank = 0 := by
      unfold AbelianRealization.minimalRank
      rw [ite_eq_right hT]
    obtain ⟨u, hu⟩ : ∃ u, A.rosati u ≠ u := by
      by_contra h
      simp only [ne_eq, not_exists, not_not] at h
      exact hT (isTotallyRealField_of_rosati A hE hA h)
    refine vanishes_of_le (fun a => ?_) (vanishes_points_of_rosati A hG hE hA hu)
    rw [h0, Nat.sub_zero]
    exact rankOver_le A hE.toAbelianHypotheses hA a

theorem minimalRank (hG : Statements.GeneratingClasses) : Statements.MinimalRank := by
  intro 𝒜 hE F L _ _ _ _ _ k A U hA hU
  have h1 : Vanishes U fun a => ∑ i, ((A i).rankOver a - (A i).minimalRank) :=
    vanishes_sum Finset.univ _ fun i _ =>
      vanishes_of_density hU (vanishes_excess (A i) hG hE (hA i))
  refine ⟨h1, ?_, vanishes_sum Finset.univ _ fun i _ => ?_⟩
  · rw [mass_congr (P := fun a => ∀ i, (A i).rankOver a ≤ (A i).minimalRank)
      (Q := fun a => ∑ i, ((A i).rankOver a - (A i).minimalRank) = 0) fun a => by
        rw [Finset.sum_eq_zero_iff]
        exact ⟨fun h i _ => Nat.sub_eq_zero_of_le (h i), fun h i => Nat.sub_eq_zero_iff_le.mp
          (h i (Finset.mem_univ i))⟩]
    exact tendsto_mass_zero_of_vanishes hU h1
  · by_cases hD : Module.finrank ℚ (A i).Endomorphisms = 1
    · simpa only [hD, ite_true] using
        vanishes_of_density hU (vanishes_selmerCorank (A i) hG hE (hA i) hD)
    · simpa only [hD, ite_false] using vanishes_zero U

end B0198.Twists
