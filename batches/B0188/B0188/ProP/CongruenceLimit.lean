module

public import B0188.ProP.QuotientCongruence

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MatrixRepresentation IsLocalRing Filter Topology

universe u v

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c r : ℕ} (s : R) (hs : ∀ a ∈ maximalIdeal R, s ∣ a)
  (hm : s ∈ maximalIdeal R) (hn : s ≠ 0)
  (hr : HasIntegralApproximation G (ResidueField R))
  (A : Mat (completedGroupAlgebra G R) a c)

def CongruenceLimit (h : ℕ) (d : ℝ) : Prop :=
  ∀ ch : SeparatingChain G,
    Tendsto (fun n => normalizedCongruenceRank s A h (ch.subgroup n)) atTop (𝓝 d)

include hs hm hr in
omit [IsDomain R] in
theorem congruenceLimit_one :
    CongruenceLimit s A 1 (innerRank (A.map (mapCoefficients G (residue R)))) := by
  intro ch
  refine (hr (A.map (mapCoefficients G (residue R))) ch).congr' (Eventually.of_forall fun i => ?_)
  exact (normalizedCongruenceRank_one s A hs hm _).symm

variable (D : Mat (completedGroupAlgebra G R) a c)
  (P : Mat (completedGroupAlgebra G R) a r) (Q : Mat (completedGroupAlgebra G R) r c)
  (hA : ∀ i j, A i j = algebraMap R _ s * D i j + (P * Q) i j)
  (he : innerRank (A.map (mapCoefficients G (residue R))) = r)

include hs hm hn hr hA he in
theorem congruenceLimit_of_border {h : ℕ} (hh : 0 < h) {d : ℝ}
    (hd : CongruenceLimit s (border (algebraMap R _ s) D P Q) h d) :
    CongruenceLimit s A (h + 1) (d - r) := by
  have ht := congruenceLimit_one s hs hm hr A
  rw [he] at ht
  intro ch
  have hi := fun i => normalizedCongruenceRank_border s A hs hm hn D P Q hA hh (ch.subgroup i)
  have hl := ((hd ch).add (ht ch)).sub_const (2 * (r : ℝ))
  have hu := ((hd ch).add_const (r : ℝ)).sub ((ht ch).const_mul 2)
  rw [show d + r - 2 * r = d - r by ring] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun i => ?_) (fun i => ?_)
  · exact sub_le_iff_le_add.mpr (hi i).2
  · exact le_sub_iff_add_le.mpr (hi i).1

include hn hA in
theorem integralRank_border (U : OpenNormalSubgroup G) :
    integralRank (border (algebraMap R _ s) D P Q) U ≤ integralRank A U + r := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  have ha := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K := FractionRing R) (mem_nonZeroDivisors_of_ne_zero hn)
  have hi := rank_border D P Q (localizedRepresentation R U) (localizedRepresentation_scalar U s)
    ha hA
  have hv : U.toSubgroup.index = Fintype.card (GroupQuotient U) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hp : 0 < (U.toSubgroup.index : ℝ) := by rw [hv]; exact_mod_cast Fintype.card_pos
  unfold integralRank normalizedRank
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', hv]
  change quotientRank ((border (algebraMap R _ s) D P Q).map (toLocalization G R)) U ≤
    quotientRank (A.map (toLocalization G R)) U + r * Fintype.card (GroupQuotient U) at hi
  exact_mod_cast hi

include hs hm hn hr in
theorem exists_congruenceLimit (ch : SeparatingChain G) (h : ℕ) (m : ℕ)
    (hu : ∀ U, integralRank A U ≤ m) :
    ∃ d : ℕ, d ≤ m ∧ CongruenceLimit s A h d := by
  induction h generalizing a c A m with
  | zero =>
    refine ⟨0, Nat.zero_le _, fun l => ?_⟩
    simp only [normalizedCongruenceRank_zero, Nat.cast_zero]
    exact tendsto_const_nhds
  | succ h ih =>
    by_cases hz : h = 0
    · subst h
      have ht := congruenceLimit_one s hs hm hr A
      refine ⟨_, Nat.cast_le (α := ℝ) |>.mp (le_of_tendsto (ht ch) ?_), ht⟩
      refine Eventually.of_forall fun n => ?_
      rw [normalizedCongruenceRank_one s A hs hm]
      exact (integralRank_map_le _ _ _).trans (hu _)
    obtain ⟨r, D, P, Q, he, hA⟩ := lift_factorization (mapCoefficients G (residue R))
      (mapCoefficients_surjective hs hm ch) _ (mapCoefficients_kernel hs hn) A
    let B := border (algebraMap R _ s) D P Q
    have hb (U) : integralRank B U ≤ ((m + r : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      exact (integralRank_border s hn A D P Q hA U).trans (add_le_add_left (hu U) _)
    obtain ⟨d, hd, hl⟩ := ih B (m + r) hb
    have ht := congruenceLimit_of_border s hs hm hn hr A D P Q hA he (Nat.pos_of_ne_zero hz) hl
    have hr' : r ≤ d := by
      have hi : 0 ≤ (d : ℝ) - r := by
        apply ge_of_tendsto (ht ch)
        exact Eventually.of_forall fun i => by unfold normalizedCongruenceRank; positivity
      exact_mod_cast sub_nonneg.mp hi
    refine ⟨d - r, by omega, ?_⟩
    rwa [Nat.cast_sub hr']

end B0188
