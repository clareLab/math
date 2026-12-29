module

public import B0188.LinearAlgebra.SmithCongruence
public import B0188.ProP.FreeCongruenceRanks

@[expose] public section

open B0176 B0183

namespace B0188

open Filter Topology IsLocalRing MatrixRepresentation

universe u v

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ} (s : R) (hs : Irreducible s) (A : Mat (completedGroupAlgebra G R) a c)

include hs in
theorem elementaryExponentLimit_of_congruence {q : ℕ} {e : Multiset ℕ}
    (hl : RankLimit (A.map (toLocalization G R)) ((e.card : ℝ) / q))
    (ht : ∀ h, CongruenceLimit s A h ((exponentCount e h : ℝ) / q)) :
    ElementaryExponentLimit s A q e := by
  classical
  let (U : OpenNormalSubgroup G) : Fintype (GroupQuotient U) := Fintype.ofFinite _
  choose E hE using fun U => exists_elementaryExponents hs (integralQuotientMatrix A U)
  have hc (h : ℕ) (U) : normalizedCongruenceRank s A h U =
      (exponentCount (E U) h : ℝ) / U.toSubgroup.index := by
    rw [normalizedCongruenceRank_eq, (hE U).count_eq hs]
    rfl
  have hr (U) : normalizedRank (A.map (toLocalization G R)) U =
      ((E U).card : ℝ) / U.toSubgroup.index := by
    unfold normalizedRank quotientRank
    rw [quotientMatrix_integral, (hE U).card_eq_rank]
    rfl
  refine ⟨E, hE, fun ch => ⟨?_, ?_, ?_⟩⟩
  · intro h
    have he (k : ℕ) (U) :
        (quotientImageLength s A k U).toNat = truncatedLength (E U) k := by
      unfold quotientImageLength
      rw [(hE U).length_eq hs]
      simp
    simp only [he]
    induction h with
    | zero =>
      simp [truncatedLength]
    | succ h ih =>
      have hh := ih.add (ht (h + 1) ch)
      simp only [hc, ← add_div, ← Nat.cast_add, ← truncatedLength_succ] at hh
      exact hh
  · intro h
    have hh := (ht (h + 1) ch).sub (ht h ch)
    simp only [hc, exponentCount_succ, Nat.cast_add, add_div, add_sub_cancel_left] at hh
    exact hh
  · intro H hH
    have he : exponentCount e H = e.card :=
      congrArg Multiset.card (Multiset.filter_eq_self.mpr hH)
    have hh := (hl ch).sub (ht H ch)
    rw [he, sub_self] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    rw [hr, hc, ← sub_div, ← exponentCount_add_tail _ H, Nat.cast_add, add_sub_cancel_left]

include hs in
theorem exists_exponentCountLimit
    (hr : HasIntegralApproximation G (ResidueField R)) (m : ℕ)
    (hl : RankLimit (A.map (toLocalization G R)) m)
    (hu : QuotientRankBound (A.map (toLocalization G R)) m) :
    ∃ e : Multiset ℕ, e.card = m ∧ ∀ h, CongruenceLimit s A h (exponentCount e h) := by
  have hm : s ∈ maximalIdeal R := by rw [hs.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _
  have hd : ∀ a ∈ maximalIdeal R, s ∣ a := by
    intro x hx
    rwa [hs.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
  obtain ⟨d, hmono, hev, ht⟩ := exists_stable_congruenceLimit s hd hm hs.ne_zero hr A m hl hu
  by_cases hn : Nonempty (SeparatingChain G)
  · obtain ⟨ch⟩ := hn
    have hz : d 0 = 0 := by
      have hh := ht 0 ch
      simp only [normalizedCongruenceRank_zero] at hh
      exact_mod_cast tendsto_nhds_unique hh tendsto_const_nhds
    obtain ⟨e, he, hc⟩ := exists_exponents_of_monotone d hmono hz m hev
    exact ⟨e, he, fun h => by rw [hc]; exact ht h⟩
  · exact ⟨Multiset.replicate m 0, by simp, fun _ ch => (hn ⟨ch⟩).elim⟩

include hs in
theorem exists_elementaryExponentLimit
    (hr : HasIntegralApproximation G (ResidueField R)) (m : ℕ)
    (hl : RankLimit (A.map (toLocalization G R)) m)
    (hu : QuotientRankBound (A.map (toLocalization G R)) m) :
    ∃ e : Multiset ℕ, e.card = m ∧ ElementaryExponentLimit s A 1 e := by
  obtain ⟨e, he, hc⟩ := exists_exponentCountLimit s hs A hr m hl hu
  refine ⟨e, he, elementaryExponentLimit_of_congruence s hs A ?_ ?_⟩
  · simpa only [he, Nat.cast_one, div_one] using hl
  intro h
  simpa only [Nat.cast_one, div_one] using hc h

theorem freeElementaryDivisors : Statements.FreeElementaryDivisors := by
  intro p _ R _ _ _ _ _ s hs G _ _ _ _ _ hG X _ b a c A
  obtain ⟨hl, hu⟩ := (principalFreeApproximation p R G hG X b).1 A
  exact exists_elementaryExponentLimit s hs A (free_integral_approximation hG b _)
    (innerRank A) (fun ch => hl.comp ch.tendsto_atBot) hu

end B0188
