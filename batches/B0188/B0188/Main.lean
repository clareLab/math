module

public import B0188.ProP.RankApproximation

public section

namespace B0188

open B0176 B0183 Filter Topology IsLocalRing MatrixRepresentation

universe v u w z

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem elementaryLimits_of_chain (ch : SeparatingChain G) (s : R) (hs : Irreducible s)
    (q : ℕ) (hq : 0 < q) (h : ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c),
      ∃ e : Multiset ℕ, RankLimit (A.map (toLocalization G R)) ((e.card : ℝ) / q) ∧
        ElementaryExponentLimit s A q e) : ElementaryLimits G R q s := by
  classical
  intro a c A
  obtain ⟨e, hl, E, hE, hch⟩ := h A
  have ht := (rankLimit_iff_tendsto_atBot ch _ _).mp hl
  have hm (i : ℕ) : Tendsto (fun U => ((E U).count i : ℝ) / U.toSubgroup.index)
      atBot (𝓝 ((e.count i : ℝ) / q)) :=
    (tendsto_atBot_iff_separatingChain ch _ _).mpr fun c => (hch c).2.1 i
  have hc (i : ℕ) : Tendsto (fun U => (exponentCount (E U) i : ℝ) / U.toSubgroup.index)
      atBot (𝓝 ((exponentCount e i : ℝ) / q)) := by
    induction i with
    | zero =>
      simp [exponentCount]
      exact tendsto_const_nhds
    | succ i ih =>
      simp only [exponentCount_succ, Nat.cast_add, add_div]
      exact ih.add (hm i)
  have unique (f : Multiset ℕ) (hf : ∀ h, Tendsto (normalizedCongruenceRank s A h) atBot
      (𝓝 ((exponentCount f h : ℝ) / q))) : f = e := by
    have := openNormal_nonempty G
    have eq (i : ℕ) : exponentCount f i = exponentCount e i := by
      have he : Tendsto (normalizedCongruenceRank s A i) atBot
          (𝓝 ((exponentCount e i : ℝ) / q)) := by
        refine (hc i).congr' (Eventually.of_forall fun U => ?_)
        let _ := Fintype.ofFinite (GroupQuotient U)
        rw [normalizedCongruenceRank_eq, (hE U).count_eq hs]
        rfl
      have hp : (q : ℝ) ≠ 0 := by positivity
      have hh := congrArg (· * (q : ℝ)) (tendsto_nhds_unique (hf i) he)
      rw [div_mul_cancel₀ _ hp, div_mul_cancel₀ _ hp] at hh
      exact_mod_cast hh
    apply Multiset.ext.mpr
    intro i
    have hh := eq (i + 1)
    rw [exponentCount_succ, exponentCount_succ, eq i] at hh
    exact Nat.add_left_cancel hh
  refine ⟨e, ⟨ht, ?_, E, hE, ?_, hm, ?_⟩, fun f hf => unique f hf.2.1⟩
  · intro i
    refine (hc i).congr' (Eventually.of_forall fun U => ?_)
    let _ := Fintype.ofFinite (GroupQuotient U)
    rw [normalizedCongruenceRank_eq, (hE U).count_eq hs]
    rfl
  · intro i
    exact (tendsto_atBot_iff_separatingChain ch _ _).mpr fun c => (hch c).1 i
  intro i
  have he (l : Multiset ℕ) (n : ℕ) :
      (exponentTail l i : ℝ) / n = (l.card : ℝ) / n - (exponentCount l i : ℝ) / n := by
    rw [← sub_div, ← exponentCount_add_tail l i, Nat.cast_add, add_sub_cancel_left]
  rw [he e q]
  refine (ht.sub (hc i)).congr' (Eventually.of_forall fun U => ?_)
  let _ := Fintype.ofFinite (GroupQuotient U)
  change _ = (exponentTail (E U) i : ℝ) / U.toSubgroup.index
  rw [he (E U) U.toSubgroup.index]
  unfold normalizedRank quotientRank
  rw [quotientMatrix_integral, (hE U).card_eq_rank]
  rfl

theorem elementaryLimits_of_residue (ch : SeparatingChain G)
    (h : HasIntegralApproximation G (ResidueField R)) (s : R) (hs : Irreducible s) :
    ElementaryLimits G R 1 s := by
  apply elementaryLimits_of_chain ch s hs 1 Nat.zero_lt_one
  intro a c A
  obtain ⟨d, hl, hu⟩ := rankLimit_of_residue h (IsDiscreteValuationRing.not_a_field R) A
  obtain ⟨e, he, ht⟩ := exists_elementaryExponentLimit s hs A h d hl hu
  exact ⟨e, by simpa only [he, Nat.cast_one, div_one] using hl, ht⟩

theorem residualRankLimit (ch : SeparatingChain G)
    (h : HasIntegralApproximation G (ResidueField R)) (s : R) (hs : Irreducible s) :
    ResidualRankLimit G R s := by
  have hm : s ∈ maximalIdeal R := hs.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self s
  have hd : ∀ a ∈ maximalIdeal R, s ∣ a := by
    intro x hx
    rwa [hs.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
  intro a c A
  exact (tendsto_atBot_iff_separatingChain ch _ _).mpr (congruenceLimit_one s hd hm h A)

theorem elementaryDivisorApproximation :
    Statements.ElementaryDivisorApproximation.{v,u,w} := by
  intro p _ R _ _ _ _ s hs G _ _ _ _ _
  constructor
  · intro hg h
    obtain ⟨⟨ch⟩, hr⟩ := chain_and_approximation.{_,u,_} hg h
    exact ⟨elementaryLimits_of_residue ch (hr (ResidueField R)) s hs,
      residualRankLimit ch (hr (ResidueField R)) s hs⟩
  constructor
  · intro hg X _ b _ a c A
    exact ((principalFreeApproximation p R G hg X b).1 A).1
  intro H _ ho hh h
  obtain ⟨⟨ch⟩, hr⟩ := chain_and_approximation.{_,u,_} hh h
  obtain ⟨c⟩ := chain_of_open H ho ch
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  have hp : 0 < H.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  apply elementaryLimits_of_chain c s hs H.index hp
  exact fun {_ _} A => elementaryExponentLimit_overgroup H ho s hs A (hr (ResidueField R))

theorem compactTransfer : Statements.CompactTransfer := by
  intro G _ _ _ _ h
  obtain ⟨ch⟩ := h
  constructor
  · intro p _ hr R _ _ _ hp
    exact IntegralNet.limits (integralNet_of_fields hp ch hr)
  constructor
  · intro k _ hr R _ _ f hf
    apply IntegralNet.limits
    apply IntegralNet.of_injective f hf
    intro a c A
    obtain ⟨s, hs, M, hm⟩ := exists_smul_matrix_eq A
    refine ⟨innerRank M, ?_, ?_⟩
    · rw [← quotientRankLimit_smul_iff hs, hm]
      exact (rankLimit_iff_tendsto_atBot ch _ _).mp (hr M)
    rw [← quotientRankBound_smul_iff hs, hm]
    exact fun U => (normalizedRank_le_innerRank _ _).trans
      (Nat.cast_le.mpr (innerRank_map_le (toLocalization G k).toRingHom M))
  intro R _ _ _ hr
  have hn : IntegralNet G R := by
    intro a c A
    exact integralNet_of_residue (R := R) ch hr A
  exact ⟨IntegralNet.limits hn, fun _ _ _ f hf =>
    IntegralNet.limits (IntegralNet.of_injective f hf hn), fun s hs =>
      ⟨elementaryLimits_of_residue ch hr s hs, residualRankLimit ch hr s hs⟩⟩

end B0188
