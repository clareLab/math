module

public import B0183.Statements.Main
public import B0183.ProP.OvergroupApproximation
public import B0183.ProP.AttainedDenominator

public section

noncomputable section

namespace B0183

open B0176 Filter IsLocalRing

universe u v w z

theorem freeApproximation : Statements.FreeApproximation.{u, v, w, z} := by
  have hE : Statements.PrincipalEmbedding.{u} := by
    intro R _ _ _ x hx hu
    obtain ⟨O, _, _, _, _, _, f, hf, hm⟩ := exists_complete_principal_extension hx hu
    refine ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      f, hf, hm, fun he => ?_⟩
    rw [he, Ideal.mem_bot] at hm
    exact hx (hf (hm.trans (map_zero f).symm))
  refine ⟨hE, ?_⟩
  intro p _ R _ _ _ hp G _ _ _ _ _ hG X b a c A
  obtain ⟨U, _⟩ := hG.basis Set.univ Filter.univ_mem
  have : Nonempty (OpenNormalSubgroup G) := ⟨U⟩
  obtain ⟨s, hs, M, hM⟩ := exists_smul_matrix_eq A
  have hex : ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : IsPrincipalIdealRing S)
      (_ : IsLocalRing S) (_ : IsAdicComplete (maximalIdeal S) S) (ι : R →+* S),
      Function.Injective ι ∧ (p : S) ∈ maximalIdeal S := by
    by_cases hz : (p : R) = 0
    · have : IsAdicComplete (maximalIdeal (FractionRing R)) (FractionRing R) := by
        rw [maximalIdeal_eq_bot]
        infer_instance
      refine ⟨FractionRing R, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, algebraMap R _, IsFractionRing.injective R _, ?_⟩
      rw [maximalIdeal_eq_bot]
      exact natCast_mem_bot_of_eq_zero hz
    obtain ⟨O, _, _, _, _, _, f, hf, hm, _⟩ := hE R p hz hp
    rw [map_natCast] at hm
    exact ⟨O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f, hf, hm⟩
  obtain ⟨S, _, _, _, _, _, ι, hι, hS⟩ := hex
  have : CharP (ResidueField S) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue S), residue_eq_zero_iff]
    exact hS)
  let N := M.map (mapCoefficients G ι)
  have he : normalizedRank (N.map (toLocalization G S)) = normalizedRank A := by
    funext U
    rw [normalizedRank_mapCoefficients ι hι, ← hM, normalizedRank_smul hs]
  obtain ⟨hl, hb⟩ := (principalFreeApproximation p S G hG X b).1 N
  unfold QuotientRankLimit at hl
  unfold QuotientRankBound at hb
  rw [he] at hl hb
  have hle : innerRank N ≤ innerRank A := by
    exact_mod_cast le_of_tendsto hl (Eventually.of_forall (normalizedRank_le_innerRank A))
  have hpos : A ≠ 0 → 0 < innerRank N := by
    intro hn
    obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra! h
      exact hn (Matrix.ext h)
    apply one_le_innerRank (i := i) (j := j)
    intro hz
    have hm : M i j = 0 := by
      refine Subtype.ext (funext fun U => ?_)
      ext x
      have hh := congrArg (fun y : completedGroupAlgebra G S => (y.val U).coeff x) hz
      change (MonoidAlgebra.mapRingHom _ ι ((M i j).val U)).coeff x = (0 : S) at hh
      rw [MonoidAlgebra.coeff_mapRingHom] at hh
      exact hι (hh.trans (map_zero ι).symm)
    have hc : algebraMap R (FractionRing R) s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs)
    have h := congrFun (congrFun hM i) j
    rw [Matrix.smul_apply, ← algebraMap_smul (FractionRing R) s, Matrix.map_apply,
      hm, map_zero] at h
    exact smul_ne_zero hc hij h
  have hz (ha : A = 0) : innerRank A ≤ 0 :=
    innerRank_le_of_eq_mul (r := 0) 0 0 (by rw [ha, Matrix.zero_mul])
  refine ⟨⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, hι⟩, ⟨s, hs, M, hM⟩, innerRank N, hl, hb, hle, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun y hy => le_of_tendsto hl (Eventually.of_forall fun U => hy ⟨U, rfl⟩)⟩
    rintro _ ⟨U, rfl⟩
    exact hb U
  · exact ⟨fun h => Classical.byContradiction fun ha => (hpos ha).ne' h,
      fun ha => Nat.eq_zero_of_le_zero (hle.trans (hz ha))⟩
  · intro hr
    by_cases ha : A = 0
    · exact le_antisymm hle ((hz ha).trans (Nat.zero_le _))
    exact le_antisymm hle (hr.trans (hpos ha))
  · intro O _ _ _ _ _ _ f hf t ht B hB
    have h := ((principalFreeApproximation p O G hG X b).1 (B.map (mapCoefficients G f))).1
    have he' : normalizedRank ((B.map (mapCoefficients G f)).map (toLocalization G O)) =
        normalizedRank A := by
      funext U
      rw [normalizedRank_mapCoefficients f hf, ← hB, normalizedRank_smul ht]
    unfold QuotientRankLimit at h
    rw [he'] at h
    exact_mod_cast tendsto_nhds_unique hl h

theorem adicExpansion : Statements.AdicExpansion := by
  intro p _ R _ I _ hp G _ _ _ _ _ hG X b
  exact ⟨magnusExpansion I hp hG b, magnusExpansion_scalar I hp hG b,
    magnusExpansion_generator I hp hG b⟩

theorem isSylvesterDomain_of_equiv {S T : Type*} [Ring S] [Ring T] (e : S ≃+* T)
    (h : IsSylvesterDomain T) : IsSylvesterDomain S := by
  have : Nontrivial T := h.1
  refine ⟨e.symm.injective.nontrivial, fun {a m c} P Q hPQ => ?_⟩
  have hr := h.2 (P.map e.toRingHom) (Q.map e.toRingHom) (by
    rw [← Matrix.map_mul, hPQ, Matrix.map_zero _ (map_zero _)])
  rwa [innerRank_map_eq_of_leftInverse e.toRingHom e.symm.toRingHom e.symm_apply_apply P,
    innerRank_map_eq_of_leftInverse e.toRingHom e.symm.toRingHom e.symm_apply_apply Q] at hr

theorem principalSylvester : Statements.PrincipalSylvester := by
  intro p _ R _ _ _ _ _ _ G _ _ _ _ _ hG X b
  exact isSylvesterDomain_of_equiv
    (magnusExpansion (maximalIdeal R) (natCast_mem_maximalIdeal p) hG b)
    Series.isSylvesterDomain_principal

theorem openSubgroupApproximation : Statements.OpenSubgroupApproximation.{u, v, w, z} := by
  refine ⟨?_, ?_, ?_, attainedDenominator, ?_⟩
  · intro R _ _ G _ _ _ _ _ H _ ho a c A
    exact exists_integral_restriction H ho A
  · intro R _ _ G _ _ _ _ _ H _ ho a c A h
    exact rankLimit_denominator H ho A h
  · intro R _ _ G _ _ _ _ _ H _ ho a c A h
    obtain ⟨s, hs, M, hM⟩ := exists_smul_matrix_eq A
    obtain ⟨B, he⟩ := exists_integral_restriction H ho M
    obtain ⟨d, hd⟩ := h B
    have ht : Tendsto (subgroupIntersection H) atBot atBot := by
      refine Filter.tendsto_atBot.mpr fun W => ?_
      obtain ⟨U, _, hu⟩ := exists_subgroupIntersection_le H ho W
      exact (eventually_le_atBot U).mono fun _ hv => (subgroupIntersection_mono H hv).trans hu
    refine ⟨d, ?_⟩
    change QuotientRankLimit A ((d : ℝ) / H.index)
    rw [← quotientRankLimit_smul_iff hs, hM]
    unfold QuotientRankLimit at hd ⊢
    refine ((hd.comp ht).div_const (H.index : ℝ)).congr' ?_
    have hc : IsClosed (H : Set G) := (⟨H, ho⟩ : OpenSubgroup G).isClosed
    obtain ⟨U, hu⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
      ⟨hc, ho⟩ (one_mem H)
    filter_upwards [eventually_le_atBot U] with V hV
    exact (he V (fun _ hx => hu (hV hx))).symm
  intro p _ R _ _ _ _ _ G _ _ _ _ _ H _ ho hH X b
  obtain ⟨W₀, _⟩ := hH.basis Set.univ Filter.univ_mem
  constructor
  case right =>
    intro F _ _ f hf
    refine ⟨fun U h => normalizedRank_subgroupSum R f U h, ?_⟩
    have h : ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), ∀ x : F, f x ∈ U → x = 1 := by
      rw [eventually_all]
      intro x
      by_cases hx : x = 1
      · exact Eventually.of_forall fun _ _ => hx
      by_cases hmem : f x ∈ H
      · let y : H := ⟨f x, hmem⟩
        have hn : (1 : H) ≠ y := by
          intro he
          have he' : f x = 1 := congrArg Subtype.val he.symm
          exact hx (hf (he'.trans (map_one f).symm))
        obtain ⟨W, hw⟩ := hH.basis {y}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds hn)
        obtain ⟨U, _, hu⟩ := exists_subgroupIntersection_le H ho W
        exact (eventually_le_atBot U).mono fun _ hv hV =>
          False.elim (hw (show y ∈ W from hu (hv hV)) rfl)
      · obtain ⟨U, hu, _⟩ := exists_subgroupIntersection_le H ho W₀
        exact (eventually_le_atBot U).mono fun _ hv hV => False.elim (hmem (hu (hv hV)))
    refine h.mono fun U hU => normalizedRank_subgroupSum R f U ?_
    intro x y he
    apply inv_mul_eq_one.mp
    apply hU
    rw [map_mul, map_inv]
    exact QuotientGroup.eq.mp he
  intro a c A
  obtain ⟨s, hs, M, hM⟩ := exists_smul_matrix_eq A
  obtain ⟨B, he⟩ := exists_integral_restriction H ho M
  obtain ⟨_, _, d, hl, hb, _⟩ := freeApproximation.{u, v, w, u}.2 p R
    ((mem_maximalIdeal _).mp (natCast_mem_maximalIdeal p)) H hH X b (B.map (toLocalization H R))
  have ht : Tendsto (subgroupIntersection H) atBot atBot := by
    refine Filter.tendsto_atBot.mpr fun W => ?_
    obtain ⟨U, _, hu⟩ := exists_subgroupIntersection_le H ho W
    exact (eventually_le_atBot U).mono fun _ h => (subgroupIntersection_mono H h).trans hu
  refine ⟨d, ?_, fun U hU => ?_⟩
  · rw [← quotientRankLimit_smul_iff hs, hM]
    unfold QuotientRankLimit at hl ⊢
    refine ((hl.comp ht).div_const (H.index : ℝ)).congr' ?_
    obtain ⟨U, hU, _⟩ := exists_subgroupIntersection_le H ho W₀
    filter_upwards [eventually_le_atBot U] with V hV
    exact (he V (fun _ hx => hU (hV hx))).symm
  · rw [← normalizedRank_smul hs, hM]
    exact (he U hU).le.trans (div_le_div_of_nonneg_right (hb _) (Nat.cast_nonneg _))

open B0176.Series in
theorem seriesApproximation : Statements.SeriesApproximation := by
  intro k _ X a c A
  constructor
  · intro m ψ
    obtain ⟨P, Q, h, _⟩ := exists_eq_mul_injective A
    change (Series.matrixEvaluation ψ A).rank ≤ _
    have he := congrArg (Series.matrixEvaluation ψ) h
    rw [he, Series.matrixEvaluation_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (by
      simpa using (Matrix.rank_le_card_width (Series.matrixEvaluation ψ P)))
  classical
  obtain ⟨J, hJ⟩ := finiteSubalphabetRank A
  refine ⟨J, ?_⟩
  intro ε hε
  obtain ⟨m, n, ψ, hm, hc, hz, hr⟩ :=
    finiteDimensionalApproximation k J (A.map (restrictRingHom J)) ε hε
  change innerRank (A.map (restrictRingHom J)) = innerRank A at hJ
  rw [hJ] at hr
  refine ⟨m, n, ψ.comp (restrictRingHom J), hm, fun s => ?_, fun f hf => ?_, hr⟩
  · have he : restrictRingHom J (C s : Series k X) = C s := by
      refine Series.ext fun w => ?_
      change (C s : Series k X).coeff (w.map Subtype.val) = _
      simp [coeff_C]
    rw [RingHom.comp_apply, he, hc]
  · refine hz _ fun w hw => hf (w.map Subtype.val) (by simpa using hw) ?_
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property

theorem residualTransfer : Statements.ResidualTransfer := by
  refine ⟨?_, quotientRankSpecialization, ?_⟩
  · intro p _ R _ _ _ G _ _ _ _ _ hG a c A
    have ha := normalizedRank_antitone hG A
    refine ⟨ha, tendsto_atBot_ciSup ha ⟨innerRank A, ?_⟩⟩
    rintro _ ⟨U, rfl⟩
    exact normalizedRank_le_innerRank A U
  constructor
  · intro p _ G _ _ _ _ _ hG h R _ _ _ _ _ a c A
    exact rankLimit_of_residual_approximation hG (natCast_mem_maximalIdeal p) h A
  · intro G _ _ _ _ R _ _ _ _ hn h a c A
    obtain ⟨s, hs, M, hM⟩ := exists_smul_matrix_eq A
    obtain ⟨d, hl, hb⟩ := rankLimit_of_residue h hn M
    rw [← hM, rankLimit_smul_iff hs] at hl
    rw [← hM, quotientRankBound_smul_iff hs] at hb
    exact ⟨d, hl, hb⟩

end B0183
