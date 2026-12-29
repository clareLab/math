module

public import B0183.ProP.AdicPartialSum
public import B0183.ProP.CharacteristicBound
public import B0176.Series.BaseChange
public import B0176.Series.PrincipalRank
public import B0183.Valuation.DominatingValuation

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w

section Minors

theorem exists_linearIndependent_col {F : Type*} [Field F] {m n : Type*} [Fintype m]
    [Fintype n] (M : Matrix m n F) {k : ℕ} (hk : k ≤ M.rank) :
    ∃ c : Fin k → n, LinearIndependent F fun j => M.col (c j) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F M.col
  have : Finite κ := Finite.of_injective a ha
  let _ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  obtain ⟨e⟩ : Nonempty (Fin k ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hcard]; exact hk)
  exact ⟨a ∘ e, hli.comp e e.injective⟩

theorem exists_det_submatrix_ne_zero {F : Type*} [Field F] {m n : Type*} [Fintype m]
    [Fintype n] (M : Matrix m n F) {k : ℕ} (hk : k ≤ M.rank) :
    ∃ (r : Fin k → m) (c : Fin k → n), (M.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_linearIndependent_col M hk
  have hN : (M.submatrix id c).rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card (b := (M.submatrix id c).col) hc,
      Fintype.card_fin]
  obtain ⟨r, hr⟩ := exists_linearIndependent_col (Matrix.transpose (M.submatrix id c))
    (by rw [Matrix.rank_transpose, hN])
  refine ⟨r, c, ?_⟩
  have hu : IsUnit (M.submatrix r c) :=
    Matrix.linearIndependent_row_iff_isUnit.mp (by exact hr)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem det_submatrix_mul_eq_zero {S : Type*} [CommRing S] {m n ι : Type*} [Fintype ι]
    {k : ℕ} (P : Matrix m ι S) (Q : Matrix ι n S) (hk : Fintype.card ι < k) (r : Fin k → m)
    (c : Fin k → n) : ((P * Q).submatrix r c).det = 0 := by
  classical
  have hd : 0 < k - Fintype.card ι := by omega
  let e : ι ⊕ Fin (k - Fintype.card ι) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  let A : Matrix (Fin k) (Fin k) S :=
    Matrix.of fun i j => Sum.elim (fun t => P (r i) t) (fun _ => 0) (e.symm j)
  let B : Matrix (Fin k) (Fin k) S :=
    Matrix.of fun j l => Sum.elim (fun t => Q t (c l)) (fun _ => 0) (e.symm j)
  have hAB : (P * Q).submatrix r c = A * B := by
    ext i l
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, A, B, Matrix.of_apply]
    rw [← e.sum_comp]
    simp [Fintype.sum_sum_type]
  rw [hAB, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero (e (Sum.inr ⟨0, hd⟩))
    (fun i => by simp [A]), zero_mul]

end Minors

section Reduction

variable {S : Type u} [CommRing S] (p : ℕ) [Fact p.Prime] {h : ℕ} (hk : (p : S) ^ h = 0)
  {C : Type v} [Group C] [Finite C] (hC : IsPGroup p C) {X : Type w} (g : X → C) (J : Finset X)
  (hJ : ∀ x ∉ J, g x = 1)

def reductionFamily : Series.NilpotentFamily (⊥ : Ideal S) (MonoidAlgebra S C) X where
  elem x := single (g x) 1 - 1
  support := J
  eq_zero x hx := by rw [hJ x hx, ← one_def, sub_self]
  nilpotent _ := ⟨h * Nat.card C, fun w hw => by
    have hz := prod_single_sub_one_eq_zero_of_pow p hk C hC (w.map g)
      (by rw [List.length_map]; exact hw)
    have hz' : (w.map fun x => single (g x) (1 : S) - 1).prod = 0 := by
      rw [← hz, List.map_map]
      rfl
    rw [hz']
    exact zero_mem _⟩

theorem reductionFamily_eval_eq_partialSum (f : Series S X) {N : ℕ} (hN : h * Nat.card C ≤ N) :
    (reductionFamily p hk hC g J hJ).eval f = (reductionFamily p hk hC g J hJ).partialSum N f := by
  set y := reductionFamily p hk hC g J hJ
  have hterm : ∀ n, h * Nat.card C ≤ n → y.term n f = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun w hw => ?_
    have hz := prod_single_sub_one_eq_zero_of_pow p hk C hC (w.map g)
      (by rw [List.length_map, (Series.mem_words.mp hw).1]; exact hn)
    have hz' : (w.map y.elem).prod = 0 := by
      rw [← hz, List.map_map]
      rfl
    rw [hz', smul_zero]
  have hsum : ∀ N', N ≤ N' → y.partialSum N' f = y.partialSum N f := by
    intro N' hN'
    unfold Series.NilpotentFamily.partialSum
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hN') fun n hn hn' => ?_).symm
    exact hterm n (hN.trans (not_lt.mp fun h' => hn' (Finset.mem_range.mpr h')))
  refine (y.eq_evalFun fun h' => ⟨max (y.bound h') N, le_max_left _ _, ?_⟩).symm
  rw [hsum _ (le_max_right _ _), sub_self]
  exact zero_mem _

end Reduction

theorem regularMatrix_map {K : Type u} [CommRing K] {L : Type v} [CommRing L] {C : Type w}
    [Group C] {a b : ℕ} (φ : K →+* L) (M : Matrix (Fin a) (Fin b) (MonoidAlgebra K C)) :
    regularMatrix (M.map (mapRingHom C φ)) = (regularMatrix M).map φ := by
  ext i j
  simp [regularMatrix, coeff_mapRingHom]

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

omit [Fact p.Prime] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
theorem natCast_pow_eq_zero {O : Type u} [CommRing O] (π : R →+* O) {h : ℕ}
    (hπ : π ((p : R) ^ h) = 0) : (p : O) ^ h = 0 := by
  rw [← hπ, map_pow, map_natCast]

theorem generators_mk_eq_one {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : ℕ} {X : Type w} (b : FreeProPBasis p G X) (U : OpenNormalSubgroup G) :
    ∀ x ∉ (b.converges U).toFinset,
      (QuotientGroup.mk (b.generators x) : GroupQuotient U) = 1 := fun x hx => by
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hx
  exact (QuotientGroup.eq_one_iff _).mpr hx

omit [IsDomain R] in
theorem mapRingHom_quotientSeriesEval_eq_eval {O : Type u} [CommRing O] (π : R →+* O) {h : ℕ}
    (hπ : π ((p : R) ^ h) = 0) (U : OpenNormalSubgroup G) (f : Series R X) :
    mapRingHom (GroupQuotient U) π (quotientSeriesEval (IsLocalRing.maximalIdeal R) hp hG b U f) =
      (reductionFamily p (natCast_pow_eq_zero π hπ) (hG.isPGroup_quotient U)
        (fun x => (QuotientGroup.mk (b.generators x) : GroupQuotient U))
        (b.converges U).toFinset (generators_mk_eq_one b U)).eval (Series.map π f) := by
  rw [reductionFamily_eval_eq_partialSum _ _ _ _ _ _ _ le_rfl]
  set y := quotientFamily (IsLocalRing.maximalIdeal R) hp hG b U
  have h1 : mapRingHom (GroupQuotient U) π
      (quotientSeriesEval (IsLocalRing.maximalIdeal R) hp hG b U f) =
      mapRingHom (GroupQuotient U) π (y.partialSum (h * Nat.card (GroupQuotient U)) f) := by
    apply MonoidAlgebra.coeff_injective
    ext c
    simp only [coeff_mapRingHom]
    rw [← sub_eq_zero, ← map_sub, ← Finsupp.sub_apply, ← MonoidAlgebra.coeff_sub]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp
      (coeff_quotientSeriesEval_sub_partialSum_mem hp hG b U f le_rfl c)
    rw [← ht, map_mul, hπ, mul_zero]
  rw [h1]
  simp only [Series.NilpotentFamily.partialSum, Series.NilpotentFamily.term, map_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_list_prod, List.map_map]
  congr 1
  · simp [MonoidAlgebra.coe_algebraMap, Series.coeff_map]
  · congr 1
    refine List.map_congr_left fun x _ => ?_
    simp [y, quotientFamily, groupFamily, reductionFamily, map_sub, map_one]

theorem normalizedRank_le_of_mixed (hp0 : (p : R) ≠ 0) {a c : ℕ} (F : Mat (Series R X) a c)
    (U : OpenNormalSubgroup G) :
    normalizedRank ((F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)).map
      (toLocalization G R)) U ≤
      innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R)))) := by
  classical
  let _ := Fintype.ofFinite (GroupQuotient U)
  obtain ⟨O, _, _, _, _, ι, hι, hιp⟩ := exists_principalIdealRing_extension hp0
    fun hu => (IsLocalRing.mem_maximalIdeal _).mp hp hu
  let FO : Mat (Series O X) a c := F.map (Series.mapRingHom ι)
  let ιK : FractionRing R →+* FractionRing O := IsFractionRing.map hι
  have hFO : innerRank FO =
      innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R)))) := by
    rw [← Series.innerRank_map_eq (K := FractionRing O) FO,
      Series.innerRank_extension ιK (F.map (Series.mapRingHom (algebraMap R (FractionRing R))))]
    congr 1
    ext i j w
    simp [FO, ιK, Series.coeff_map, Series.mapRingHom_apply, IsFractionRing.map,
      IsLocalization.map_eq]
  set d := innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R))))
  obtain ⟨P, Q, hPQ⟩ : ∃ (P : Mat (Series O X) a d) (Q : Mat (Series O X) d c), FO = P * Q := by
    have hne : {r : ℕ | ∃ (P : Mat (Series O X) a r) (Q : Mat (Series O X) r c),
        FO = P * Q}.Nonempty := ⟨c, FO, 1, (Matrix.mul_one FO).symm⟩
    have := Nat.sInf_mem hne
    rw [← hFO]
    exact this
  let M : Matrix (Fin a × GroupQuotient U) (Fin c × GroupQuotient U) R :=
    regularMatrix ((F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)).map
      (quotientEvaluation R U))
  have hQM : quotientMatrix ((F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)).map
      (toLocalization G R)) U = M.map (algebraMap R (FractionRing R)) := by
    rw [← regularMatrix_map]
    change regularMatrix (((F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)).map
      (toLocalization G R)).map (fractionEvaluation R U)) = _
    congr 1
    ext i j
    simp only [Matrix.map_apply]
    rw [fractionEvaluation_toLocalization]
    rfl
  set s := d * Fintype.card (GroupQuotient U)
  have hrank : (M.map (algebraMap R (FractionRing R))).rank ≤ s := by
    by_contra hcon
    obtain ⟨r, c', hdet⟩ := exists_det_submatrix_ne_zero (M.map (algebraMap R (FractionRing R)))
      (k := s + 1) (Nat.succ_le_of_lt (not_le.mp hcon))
    have hμ : (M.submatrix r c').det ≠ 0 := fun h0 =>
      hdet (by rw [← RingHom.map_det_submatrix, h0, map_zero])
    have hmem : ∀ n : ℕ, ι (M.submatrix r c').det ∈ Ideal.span {ι (p : R)} ^ n := by
      intro n
      let π : R →+* O ⧸ Ideal.span {ι (p : R) ^ n} := (Ideal.Quotient.mk _).comp ι
      have hπ : π ((p : R) ^ n) = 0 := by
        simp only [π, RingHom.comp_apply, map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      let y := reductionFamily p (natCast_pow_eq_zero π hπ) (hG.isPGroup_quotient U)
        (fun x => (QuotientGroup.mk (b.generators x) : GroupQuotient U))
        (b.converges U).toFinset (generators_mk_eq_one b U)
      let Θ : Series O X →+* MonoidAlgebra (O ⧸ Ideal.span {ι (p : R) ^ n}) (GroupQuotient U) :=
        y.eval.comp (Series.mapRingHom (Ideal.Quotient.mk _))
      have hMπ : M.map π = regularMatrix (P.map Θ) * regularMatrix (Q.map Θ) := by
        rw [← regularMatrix_mul, ← Matrix.map_mul, ← hPQ, ← regularMatrix_map]
        congr 1
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.map_apply, FO]
        rw [quotientEvaluation_basisEvaluation, mapRingHom_quotientSeriesEval_eq_eval hp hG b π hπ]
        rfl
      have hz := det_submatrix_mul_eq_zero (regularMatrix (P.map Θ)) (regularMatrix (Q.map Θ))
        (k := s + 1) (by rw [Fintype.card_prod, Fintype.card_fin]; omega) r c'
      rw [← hMπ, ← RingHom.map_det_submatrix] at hz
      rw [Ideal.span_singleton_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hz
    have hne : Ideal.span {ι (p : R)} ≠ ⊤ :=
      Ideal.span_singleton_ne_top fun hu => (IsLocalRing.mem_maximalIdeal _).mp hιp hu
    have h0 := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {ι (p : R)}) hne
    have hbot : ι (M.submatrix r c').det ∈ (⊥ : Ideal O) := by
      rw [← h0]
      exact Submodule.mem_iInf _ |>.mpr hmem
    exact hμ (hι (by rw [map_zero]; exact (Submodule.mem_bot O).mp hbot))
  have hc : Fintype.card (GroupQuotient U) = U.toSubgroup.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hi : (0 : ℝ) < U.toSubgroup.index := by
    rw [← hc]
    exact_mod_cast Fintype.card_pos
  have hq : quotientRank ((F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)).map
      (toLocalization G R)) U ≤ d * U.toSubgroup.index := by
    change (quotientMatrix _ U).rank ≤ _
    rw [hQM, ← hc]
    exact hrank
  unfold normalizedRank
  rw [div_le_iff₀ hi]
  exact_mod_cast hq

theorem quotientRankBound_of_series {a c : ℕ} (A : Mat (completedGroupAlgebra G R) a c) :
    ∃ F : Mat (Series R X) a c,
      F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b) = A ∧
      QuotientRankBound (A.map (toLocalization G R))
        (innerRank (F.map (Series.mapRingHom (algebraMap R (FractionRing R))))) := by
  by_cases hp0 : (p : R) = 0
  · exact quotientRankBound_of_charP (IsLocalRing.maximalIdeal R) hp hG b hp0 A
  obtain ⟨F, hF⟩ := exists_series_matrix (IsLocalRing.maximalIdeal R) hp hG b A
  refine ⟨F, hF, fun U => ?_⟩
  rw [← hF]
  exact normalizedRank_le_of_mixed hp hG b hp0 F U

end B0183
