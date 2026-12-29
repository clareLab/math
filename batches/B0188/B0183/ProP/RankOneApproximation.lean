module

public import B0183.ProP.PrincipalExtension
public import B0183.ProP.ShiftRepresentation

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Filter Series IsLocalRing

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R] {a c : ℕ}

theorem normalizedRank_entry_le (A : Mat (LocalizedGroupAlgebra G R) a c)
    (i : Fin a) (j : Fin c) (U : OpenNormalSubgroup G) :
    normalizedRank (Matrix.of fun (_ _ : Fin 1) => A i j) U ≤ normalizedRank A U := by
  classical
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  unfold normalizedRank
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  exact (quotientMatrix A U).rank_submatrix_le
    (fun t : Fin 1 × GroupQuotient U => (i, t.2)) (fun t : Fin 1 × GroupQuotient U => (j, t.2))

variable [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

theorem eventually_normalizedRank_scalar [IsPrincipalIdealRing R] {f : Series R X}
    (hf : f ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), 1 - ε ≤ normalizedRank
      (((Matrix.of fun (_ _ : Fin 1) => f).map (basisEvaluation (maximalIdeal R) hp hG b)).map
        (toLocalization G R)) U := by
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue R), residue_eq_zero_iff]
    exact hp)
  obtain ⟨s, g, hs, rfl, hg⟩ := exists_primitive_series hf
  let e := basisEvaluation (maximalIdeal R) hp hG b
  let A := Matrix.of fun (_ _ : Fin 1) => g
  have he : e (C s) = algebraMap R (completedGroupAlgebra G R) s := by
    apply Subtype.ext
    funext U
    exact quotientSeriesEval_C _ hp hG b U s
  have hm : ((Matrix.of fun (_ _ : Fin 1) => C s * g).map e).map (toLocalization G R) =
      s • ((A.map e).map (toLocalization G R)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, A]
    rw [map_mul, he, ← Algebra.smul_def, map_smul]
  rw [hm]
  filter_upwards [eventually_normalizedRank_ge_one hp hG b (residue R) A
    (i := 0) (j := 0) hg ε hε] with U hU
  rwa [normalizedRank_smul hs]

variable [IsNoetherianRing R]

include hG b hp in
theorem eventually_normalizedRank_of_ne_zero {A : Mat (LocalizedGroupAlgebra G R) a c}
    (hA : A ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), 1 - ε ≤ normalizedRank A U := by
  obtain ⟨s, hs, B, hB⟩ := exists_smul_matrix_eq A
  obtain ⟨F, hF⟩ := exists_series_matrix _ hp hG b B
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext h)
  have hn : F i j ≠ 0 := by
    intro hz
    have hc : algebraMap R (FractionRing R) s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs)
    rw [← hF] at hB
    have he := congrFun (congrFun hB i) j
    rw [Matrix.smul_apply, ← algebraMap_smul (FractionRing R) s, Matrix.map_apply,
      Matrix.map_apply, hz, map_zero, map_zero] at he
    exact (smul_ne_zero hc hij) he
  obtain ⟨O, _, _, _, _, _, ι, hι, hO⟩ := exists_complete_principal_extension_of_natCast hp
  have hn' : mapRingHom ι (F i j) ≠ 0 := by
    intro hz
    refine hn (Series.ext fun w => hι ?_)
    rw [coeff_zero, map_zero]
    exact congrArg (fun u => u.coeff w) hz
  filter_upwards [eventually_normalizedRank_scalar hO hG b hn' ε hε] with U hU
  rw [← normalizedRank_smul hs, hB, ← hF, ← normalizedRank_map_series hp hO hG b ι hι F]
  refine le_trans ?_ (normalizedRank_entry_le _ i j U)
  have he : (((Matrix.of fun (_ _ : Fin 1) => mapRingHom ι (F i j)).map
      (basisEvaluation (maximalIdeal O) hO hG b)).map (toLocalization G O)) =
      Matrix.of fun (_ _ : Fin 1) => toLocalization G O
        (basisEvaluation (maximalIdeal O) hO hG b (mapRingHom ι (F i j))) := by
    refine Matrix.ext fun _ _ => ?_
    simp only [Matrix.map_apply, Matrix.of_apply]
  rw [he] at hU
  simp only [Matrix.map_apply]
  exact hU

theorem rankOneApproximation : Statements.RankOneApproximation := by
  intro p _ R _ _ _ _ _ _ G _ _ _ _ _ hG X b a c A hr
  refine ⟨tendsto_order.mpr ⟨fun s hs => ?_, fun s hs =>
    Eventually.of_forall fun n => (normalizedRank_le_innerRank A _).trans_lt hs⟩,
    normalizedRank_le_innerRank A⟩
  by_cases ha : A = 0
  · have h0 : innerRank A ≤ 0 := innerRank_le_of_eq_mul (r := 0) 0 0 (by rw [ha, Matrix.zero_mul])
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero] at hs
    exact Eventually.of_forall fun _ => hs.trans_le (by unfold normalizedRank; positivity)
  have hs' : s < 1 := hs.trans_le (by exact_mod_cast hr)
  have hp : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero _ p]
  filter_upwards [eventually_normalizedRank_of_ne_zero hp hG b ha _
    (half_pos (sub_pos.mpr hs'))] with n hn
  linarith

end B0183
