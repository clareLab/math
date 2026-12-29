module

public import B0183.ProP.RankComparison
public import B0183.ProP.SeriesRankBound
public import B0183.Series.PrimitiveSeries
public import B0183.Series.PowerSeriesMinor

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Filter Series IsLocalRing

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [IsDomain R]
  [IsPrincipalIdealRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  [CharP (ResidueField R) p]
  (hp : (p : R) ∈ maximalIdeal R) (hG : IsProPGroup p G) (b : FreeProPBasis p G Unit)

def localizedBasisEvaluation : Series R Unit →+* LocalizedGroupAlgebra G R :=
  (toLocalization G R).toRingHom.comp (basisEvaluation (maximalIdeal R) hp hG b)

theorem eventually_normalizedRank_diagonal (r : ℕ) {g : Series R Unit}
    (hg : Series.map (residue R) g ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), (r : ℝ) - ε ≤ normalizedRank
      ((Matrix.diagonal (fun _ : Fin r => g)).map (localizedBasisEvaluation hp hG b)) U := by
  let k := ResidueField R
  let ψ := RingHom.id (Series k Unit)
  let A := Matrix.diagonal (fun _ : Fin r => g)
  obtain ⟨d, u, hu⟩ := exists_mul_eq_monomial hg
  have he : (1 : Mat (Series k Unit) r r) * ((A.map (mapRingHom (residue R))).map ψ) *
      Matrix.diagonal (fun _ : Fin r => u) = Matrix.diagonal (fun _ => monomial k d) := by
    rw [Matrix.one_mul]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      unfold A
      rw [Matrix.diagonal_apply_eq, ite_eq_left rfl]
      exact hu
    · simp [A, hij]
  exact eventually_normalizedRank_ge_of_factorization hp hG b (residue R) ψ (fun _ => rfl)
    (fun l => ⟨l, Finset.univ, fun f hf w hw => hf w hw (fun _ _ => Finset.mem_univ _)⟩)
    A d _ _ he ε hε

omit [IsDomain R] [IsPrincipalIdealRing R] [CharP (ResidueField R) p] in
theorem localizedBasisEvaluation_C_mul (s : R) (g : Series R Unit) :
    localizedBasisEvaluation hp hG b (C s * g) = s • localizedBasisEvaluation hp hG b g := by
  have he : basisEvaluation (maximalIdeal R) hp hG b (C s) =
      algebraMap R (completedGroupAlgebra G R) s := by
    apply Subtype.ext
    funext U
    exact quotientSeriesEval_C _ hp hG b U s
  change toLocalization G R (basisEvaluation _ hp hG b (C s * g)) =
    s • toLocalization G R (basisEvaluation _ hp hG b g)
  rw [map_mul, he, ← Algebra.smul_def, map_smul]

theorem eventually_normalizedRank_procyclic {a c : ℕ} (F : Mat (Series R Unit) a c)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), (innerRank F : ℝ) - ε ≤
      normalizedRank (F.map (localizedBasisEvaluation hp hG b)) U := by
  let e := localizedBasisEvaluation hp hG b
  obtain ⟨f, P, Q, hf, he⟩ := exists_mul_eq_diagonal_powerSeries F
  obtain ⟨s, g, hs, hsg, hg⟩ := exists_primitive_series hf
  let A := Matrix.diagonal (fun _ : Fin (innerRank F) => g)
  have hA : P.map e * F.map e * Q.map e = s • A.map e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, he, hsg]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst j
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, A]
      exact localizedBasisEvaluation_C_mul hp hG b s g
    · simp [A, hij]
  filter_upwards [eventually_normalizedRank_diagonal hp hG b (innerRank F) hg ε hε] with U hU
  have hl := normalizedRank_mul_le (P.map e) (F.map e) (Q.map e) U
  rw [hA, normalizedRank_smul hs] at hl
  exact hU.trans hl

theorem procyclicApproximation : Statements.ProcyclicApproximation := by
  intro p _ R _ _ _ _ _ _ G _ _ _ _ _ hG b a c A
  have hp : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero _ p]
  obtain ⟨d, hd, M, hM⟩ := exists_smul_matrix_eq A
  obtain ⟨F, hF⟩ := exists_series_matrix _ hp hG b M
  have he : d • A = F.map (localizedBasisEvaluation hp hG b) := by
    rw [hM, ← hF]
    rfl
  have hr := innerRank_le_of_smul_eq_map _ hd he
  refine ⟨fun ch => tendsto_order.mpr ⟨fun s hs => ?_, fun s hs =>
    Eventually.of_forall fun n => (normalizedRank_le_innerRank A _).trans_lt hs⟩,
    normalizedRank_le_innerRank A⟩
  have hε := half_pos (sub_pos.mpr hs)
  filter_upwards [ch.tendsto_atBot.eventually
    (eventually_normalizedRank_procyclic hp hG b F _ hε)] with n hn
  rw [← he, normalizedRank_smul hd] at hn
  have hr' : (innerRank A : ℝ) ≤ innerRank F := by exact_mod_cast hr
  linarith

end B0183
