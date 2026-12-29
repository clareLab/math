module

public import B0183.ProP.PrincipalRankLimit
public import B0183.ProP.FiniteMatrixBound
public import B0183.ProP.RankOneApproximation
public import B0183.Series.FullSubmatrix
public import B0176.Series.PrincipalSeries

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open Filter IsLocalRing Series

universe u v w

def FiniteMatrixApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R], (p : R) ∈ maximalIdeal R →
    ∀ (X : Type w) [Fintype X] (n : ℕ), 2 ≤ n →
      ∀ F : Mat (Series R X) n n, innerRank F = n →
      ∀ ε : ℝ, 0 < ε → (IsField R ∨ ε = 1) →
        ∃ (m q : ℕ) (ψ : Series R X →+* Mat R m m) (l : ℕ) (i j : Fin q → Fin n × Fin m),
          (∀ s, ψ (C s) = s • 1) ∧
          (∀ f, (∀ w : List X, w.length < l → f.coeff w = 0) → ψ f = 0) ∧
          ((n : ℝ) - ε) * m < q ∧ ((matrixEvaluation ψ F).submatrix i j).det ≠ 0

variable (h : FiniteMatrixApproximation.{u, w}) {p : ℕ} [Fact p.Prime]
  {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R)
  {X : Type w} {n : ℕ}

include h hp in
theorem exists_matrix_minor (hn : 2 ≤ n) (F : Mat (Series R X) n n) (hr : innerRank F = n)
    (ε : ℝ) (hε : 0 < ε) (he : IsField R ∨ ε = 1) :
    ∃ (m q : ℕ) (ψ : Series R X →+* Mat R m m) (l : ℕ) (J : Finset X)
      (i j : Fin q → Fin n × Fin m), (∀ s, ψ (C s) = s • 1) ∧
        (∀ f, (∀ w : List X, w.length < l → (∀ x ∈ w, x ∈ J) → f.coeff w = 0) → ψ f = 0) ∧
        ((n : ℝ) - ε) * m < q ∧ ((matrixEvaluation ψ F).submatrix i j).det ≠ 0 := by
  classical
  obtain ⟨J, hJ⟩ := finiteSubalphabetRank (F.map (map (algebraMap R (FractionRing R))))
  have hr' : innerRank (F.map (restrictRingHom J)) = n :=
    (innerRank_map_eq (K := FractionRing R) (F.map (restrictRingHom J))).symm.trans
      (hJ.trans ((innerRank_map_eq (K := FractionRing R) F).trans hr))
  obtain ⟨m, q, ψ, l, i, j, hψ, hl, hq, hd⟩ := h p R hp J n hn _ hr' ε hε he
  refine ⟨m, q, ψ.comp (restrictRingHom J), l, J, i, j, fun s => ?_, fun f hf => ?_, hq, hd⟩
  · have hc : restrictRingHom J (C s : Series R X) = C s := by
      refine Series.ext fun w => ?_
      change (C s : Series R X).coeff (w.map Subtype.val) = _
      simp [coeff_C]
    rw [RingHom.comp_apply, hc, hψ]
  · refine hl _ fun w hw => hf (w.map Subtype.val) (by simpa using hw) ?_
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

include h in
theorem eventually_normalizedRank_of_full_specialization {k : Type u} [Field k] [CharP k p]
    (φ : R →+* k) (hn : 2 ≤ n) (F : Mat (Series R X) n n)
    (hr : innerRank (F.map (mapRingHom φ)) = n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)),
      (n : ℝ) - ε ≤ normalizedRank (seriesMatrix hp hG b F) U := by
  have : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  have hk : (p : k) ∈ maximalIdeal k := by rw [CharP.cast_eq_zero k p]; exact zero_mem _
  obtain ⟨m, q, ψ, l, J, i, j, hψ, hl, hq, hd⟩ :=
    exists_matrix_minor h hk hn _ hr ε hε (Or.inl (Field.toIsField k))
  filter_upwards [eventually_normalizedRank_of_minor hp hG b φ F ψ hψ l J hl i j hd] with U hU
  have ht := hq.trans_le hU
  exact (lt_of_mul_lt_mul_right ht (Nat.cast_nonneg _)).le

include h in
theorem eventually_normalizedRank_full (hn : 2 ≤ n) (F : Mat (Series R X) n n)
    (hr : innerRank F = n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)),
      (n : ℝ) - ε ≤ normalizedRank (seriesMatrix hp hG b F) U := by
  by_cases hz : (p : R) = 0
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hz
    exact eventually_normalizedRank_of_full_specialization h hp hG b
      (algebraMap R (FractionRing R)) hn F ((innerRank_map_eq F).trans hr) ε hε
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue R), residue_eq_zero_iff]
    exact hp)
  obtain ⟨m, q, ψ, _, _, i, j, hψ, _, hq, hd⟩ :=
    exists_matrix_minor h hp hn F hr 1 one_pos (Or.inr rfl)
  have hc : (n - 1) * m < q := by
    have hn' : 1 ≤ n := by omega
    exact_mod_cast hq
  obtain ⟨d, B, hB, hcomp⟩ := exists_residue_comparison hp hG b hz F (by omega) ψ hψ i j hc hd
  filter_upwards [eventually_normalizedRank_of_full_specialization h hp hG b (residue R)
    (by omega) B hB ε hε] with U hU
  rw [Nat.cast_add] at hU
  linarith [hcomp U]

end B0183

namespace B0183

open Filter IsLocalRing Series

universe u v w

theorem principalQuotientLimit_of_approximation (h : FiniteMatrixApproximation.{u, w}) :
    PrincipalQuotientLimit.{u, v, w} := by
  intro p _ R _ _ _ _ _ hp G _ _ _ _ _ hG X b a c F
  refine tendsto_order.mpr ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hε := half_pos (sub_pos.mpr hs)
    obtain ⟨i, j, hr⟩ := exists_full_submatrix F rfl
    suffices ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)),
        (innerRank F : ℝ) - ((innerRank F : ℝ) - s) / 2 ≤
          normalizedRank (seriesMatrix hp hG b (F.submatrix i j)) U by
      filter_upwards [this] with n hn
      have hle := normalizedRank_submatrix_le (seriesMatrix hp hG b F) i j n
      exact lt_of_lt_of_le (by linarith : s < (innerRank F : ℝ) - ((innerRank F : ℝ) - s) / 2)
        (hn.trans hle)
    generalize innerRank F = r at i j hr hε ⊢
    rcases r with _ | r
    · exact Eventually.of_forall fun _ => (sub_nonpos.mpr (by simpa using hε.le)).trans
        (by unfold normalizedRank; positivity)
    rcases r with _ | r
    · let f := F (i 0) (j 0)
      have he : F.submatrix i j = Matrix.of fun (_ _ : Fin 1) => f := by
        refine Matrix.ext fun x y => ?_
        rw [show x = 0 by omega, show y = 0 by omega]
        rfl
      have hf : f ≠ 0 := by
        intro hz
        have h0 : innerRank (F.submatrix i j) ≤ 0 := innerRank_le_of_eq_mul (r := 0) 0 0
          (by rw [he, hz, Matrix.zero_mul]; rfl)
        omega
      rw [he]
      norm_num only [Nat.cast_zero, Nat.cast_succ, zero_add] at hε ⊢
      exact eventually_normalizedRank_scalar hp hG b hf _ hε
    exact eventually_normalizedRank_full h hp hG b (by omega) _ hr _ hε
  · refine Eventually.of_forall fun n => lt_of_le_of_lt ?_ hs
    rw [← innerRank_map_eq (K := FractionRing R) F]
    by_cases hz : (p : R) = 0
    · exact normalizedRank_le_of_charP _ hp hG b hz F _
    · exact normalizedRank_le_of_mixed hp hG b hz F _

theorem principalRankLimit_of_finiteMatrixApproximation (h : FiniteMatrixApproximation.{u, w}) :
    PrincipalRankLimit.{u, v, w} := by
  intro p _ R _ _ _ _ _ hp G _ _ _ _ _ hG X _ b a c F ch
  exact Filter.Tendsto.comp
    (principalQuotientLimit_of_approximation h p R hp G hG X b F) ch.tendsto_atBot

theorem freeRankLimit_of_finiteMatrixApproximation (h : FiniteMatrixApproximation.{u, w}) :
    Statements.FreeRankLimit.{u, v, w} :=
  freeRankLimit_of_principalRankLimit (principalRankLimit_of_finiteMatrixApproximation h)

end B0183
