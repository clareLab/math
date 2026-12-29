module

public import B0183.Series.RelationSpan
public import B0183.Series.ActionMatrix

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series.FiniteAction

open LinearMap Module

universe u w

variable {k : Type u} [Field k] {X : Type w} (P : FiniteAction k X)
  [Fintype X] {a c l : ℕ} (A : Mat (Series k X) a c)
  (u : Fin l → Fin a → Series k X)

omit [Fintype X] in
theorem relations_mono (Q : FiniteAction k X)
    (h : ∀ B : Mat (Series k X) a (c + 1), P.ratio B ≤ Q.ratio B)
    {ε δ : ℝ} (he : δ ≤ ε) : Q.relations A u δ ⊆ P.relations A u ε := by
  intro d hd
  refine ⟨hd.1, fun x => ?_⟩
  have hx := hd.2 x
  rw [augmentedRatio_eq] at hx ⊢
  exact (h _).trans (hx.trans (by linarith))

theorem exists_common_relation (hu : ∀ i, u i ∈ columns A) (hl : supRank A < l) :
    ∃ d ≠ (0 : Fin l → k), coeffVec (combination u d) [] = 0 ∧
      ∀ Q : FiniteAction k X, ∀ δ : ℝ, 0 < δ → d ∈ Submodule.span k (Q.relations A u δ) := by
  classical
  have hex : ∃ n : ℕ, ∃ (R : FiniteAction k X) (ε : ℝ), 0 < ε ∧
      finrank k (Submodule.span k (R.relations A u ε)) = n :=
    ⟨_, trivial k X, 1, one_pos, rfl⟩
  obtain ⟨R, ε, hε, hr⟩ := Nat.find_spec hex
  obtain ⟨d, hd, hn⟩ := R.exists_relation A u hu hl ε hε
  refine ⟨d, hn, hd.1, fun Q δ hδ => ?_⟩
  let T := R.tensor Q
  let η := min ε δ
  have h1 : T.relations A u η ⊆ R.relations A u ε :=
    R.relations_mono A u T (R.ratio_tensor_left Q) (min_le_left _ _)
  have h2 : T.relations A u η ⊆ Q.relations A u δ :=
    Q.relations_mono A u T (R.ratio_tensor_right Q) (min_le_right _ _)
  have he : Submodule.span k (T.relations A u η) = Submodule.span k (R.relations A u ε) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono h1) (by
      rw [hr]
      exact Nat.find_min' hex ⟨T, η, lt_min hε hδ, rfl⟩)
  apply Submodule.span_mono h2
  rw [he]
  exact Submodule.subset_span hd

theorem exists_exact_relation (hu : ∀ i, u i ∈ columns A) (hl : supRank A < l) :
    ∃ d ≠ (0 : Fin l → k), combination u d ∈ rightQuotientSpace (columns A) := by
  obtain ⟨d, hn, hc, hd⟩ := exists_common_relation A u hu hl
  refine ⟨d, hn, hc, fun x R => ?_⟩
  let y := derivative u x d
  change R.augmentedRatio A y ≤ supRank A
  by_contra! h
  let ε := (R.augmentedRatio A y - supRank A) / (2 * l + 1)
  have hp : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨Q, hQ⟩ := exists_ratio_gt A (sub_lt_self _ hp)
  let T := R.tensor Q
  have ht : supRank A - ε < T.ratio A := hQ.trans_le (R.ratio_tensor_right Q A)
  have hb : T.augmentedRatio A y ≤ supRank A + l * (2 * ε) :=
    T.augmentedRatio_span A u ε hp ht d (hd T ε hp) x
  have ha : R.augmentedRatio A y ≤ T.augmentedRatio A y := by
    rw [augmentedRatio_eq, augmentedRatio_eq]
    exact R.ratio_tensor_left Q _
  have he : ε * (2 * l + 1) = R.augmentedRatio A y - supRank A :=
    div_mul_cancel₀ _ (by positivity)
  linarith

theorem innerRank_le_supRank : (innerRank A : ℝ) ≤ supRank A := by
  by_contra! h
  have hp : 0 < innerRank A := by exact_mod_cast (supRank_nonneg A).trans_lt h
  obtain ⟨m, v, hm, hv, hi⟩ := exists_independent_columns A (columns A) (columns_mul A)
    (mem_columns A) hp
  obtain ⟨d, hd, he⟩ := exists_exact_relation A v hv (h.trans_le (by exact_mod_cast hm))
  exact hd (hi d he)

theorem exists_rank_approximation (ε : ℝ) (hε : 0 < ε) :
    ∃ (m n : ℕ) (ψ : Series k X →+* Mat k m m),
      (∀ s, ψ (C s) = s • 1) ∧
      (∀ f, (∀ w : List X, w.length < n → f.coeff w = 0) → ψ f = 0) ∧
      ((innerRank A : ℝ) - ε) * m < (matrixEvaluation ψ A).rank := by
  obtain ⟨R, hr⟩ := exists_ratio_gt A ((sub_lt_self _ hε).trans_le (innerRank_le_supRank A))
  exact ⟨R.dim, R.length, R.matrix, R.matrix_C, R.matrix_vanish,
    ((lt_div_iff₀ R.dim_pos_real).mp hr).trans_le (Nat.cast_le.mpr (R.rank_le_matrix A))⟩

end B0183.Series.FiniteAction
