module

public import B0098.Classification.Necessity
public import B0031.Analytic.PhragmenLindelof
public import B0031.Bounds
public import B0036.Embed

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

theorem smul_one_sub_posSemidef_of_le : LoewnerTransitivity := by
  intro ι _ _ M N l hNM hlN
  have h := hlN.add hNM
  rwa [sub_add_sub_cancel] at h

theorem lamMax_submatrix_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (e : ι' ≃ ι) (M : Matrix ι ι ℂ) : lamMax (M.submatrix e e) = lamMax M := by
  by_cases hM : M.IsHermitian
  · have hM' : (M.submatrix e e).IsHermitian := hM.submatrix e
    rcases isEmpty_or_nonempty ι with hι | hι
    · have : IsEmpty ι' := e.isEmpty
      rw [lamMax_of_isEmpty, lamMax_of_isEmpty]
    · have : Nonempty ι' := e.nonempty
      refine le_antisymm ((lamMax_le_iff hM' _).mpr ?_) ((lamMax_le_iff hM _).mpr ?_)
      · have h := ((lamMax_le_iff hM (lamMax M)).mp le_rfl).submatrix e
        rwa [smul_one_sub_submatrix_of_injective e.injective] at h
      · have h := ((lamMax_le_iff hM' (lamMax (M.submatrix e e))).mp le_rfl).submatrix e.symm
        rwa [smul_one_sub_submatrix_of_injective e.symm.injective, submatrix_submatrix,
          Equiv.self_comp_symm,
          submatrix_id_id] at h
  · have hM' : ¬ (M.submatrix e e).IsHermitian := fun h => hM (by
      have h2 := h.submatrix e.symm
      rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h2)
    unfold lamMax
    rw [dite_eq_right hM, dite_eq_right hM']

theorem reindex_invariance : ReindexInvariance := by
  intro ι ι' _ _ _ _ e M
  refine ⟨posSemidef_submatrix_equiv e, trace_submatrix_equiv e M, submatrix_one_equiv e,
    lamMax_submatrix_equiv e M, ?_⟩
  rw [submatrix_mul_equiv, trace_submatrix_equiv]

theorem laminar_of_card_le_two {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (h : Fintype.card Λ ≤ 2) (F : Finset (Finset Λ)) : Laminar F := by
  intro S _ T _
  by_contra hST
  obtain ⟨a, haS, haT⟩ := Finset.not_disjoint_iff.mp fun h => hST (Or.inr (Or.inr h))
  obtain ⟨b, hbS, hbT⟩ := Finset.not_subset.mp fun h => hST (Or.inl h)
  obtain ⟨c, hcT, hcS⟩ := Finset.not_subset.mp fun h => hST (Or.inr (Or.inl h))
  have h3 : 2 < (Finset.univ : Finset Λ).card := Finset.two_lt_card.mpr
    ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, c, Finset.mem_univ _,
      fun e => hbT (e ▸ haT), fun e => hcS (e ▸ haS), fun e => hcS (e ▸ hbS)⟩
  rw [Finset.card_univ] at h3
  omega

theorem allSubsets_smoothing_card : AllSubsetsSmoothingCard := by
  intro Λ _ _
  refine ⟨fun h => laminar_of_card_le_two h _, fun h hsm => ?_⟩
  have hlam := laminar_of_simultaneousSmoothing hsm
  have h3 : 2 < (Finset.univ : Finset Λ).card := by rw [Finset.card_univ]; omega
  obtain ⟨a, -, b, -, c, -, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
  have hmem : ∀ x y : Λ, ({x, y} : Finset Λ) ∈
      (Finset.univ : Finset (Finset Λ)).filter Finset.Nonempty := fun x y =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_nonempty _ _⟩
  rcases hlam _ (hmem a b) _ (hmem a c) with h1 | h1 | h1
  · have hb := h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with hb | hb
    · exact hab hb.symm
    · exact hbc hb
  · have hc := h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hc | hc
    · exact hac hc.symm
    · exact hbc hc.symm
  · exact Finset.disjoint_left.mp h1 (Finset.mem_insert_self a _) (Finset.mem_insert_self a _)

theorem crossingPoints_distinct : CrossingPointsDistinct := by
  intro κ _ _ a b c d S T haS haT hbS hbT hcT hcS hdS hdT
  have h : B0036.Distinct a b c d := ⟨fun e => hbT (e ▸ haT), fun e => hcS (e ▸ haS),
    fun e => hdS (e ▸ haS), fun e => hcS (e ▸ hbS), fun e => hdS (e ▸ hbS),
    fun e => hdT (e ▸ hcT)⟩
  refine ⟨h, fun w w' hw => ?_⟩
  obtain ⟨w1, w2, w3, w4⟩ := w
  obtain ⟨w1', w2', w3', w4'⟩ := w'
  have ea := congrFun hw a
  have eb := congrFun hw b
  have ec := congrFun hw c
  have ed := congrFun hw d
  simp [B0036.place, h.ab.symm, h.ac.symm, h.ad.symm, h.bc.symm, h.bd.symm, h.cd.symm]
    at ea eb ec ed
  rw [ea, eb, ec, ed]

theorem purity_le_of_le_smul_one : PurityLeOfLeSmulOne := by
  intro n σ hσ hσ1 e he hle
  rcases he with rfl | rfl
  · simp only [pairMarginal, B0031.marginal_cutAB] at hle ⊢
    have hP := B0031.margOf_posSemidef (B0031.cutEquiv B0031.eAB n) hσ
    have h := B0031.purity_le hP _ hle
    rw [B0031.trace_margOf] at h
    nlinarith [mul_le_mul_of_nonneg_left hσ1 (Real.exp_pos (-(n * B0031.Statements.rate))).le]
  · simp only [pairMarginal, B0031.marginal_cutAC] at hle ⊢
    have hP := B0031.margOf_posSemidef (B0031.cutEquiv B0031.eAC n) hσ
    have h := B0031.purity_le hP _ hle
    rw [B0031.trace_margOf] at h
    nlinarith [mul_le_mul_of_nonneg_left hσ1 (Real.exp_pos (-(n * B0031.Statements.rate))).le]

end B0098
