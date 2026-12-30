module

public import B0191.Hyperlinear.CornerTests

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology SoficGroups

variable {G : Type} [Group G] {d : ℕ} {S : Finset G} {V : G → UnitaryMatrix d}
  {k δ B ε : ℝ} {a : G}

theorem HasExpandingCorners.exists_separated_corner (h : HasExpandingCorners S V k δ B)
    (F : Finset G) (hε : 0 < ε) (hδ : δ ≤ ε / 80)
    (ha : 19 / 10 + δ < ‖matrixVector ((V a).val - 1)‖ ^ 2)
    (hu : B * modelError F V 1 ≤ ε / 80) :
    ∃ p : ComplexMatrix d, star p = p ∧ p * p = p ∧ HasCornerExpansion S V p k ∧
      0 < normalizedTrace p ∧ normalizedTrace p / 10 ≤
        ‖matrixVector (((V a).val - 1) * p)‖ ^ 2 ∧
      commutatorEnergy S V p + modelError F V p ≤ ε * normalizedTrace p := by
  obtain ⟨m, e, he, ht, hg, hm, hl⟩ := h
  let X := (V a).val - 1
  let z (i : Fin m) := ‖matrixVector (X * e i)‖ ^ 2
  let w (i : Fin m) := normalizedTrace (e i)
  have hw (i) := normalizedTrace_nonneg (projection_posSemidef (he i).1 (he i).2.1)
  have hz (i) : z i ≤ 4 * w i := by
    have hh := normalizedTrace_mul_upper (unitary_difference_bound (V a))
      (projection_posSemidef (he i).1 (he i).2.1)
    rw [normalizedTrace_mul_projection (he i).1 (he i).2.1] at hh
    exact hh
  have hz' : 19 / 10 < ∑ i, z i := by
    have hh := ha.trans_le (hl X (unitary_difference_bound _))
    exact lt_of_add_lt_add_right hh
  let b (i : Fin m) := commutatorEnergy S V (e i) + modelError F V (e i)
  have hb (i) : 0 ≤ b i := add_nonneg (commutatorEnergy_nonneg _ _ _) (modelError_nonneg _ _ _)
  have hb' : (∑ i, b i) ≤ ε / 40 := by
    have hh := modelError_sum e (fun i => (he i).1) hm F V
    unfold b
    rw [Finset.sum_add_distrib]
    linarith only [hh, hu, hg, hδ]
  obtain ⟨i, hi, hi', hi''⟩ := exists_large_corner w z b hw hb hz ht hz' hε hb'
  exact ⟨e i, (he i).1, (he i).2.1, (he i).2.2, hi, hi', hi''⟩

theorem UnitaryModel.TraceZero.exists_separated_corner {U : UnitaryModel G}
    (h : U.TraceZero) (ha : a ≠ 1) (hs : 1 ∈ S) (Q : KazhdanPair.{0,0} G)
    (hq : Q.generators ⊆ S) (F : Finset G) (hε : 0 < ε) :
    let k := Q.kazhdanConstant ^ 2 / (4 * S.card) / 4096
    ∃ (n : ℕ) (p : ComplexMatrix (U.size n)), star p = p ∧ p * p = p ∧
      HasCornerExpansion S (U.unitary n) p k ∧ 0 < normalizedTrace p ∧
      normalizedTrace p / 10 ≤ ‖matrixVector (((U.unitary n a).val - 1) * p)‖ ^ 2 ∧
      commutatorEnergy S (U.unitary n) p + modelError F (U.unitary n) p ≤
        ε * normalizedTrace p := by
  let δ := min (ε / 80) (1 / 20)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨B, _, hB⟩ := U.eventually_expanding_corners S hs Q hq hδ
  have hsmall : δ ≤ 1 / 20 := min_le_right _ _
  have hl := (h.separation ha).eventually
    (lt_mem_nhds (show 19 / 10 + δ < 2 by linarith))
  have hu := (U.tendsto_modelError F).const_mul B
  rw [mul_zero] at hu
  obtain ⟨n, hn, hn', hn''⟩ := (hB.and
    (hl.and (hu.eventually (gt_mem_nhds (show 0 < ε / 80 by positivity))))).exists
  exact ⟨n, hn.exists_separated_corner F hε (min_le_left _ _) hn' (le_of_lt hn'')⟩

end

end B0191
