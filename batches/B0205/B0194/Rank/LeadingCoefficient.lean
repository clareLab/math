module

public import B0194.Rank.GradedRows
public import B0194.Rank.RegularTwist

@[expose] public noncomputable section

namespace B0194

open Module MonoidAlgebra
open scoped Classical

variable {G E Q : Type*} [Group G] [DivisionRing E] [Group Q]
  {m n : ℕ} (a : G → Mat E m n) (T : Finset G) (q : G →* Q)

def groupMatrix : Mat (MonoidAlgebra E G) m n :=
  fun i j => ∑ g ∈ T, single g (a g i j)

omit [Group G] in
theorem groupMatrix_support (i j) : (groupMatrix a T i j).coeff.support ⊆ T := by
  intro g hg
  by_contra ht
  apply Finsupp.mem_support_iff.mp hg
  simp [groupMatrix, coeff_sum, Finsupp.finsetSum_apply, coeff_single,
    Finsupp.single_apply, ht]

theorem finiteImageMatrix_groupMatrix (i j x y) :
    finiteImageMatrix q (groupMatrix a T) (i, x) (j, y) =
      ∑ g ∈ T, if (q g)⁻¹ * x = y then a g i j else 0 := by
  change (mapDomainRingHom E q (∑ g ∈ T, single g (a g i j))).coeff (x * y⁻¹) = _
  rw [map_sum, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [mapDomainRingHom_apply, mapDomain_single, coeff_single, Finsupp.single_apply,
    eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, eq_comm (a := x)]

variable [Fintype Q] (f : G → ℤ) (d : ℤ)
  (hd : ∀ g ∈ T, f g ≤ d) (S : Finset Q) (b c : Q → ℤ)
  (hb : ∀ g ∈ T, ∀ x ∈ S, c ((q g)⁻¹ * x) = b x + f g)

include hb hd in
theorem finrank_leading_coefficient_le :
    finrank E (rowsOn (finiteImageMatrix q (groupMatrix a (T.filter fun g => f g = d))) S) ≤
      finrank E (rowsOn (finiteImageMatrix q (groupMatrix a T)) S) := by
  refine finrank_rowsOn_le_of_leading_rows _ _ _ (fun x => b x + d) c ?_ ?_
  · intro i j x y hx hy
    rw [finiteImageMatrix_groupMatrix]
    refine Finset.sum_eq_zero fun g hg => ite_eq_right ?_
    rintro rfl
    exact (not_le_of_gt hy) ((hb g hg x hx).le.trans (add_le_add_right (hd g hg) _))
  · intro i j x y hx
    rw [finiteImageMatrix_groupMatrix, finiteImageMatrix_groupMatrix, Finset.sum_filter]
    split_ifs with h
    · refine Finset.sum_congr rfl fun g hg => ?_
      by_cases hg' : (q g)⁻¹ * x = y
      · have he := hb g hg x hx
        rw [hg', ← h] at he
        rw [ite_eq_left (add_left_cancel he.symm)]
      · simp [hg']
    · refine Finset.sum_eq_zero fun g hg => ?_
      split_ifs with h₁ h₂
      · exact (h (by rw [← h₂, hb g hg x hx, h₁])).elim
      all_goals rfl

include hb hd in
theorem regularRank_leading_coefficient_le {U : Finset Q}
    (hu : ∀ g ∈ T, ∀ x ∈ S, (q g)⁻¹ * x ∈ U) (hn : S.Nonempty)
    {δ : ℝ} (hδ : (U.card : ℝ) ≤ (1 + δ) * S.card) :
    regularRank ((groupMatrix a (T.filter fun g => f g = d)).map (mapDomain q)) ≤
      (1 + δ) * regularRank ((groupMatrix a T).map (mapDomain q)) := by
  have hr (V : Finset G) (hV : V ⊆ T) :=
    regularRank_restricted q (groupMatrix a V) (S := S) (U := U)
      (fun i j g hg => hu g (hV (groupMatrix_support a V i j hg)))
  have he := finrank_leading_coefficient_le a T q f d hd S b c hb
  refine window_comparison (by exact_mod_cast hn.card_pos) hδ (regularRank_nonneg _)
    (hr _ (Finset.filter_subset _ _)).1 ?_
  exact le_trans (by exact_mod_cast he) (hr T (Finset.Subset.refl _)).2

end B0194
