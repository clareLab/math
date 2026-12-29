module

public import B0188.ProP.AugmentationRelation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {R : Type u} [Field R]
  {f : G →* Multiplicative ℤ_[p]} {t : Multiplicative ℤ_[p] →* G} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b) (hf : Continuous (t.comp f))
  (V : OpenNormalSubgroup G)

open Filter

set_option maxHeartbeats 800000 in
include D hf in
theorem exists_column_relation [CharP R p] (ht : Continuous t)
    {a c l : ℕ} (M : Mat (completedGroupAlgebra G R) a c)
    {r : ℝ} (hr : 0 ≤ r) (hl : r < l) (hu : ∀ U, integralRank M U ≤ r)
    (ha : ∀ η : ℝ, 0 < η → ∃ U, r - η ≤ integralRank M U)
    (y : Fin l → Fin a → completedGroupAlgebra G R) (hy : ∀ j, y j ∈ rankColumns M r) :
    ∃ d : Fin l → R, d ≠ 0 ∧ ∑ j, d j • y j ∈ closedAugmentationSpan (rankColumns M r) := by
  classical
  let I := Finset X × (OpenNormalSubgroup G)ᵒᵈ × ℕ
  let N := adjoinColumns M y
  let z := groupElement R (t (Multiplicative.ofAdd 1)) - 1
  let ε := fun i : I => 1 / ((i.2.2 : ℝ) + 1)
  have he (i : I) : 0 < ε i := by unfold ε; positivity
  have hn : ∀ U, integralRank N U ≤ r := fun U => rank_adjoinColumns_le M U hu hG ha y hy
  have hn' : ∀ η : ℝ, 0 < η → ∃ U, r - η ≤ integralRank N U := by
    intro η hη
    obtain ⟨U, hU⟩ := ha η hη
    exact ⟨U, hU.trans (integralRank_adjoinColumns_le M U y)⟩
  choose k w hw h₀ h₁ using fun i : I =>
    D.exists_polynomial_relation hf (OrderDual.ofDual i.2.1) ht N (lastCoordinates R c l)
      i.1 hr hl hn hn' (ε i) (he i)
  let v := fun (i : I) j => ∑ u, N j u * sectionPolynomial (lastCoordinates R c l) z (w i) u
  let _ : Nonempty (OpenNormalSubgroup G) :=
    ⟨⟨⟨⊤, isOpen_univ⟩, inferInstanceAs (⊤ : Subgroup G).Normal⟩⟩
  refine exists_augmentation_relation M D (F := (atTop : Filter I)) hu ha y
    (fun i => w i 0) v hw (fun i => polynomialCombination_sub_mem M y hy _ (w i)) ?_ ?_
  · intro U j
    refine (eventually_ge_atTop (α := I) (∅, OrderDual.toDual U, 0)).mono fun i hi => ?_
    have hle : OrderDual.ofDual i.2.1 ≤ U := hi.2.1
    rw [← quotientEvaluation_compatible R hle]
    exact (congrArg (quotientAlgebraMap R hle) (h₀ i j)).trans (map_zero _)
  · intro x U δ hδ
    obtain ⟨n, hnδ⟩ := exists_nat_one_div_lt hδ
    refine (eventually_ge_atTop (α := I) ({x}, OrderDual.toDual U, n)).mono fun i hi => ?_
    have hle : OrderDual.ofDual i.2.1 ≤ U := hi.2.1
    have hx : x ∈ i.1 := hi.1 (Finset.mem_singleton_self x)
    have hε : ε i ≤ δ := by
      exact (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hi.2.2) (1 : ℝ))).trans hnδ.le
    let a' := fun j => D.deriv x (v i j)
    have hsub : integralRank (adjoinColumn M a') U ≤ integralRank (adjoinColumn N a') U := by
      rw [integralRank_image, integralRank_image, columnImage_adjoinColumn,
        columnImage_adjoinColumn, columnImage_adjoinColumns]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (Submodule.finrank_mono (sup_le_sup_right le_sup_left _))) (Nat.cast_nonneg _)
    exact hsub.trans ((normalizedRank_antitone hG _ hle).trans
      ((h₁ i x hx).trans (add_le_add le_rfl hε)))

end FoxDerivatives

end B0188
