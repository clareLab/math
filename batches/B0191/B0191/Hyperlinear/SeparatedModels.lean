module

public import B0191.Hyperlinear.CornerLifts

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Statements

variable {G : Type} [Group G] {a : G} {M : CornerModel G a}

namespace CornerLift

variable (L : CornerLift M)

theorem signs (g : G) :
    Tendsto (fun i => ‖matrixVector ((L.unitary i g true).val -
      (L.unitary i g false).val)‖ ^ 2) (hyperfilter ℕ) (𝓝 0) := by
  refine Tendsto.congr (fun i => ?_) ((L.approx g false).sub (L.approx g true))
  rw [← cornerMatrix_sq (L.left i) (L.right i) (M.positive i)]
  dsimp only [embedded]
  rw [cornerMatrix_sub, sub_sub_sub_cancel_left]

theorem separation_bound (b : Bool) (i : ℕ) :
    1 / 10 ≤ 2 * cornerSq (M.p i) ((M.unitary i a).val * M.p i - L.embedded a b i) +
      2 * ‖matrixVector ((L.unitary i a b).val - 1)‖ ^ 2 := by
  rw [← cornerMatrix_sq (L.left i) (L.right i) (M.positive i), cornerMatrix_sub,
    cornerMatrix_one (L.right i)]
  refine (M.separated i).trans ?_
  unfold cornerSq
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (M.trace_pos i).le
  rw [sub_mul, one_mul]
  have ht := matrixVector_add_sq_le ((M.unitary i a).val * M.p i - L.embedded a b i)
    (L.embedded a b i - M.p i)
  rwa [sub_add_sub_cancel] at ht

theorem separation (b : Bool) :
    ∀ᶠ i in (hyperfilter ℕ : Filter ℕ),
      1 / 21 ≤ ‖matrixVector ((L.unitary i a b).val - 1)‖ ^ 2 := by
  have hh := L.approx a b
  unfold CornerModel.Vanishes at hh
  filter_upwards [hh.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))]
    with i hi
  change cornerSq (M.p i) ((M.unitary i a).val * M.p i - L.embedded a b i) < 1 / 1000 at hi
  linarith only [hi, L.separation_bound b i]

end CornerLift

theorem exists_separated_models [Countable G] (hT : B0062.Statements.HasPropertyT G)
    (hH : IsHyperlinear G) :
    ∃ (S : Finset G) (k : ℝ), Subgroup.closure (S : Set G) = ⊤ ∧ 0 < k ∧
      ∀ a : G, a ≠ 1 → ∃ (U : UnitaryModel G) (v : ∀ i, G → Bool → UnitaryMatrix (U.size i)),
        (∀ i g, v i g true = U.unitary i g) ∧
        (∀ g, Tendsto (fun i => ‖matrixVector ((v i g true).val - (v i g false).val)‖ ^ 2)
          (hyperfilter ℕ) (𝓝 0)) ∧
        (∀ i, HasScalarGap S (v i) k) ∧
        ∀ᶠ i in (hyperfilter ℕ : Filter ℕ),
          1 / 21 ≤ ‖matrixVector ((U.unitary i a).val - 1)‖ ^ 2 := by
  obtain ⟨S, k, hs, hk, h⟩ := exists_cornerModel hT hH
  refine ⟨S, k ^ 2, hs, sq_pos_of_pos hk, ?_⟩
  intro a ha
  obtain ⟨M, hm, hm'⟩ := h a ha
  obtain ⟨L⟩ := exists_cornerLift M
  refine ⟨L.model true, L.unitary, fun _ _ => rfl, L.signs, ?_, L.separation true⟩
  rw [← hm, ← hm']
  exact L.scalar_gap

end

end B0191
