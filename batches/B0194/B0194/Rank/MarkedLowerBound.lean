module

public import B0194.Rank.MarkedColumn

@[expose] public noncomputable section

namespace B0194

open Filter Topology Matrix
open scoped InnerProductSpace InnerProduct Classical

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def projectionForm (v y : E) : ℝ := 2 * RCLike.re ⟪v, y⟫_ℂ - ‖y‖ ^ 2

theorem projectionForm_le (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v y : E)
    (hy : y ∈ K) : projectionForm v y ≤ ‖K.starProjection v‖ ^ 2 := by
  have he : ⟪K.starProjection v, y⟫_ℂ = ⟪v, y⟫_ℂ := by
    rw [K.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hy]
  have h := sq_nonneg ‖K.starProjection v - y‖
  rw [norm_sub_sq (𝕜 := ℂ), he] at h
  unfold projectionForm
  linarith

theorem exists_lt_projectionForm (K : Submodule ℂ E) [K.topologicalClosure.HasOrthogonalProjection]
    (v : E) {r : ℝ} (hr : r < ‖K.topologicalClosure.starProjection v‖ ^ 2) :
    ∃ y ∈ K, r < projectionForm v y := by
  by_contra! h
  have hc : Continuous (projectionForm v) := by
    unfold projectionForm
    fun_prop
  have he : K.topologicalClosure.starProjection v ∈ closure (K : Set E) := by
    rw [← Submodule.topologicalClosure_coe]
    exact K.topologicalClosure.starProjection_apply_mem _
  have hx : closure (K : Set E) ⊆ {y | projectionForm v y ≤ r} :=
    closure_minimal (fun y hy => h y hy) (isClosed_le hc continuous_const)
  have hy : projectionForm v (K.topologicalClosure.starProjection v) ≤ r := hx he
  rw [projectionForm, re_inner_starProjection_right] at hy
  linarith

end Projection

variable {F G I : Type*} [Group F] [Group G] {Q : I → Type*} [∀ i, Group (Q i)]
  {l : Filter I} {q : F →* G} {p : ∀ i, F →* Q i}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

def markedRankTerm (q : F →* G) (A : Matrix ι κ (MonoidAlgebra ℂ F)) (j : ι) : ℝ :=
  ‖(convolveCLM (A.map (MonoidAlgebra.mapDomain q))).range.topologicalClosure.starProjection
    (lp.single 2 (j, (1 : G)) (1 : ℂ))‖ ^ 2

theorem exists_markedColumn_lt (hq : Function.Surjective q) (A : Matrix ι κ (MonoidAlgebra ℂ F))
    (j : ι) {r : ℝ} (hr : r < markedRankTerm q A j) :
    ∃ x : κ → MonoidAlgebra ℂ F, r < projectionForm (lp.single 2 (j, (1 : G)) 1)
      (markedColumn q (A *ᵥ x)) := by
  let T := convolveCLM (A.map (MonoidAlgebra.mapDomain q))
  let v : L2 (ι × G) := lp.single 2 (j, (1 : G)) 1
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_projectionForm T.range v hr
  by_contra! h
  have hc : Continuous (fun z => projectionForm v (T z)) := by
    unfold projectionForm
    fun_prop
  have hs : Set.range (markedColumn (ι := κ) q) ⊆ {z | projectionForm v (T z) ≤ r} := by
    rintro _ ⟨y, rfl⟩
    change projectionForm v (T (markedColumn q y)) ≤ r
    rw [show T (markedColumn q y) = _ from convolveCLM_markedColumn (q := q) A y]
    exact h y
  exact not_lt_of_ge (closure_minimal hs (isClosed_le hc continuous_const)
    (markedColumn_dense hq x)) hx

theorem MarkedConvergence.projectionForm_eq (h : MarkedConvergence q p l) (j : ι)
    (y : ι → MonoidAlgebra ℂ F) :
    ∀ᶠ i in l, projectionForm (lp.single 2 (j, (1 : Q i)) 1) (markedColumn (p i) y) =
      projectionForm (lp.single 2 (j, (1 : G)) 1) (markedColumn q y) := by
  filter_upwards [h.inner y y, h.inner (Pi.single j (MonoidAlgebra.single (1 : F) 1)) y]
    with i hi hj
  rw [markedColumn_single, markedColumn_single, map_one, map_one] at hj
  have he := congrArg (RCLike.re (K := ℂ)) hi
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at he
  rw [projectionForm, projectionForm, hj, he]

theorem MarkedConvergence.term_lt (h : MarkedConvergence q p l) (hq : Function.Surjective q)
    (A : Matrix ι κ (MonoidAlgebra ℂ F)) (j : ι) {r : ℝ} (hr : r < markedRankTerm q A j) :
    ∀ᶠ i in l, r < markedRankTerm (p i) A j := by
  obtain ⟨x, hx⟩ := exists_markedColumn_lt hq A j hr
  filter_upwards [h.projectionForm_eq j (A *ᵥ x)] with i hi
  rw [← hi, ← convolveCLM_markedColumn] at hx
  exact hx.trans_le (projectionForm_le _ _ _ (Submodule.le_topologicalClosure _ ⟨_, rfl⟩))

theorem vnRank_eq_sum_markedRankTerm (A : Matrix ι κ (MonoidAlgebra ℂ F)) :
    vnRank (A.map (MonoidAlgebra.mapDomain q)) = ∑ j, markedRankTerm q A j := by
  rw [vnRank_eq_vnDim, opRange_eq_range]
  rfl

theorem MarkedConvergence.rank_lower_bound (h : MarkedConvergence q p l)
    (hq : Function.Surjective q) (A : Matrix ι κ (MonoidAlgebra ℂ F)) {r : ℝ}
    (hr : r < vnRank (A.map (MonoidAlgebra.mapDomain q))) :
    ∀ᶠ i in l, r < vnRank (A.map (MonoidAlgebra.mapDomain (p i))) := by
  rw [vnRank_eq_sum_markedRankTerm] at hr
  let ε := ((∑ j, markedRankTerm q A j) - r) / (Fintype.card ι + 1)
  have hp : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  have he : 0 < ε := div_pos (sub_pos.mpr hr) hp
  have hh : ∀ᶠ i in l, ∀ j, markedRankTerm q A j - ε < markedRankTerm (p i) A j :=
    eventually_all.mpr fun j => h.term_lt hq A j (sub_lt_self _ he)
  filter_upwards [hh] with i hi
  rw [vnRank_eq_sum_markedRankTerm]
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun j _ => (hi j).le)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e : ε * (Fintype.card ι + 1) = (∑ j, markedRankTerm q A j) - r :=
    div_mul_cancel₀ _ hp.ne'
  linarith

end B0194
