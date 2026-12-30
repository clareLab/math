module

public import B0191.Hyperlinear.SeparatedCorner
public import B0191.Hyperlinear.KazhdanGenerators

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology SoficGroups Statements

variable {G : Type} [Group G] {d : ℕ}

def cornerSq (p X : ComplexMatrix d) : ℝ := ‖matrixVector X‖ ^ 2 / normalizedTrace p

def matrixDefect (V : G → UnitaryMatrix d) (g h : G) : ComplexMatrix d :=
  (V (g * h)).val - (V g).val * (V h).val

structure CornerModel (G : Type) [Group G] (a : G) where
  size : ℕ → ℕ
  unitary : ∀ n, G → UnitaryMatrix (size n)
  p : ∀ n, ComplexMatrix (size n)
  generators : Finset G
  gap : ℝ
  positive : ∀ n, 0 < size n
  identity : ∀ n, unitary n 1 = 1
  hermitian : ∀ n, star (p n) = p n
  idempotent : ∀ n, p n * p n = p n
  trace_pos : ∀ n, 0 < normalizedTrace (p n)
  generating : Subgroup.closure (generators : Set G) = ⊤
  gap_pos : 0 < gap
  expansion : ∀ n, HasCornerExpansion generators (unitary n) (p n) gap
  separated : ∀ n, 1 / 10 ≤ cornerSq (p n) (((unitary n a).val - 1) * p n)
  energy : Tendsto (fun n => commutatorEnergy generators (unitary n) (p n) /
    normalizedTrace (p n)) (hyperfilter ℕ) (𝓝 0)
  defect : ∀ g h : G, Tendsto (fun n =>
    cornerSq (p n) (matrixDefect (unitary n) g h * p n) +
    cornerSq (p n) (p n * matrixDefect (unitary n) g h)) (hyperfilter ℕ) (𝓝 0)

theorem modelError_pair {F : Finset G} {g h : G} (hg : g ∈ F) (hh : h ∈ F)
    (V : G → UnitaryMatrix d) (p : ComplexMatrix d) :
    ‖matrixVector (matrixDefect V g h * p)‖ ^ 2 + ‖matrixVector (p * matrixDefect V g h)‖ ^ 2 ≤
      modelError F V p := by
  unfold modelError matrixDefect
  refine le_trans ?_ (Finset.single_le_sum (f := fun g => ∑ h ∈ F,
    (‖matrixVector (((V (g * h)).val - (V g).val * (V h).val) * p)‖ ^ 2 +
      ‖matrixVector (p * ((V (g * h)).val - (V g).val * (V h).val))‖ ^ 2))
    (fun _ _ => by positivity) hg)
  exact Finset.single_le_sum (f := fun h => ‖matrixVector (matrixDefect V g h * p)‖ ^ 2 +
    ‖matrixVector (p * matrixDefect V g h)‖ ^ 2) (fun _ _ => by positivity) hh

theorem exists_cornerModel_for_pair [Countable G] (hH : IsHyperlinear G)
    (S : Finset G) (hs : 1 ∈ S) (Q : KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S) :
    ∀ a : G, a ≠ 1 → ∃ M : CornerModel G a, M.generators = S ∧
      M.gap = Q.kazhdanConstant ^ 2 / (4 * S.card) / 4096 := by
  classical
  obtain ⟨U, hU⟩ := exists_unitary_model hH
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hs⟩
  have ht := Q.positive
  intro a ha
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let F (i : ℕ) := (Finset.range i).image e
  have hF (g : G) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), g ∈ F i := by
    obtain ⟨j, rfl⟩ := he g
    filter_upwards [(eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop] with i hi
    exact Finset.mem_image_of_mem e (Finset.mem_range.mpr hi)
  choose n p hp hp' hgap hpos hsep hb using fun i =>
    hU.exists_separated_corner ha hs Q hq (F i) (show (0 : ℝ) < 1 / 2 ^ i by positivity)
  have hl : Tendsto (fun i : ℕ => 1 / (2 : ℝ) ^ i) (hyperfilter ℕ) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mono_left
      Nat.hyperfilter_le_atTop
  refine ⟨⟨fun i => U.size (n i), fun i => U.unitary (n i), p, S, _,
    fun i => U.positive _, fun i => U.identity _, hp, hp', hpos,
    ?_, ?_, hgap, ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact top_unique ((closure_kazhdanPair Q).symm.le.trans (Subgroup.closure_mono hq))
  · positivity
  · intro i
    rw [cornerSq, le_div_iff₀ (hpos i)]
    linarith only [hsep i]
  · refine squeeze_zero' (Eventually.of_forall fun i =>
      div_nonneg (commutatorEnergy_nonneg _ _ _) (hpos i).le) ?_ hl
    exact Eventually.of_forall fun i => (div_le_iff₀ (hpos i)).mpr
      ((le_add_of_nonneg_right (modelError_nonneg _ _ _)).trans (hb i))
  · intro g k
    unfold cornerSq
    refine squeeze_zero' (Eventually.of_forall fun i => add_nonneg
      (div_nonneg (sq_nonneg _) (hpos i).le) (div_nonneg (sq_nonneg _) (hpos i).le)) ?_ hl
    filter_upwards [hF g, hF k] with i hg hk
    rw [← add_div, div_le_iff₀ (hpos i)]
    exact (modelError_pair hg hk _ _).trans ((le_add_of_nonneg_left
      (commutatorEnergy_nonneg _ _ _)).trans (hb i))

theorem exists_cornerModel [Countable G] (hT : B0062.Statements.HasPropertyT G)
    (hH : IsHyperlinear G) :
    ∃ (S : Finset G) (k : ℝ), Subgroup.closure (S : Set G) = ⊤ ∧ 0 < k ∧
      ∀ a : G, a ≠ 1 → ∃ M : CornerModel G a, M.generators = S ∧ M.gap = k := by
  classical
  obtain ⟨Q⟩ := B0062.kazhdanPair_of_hasPropertyT hT
  let S := insert (1 : G) Q.generators
  have hs : 1 ∈ S := Finset.mem_insert_self _ _
  have hq : Q.generators ⊆ S := Finset.subset_insert _ _
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hs⟩
  have ht := Q.positive
  refine ⟨S, Q.kazhdanConstant ^ 2 / (4 * S.card) / 4096,
    top_unique ((closure_kazhdanPair Q).symm.le.trans (Subgroup.closure_mono hq)),
    by positivity, ?_⟩
  exact exists_cornerModel_for_pair hH S hs Q hq

end

end B0191
