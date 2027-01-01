module

public import B0199.Statements.Main
public import B0199.Pieces.Generating
public import B0199.Theorems.Curves

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

abbrev partSelmer (A : CyclicRealization p F L)
    (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    (i : Fin D.length) (χ : PChar p F L) :=
  selmerP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) χ

def DualSelmerP (A : CyclicRealization p F L) : Prop :=
  ∀ (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    (i j : Fin D.length), (∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) →
    ∀ χ : PChar p F L, FiniteDimensional ℚ_[p] (partSelmer A D i χ) ∧
      FiniteDimensional ℚ_[p] (partSelmer A D j χ) ∧
      Module.finrank ℚ_[p] (partSelmer A D i χ) = Module.finrank ℚ_[p] (partSelmer A D j χ)

variable {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))

def GoodBlock (i : Fin D.length) (s : Finset (Fin D.length)) : Prop :=
  (s = {i} ∧ SelfDualPart D i) ∨ ∃ j, j ≠ i ∧ s = {i, j} ∧ ¬ SelfDualPart D i ∧
    ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0

theorem exists_goodBlock (hP : PolarisationP A) (i : Fin D.length) : ∃ s, GoodBlock D i s := by
  by_cases h : SelfDualPart D i
  · exact ⟨{i}, Or.inl ⟨rfl, h⟩⟩
  · obtain ⟨j, hj, hxy⟩ := exists_dual_part D hP i h
    exact ⟨{i, j}, Or.inr ⟨j, hj, rfl, h, hxy⟩⟩

theorem mem_blockPiece {s : Finset (Fin D.length)} {a : Fin D.length} (ha : a ∈ s)
    {x : SpaceP p (2 * A.dimension * (p - 1))} (hx : x ∈ D.part a) :
    x ∈ (blockPiece D s).part :=
  ⟨x, blockProj_of_mem D s ha hx⟩

theorem goodBlock_form {i : Fin D.length} {s : Finset (Fin D.length)} (h : GoodBlock D i s) :
    ∃ f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))),
      IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f ∧
      ∃ x ∈ (blockPiece D s).part, ∃ y ∈ (blockPiece D s).part, weilD p A.weil x (f y) ≠ 0 := by
  rcases h with ⟨rfl, f, hf, x, hx, y, hy, hne⟩ | ⟨j, -, rfl, -, x, hx, y, hy, hne⟩
  · exact ⟨f, hf, x, mem_blockPiece D (Finset.mem_singleton_self i) hx, y,
      mem_blockPiece D (Finset.mem_singleton_self i) hy, hne⟩
  · exact ⟨1, ⟨fun _ _ => rfl, fun _ => rfl⟩, x,
      mem_blockPiece D (Finset.mem_insert_self i {j}) hx, y,
      mem_blockPiece D (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hy, hne⟩

theorem goodBlock_cross {i : Fin D.length} {s : Finset (Fin D.length)} (h : GoodBlock D i s) :
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      ∀ E : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))),
      IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) E →
      ∀ x ∈ D.part b, D.proj a (E x) = 0 := by
  intro a ha b hb hab E hE x hx
  rcases h with ⟨rfl, -⟩ | ⟨j, hji, rfl, hns, x₀, hx₀, y₀, hy₀, h₀⟩
  · rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact proj_apply_eq_zero_of_not_selfDual' D hns hy₀ h₀ hx₀ E hE x hx
    · exact proj_apply_eq_zero_of_not_selfDual D hns hy₀ h₀ hx₀ E hE x hx
    · exact absurd rfl hab

set_option maxHeartbeats 1600000 in
theorem selmer_part_ne_bot (i : Fin D.length) (χ : PChar p F L)
    (u : cocyclesP p (twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1))
    (hu : Submodule.Quotient.mk u ∈ A.selmerTwist χ)
    (hnc : ¬ ∃ x, ∀ g, D.proj i (u.1 g) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g x - x) :
    partSelmer A D i χ ≠ ⊥ := by
  have hint := twistP_intertwine p (fun g x => partRetraction_rep A D i g x)
    (partRetraction_op A D i) χ.1
  let w := cocycleMapP p _ _ (partRetraction A D i) hint u
  have hw := mem_selmerP_of_map p (partRetraction_rep A D i) (partRetraction_op A D i)
    (localMap_partRetraction A D i) u w (fun _ => rfl) hu
  intro hbot
  have hw' : Submodule.Quotient.mk w ∈ partSelmer A D i χ := hw
  rw [hbot, Submodule.mem_bot, mk_eq_zero_iffP] at hw'
  obtain ⟨y, hy⟩ := hw'
  apply hnc
  refine ⟨partInclusion A D i y, fun g => ?_⟩
  have := congrArg (partInclusion A D i) (hy g)
  rw [map_sub, twistP_intertwine p (fun g y => partInclusion_rep A D i g y)
    (partInclusion_op A D i) χ.1 g y] at this
  rw [← partInclusion_retraction]
  exact this

set_option maxHeartbeats 1600000 in
theorem goodBlock_generating (hDS : DualSelmerP A) (hEq : EquivarianceP A) (hF : FaltingsP A)
    (hKE : TwistKummerEndP A) {i : Fin D.length} {s : Finset (Fin D.length)}
    (h : GoodBlock D i s) (χ : PChar p F L)
    (u : cocyclesP p (twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1))
    (hu : Submodule.Quotient.mk u ∈ A.selmerTwist χ)
    (hnc : ¬ ∃ x, ∀ g, D.proj i (u.1 g) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g x - x) :
    IsGeneratingP p L (pieceRep A (blockPiece D s)) (pieceOp A (blockPiece D s)) A.badPrimes
      (pieceConditions A (blockPiece D s)) χ := by
  have hcross := goodBlock_cross D h
  rcases h with ⟨rfl, -⟩ | ⟨j, hji, rfl, hns, x₀, hx₀, y₀, hy₀, h₀⟩
  · refine isGenerating_of_block D {i} _ (fun _ => rfl) hcross χ u hu fun a ha => ?_
    rw [Finset.mem_singleton] at ha
    rw [ha]
    exact hnc
  by_cases hj : ∃ x, ∀ g, D.proj j (u.1 g) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g x - x
  · obtain ⟨x₁, hx₁⟩ := hj
    have hSi := selmer_part_ne_bot D i χ u hu hnc
    obtain ⟨hfi, hfj, hrank⟩ := hDS D i j ⟨x₀, hx₀, y₀, hy₀, h₀⟩ χ
    have hSj : partSelmer A D j χ ≠ ⊥ := by
      intro hbot
      apply hSi
      have h1 : Module.finrank ℚ_[p] (partSelmer A D j χ) = 0 := by
        rw [hbot, finrank_bot]
      rw [h1] at hrank
      exact Submodule.finrank_eq_zero.mp hrank
    obtain ⟨t, ht, htj, htnc⟩ := exists_cocycle_of_selmer_part D hEq hF hKE j χ hSj
    have hu' : Submodule.Quotient.mk (u + t) ∈ A.selmerTwist χ := by
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ hu ht
    refine isGenerating_of_block D {i, j} _ (fun _ => rfl) hcross χ (u + t) hu' fun a ha => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha <;> rw [ha]
    · rintro ⟨x, hx⟩
      apply hnc
      refine ⟨x, fun g => ?_⟩
      have := hx g
      change D.proj i (u.1 g + t.1 g) = _ at this
      rwa [map_add, D.proj_other i j (Ne.symm hji) _ (htj g), add_zero] at this
    · rintro ⟨x, hx⟩
      apply htnc
      refine ⟨x - x₁, fun g => ?_⟩
      have := hx g
      change D.proj j (u.1 g + t.1 g) = _ at this
      rw [map_add, hx₁ g] at this
      rw [eq_sub_of_add_eq' this, map_sub]
      abel
  · refine isGenerating_of_block D {i, j} _ (fun _ => rfl) hcross χ u hu fun a ha => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha <;> rw [ha]
    · exact hnc
    · exact hj

variable [IsAlgClosure F L]

theorem selmerSparse_of_dualSelmer (hG : Statements.GeneratingClassesOdd)
    {𝒜 : CyclicRealizationClass} (hE : SelmerHypotheses 𝒜)
    (hp2 : p ≠ 2) {A : CyclicRealization p F L} (hA : A ∈ 𝒜 p F L) (hDS : DualSelmerP A) :
    SelmerSparse A := by
  obtain ⟨D⟩ := nonempty_decomposition _
    (isSemisimpleUnder_tensorD A.rep (hE.faltings p F L A hA).1)
  have hP := hE.polarisation p F L A hA
  choose s hs using exists_goodBlock D hP
  have hcore := fun i => piece_coreConclusion (blockPiece D (s i)) hG hE hp2 hA
    (goodBlock_form D (hs i))
  let Gen : Fin D.length → ℝ → Set (PChar p F L) := fun i H =>
    {χ | χ ∈ charSample p L A.badPrimes H ∧ IsGeneratingP p L (pieceRep A (blockPiece D (s i)))
      (pieceOp A (blockPiece D (s i))) A.badPrimes (pieceConditions A (blockPiece D (s i))) χ}
  have hfinG : ∀ i H, (Gen i H).Finite := fun i H => ((hcore i).2.1 H).subset fun χ h => h.1
  have hsub : ∀ H, {χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥} ⊆
      ⋃ i, Gen i H := by
    intro H χ hχ
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ.2
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hnz : ∃ i, ¬ ∃ x, ∀ g, D.proj i (u.1 g) =
        twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g x - x := by
      by_contra h
      push Not at h
      exact hc0 (mk_eq_zero_of_sum p Finset.univ D.proj (fun x => D.sum x) u
        (fun i _ => h i))
    obtain ⟨i, hi⟩ := hnz
    exact Set.mem_iUnion.mpr ⟨i, hχ.1, goodBlock_generating D hDS (hE.equivariance p F L A hA)
      (hE.faltings p F L A hA) (hE.twistKummerEnd p F L A hA) (hs i) χ u hc hi⟩
  have hfin : ∀ H, {χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.Finite :=
    fun H => (Set.finite_iUnion fun i => hfinG i H).subset (hsub H)
  refine ⟨hfin, ?_⟩
  have hGen : ∀ i, Tendsto (fun H => ((Gen i H).ncard : ℝ) / scale p F L H) atTop (𝓝 0) := by
    intro i
    have h := (hcore i).2.2.1 0
    simp only [pow_zero] at h
    refine h.congr fun H => ?_
    rw [finsum_mem_indicator ((hcore i).2.1 H)]
  have hsum : Tendsto (fun H => ∑ i, ((Gen i H).ncard : ℝ) / scale p F L H) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => hGen i
  refine squeeze_zero' ((eventually_gt_atTop 1).mono fun H hH =>
    div_nonneg (Nat.cast_nonneg _) (scale_pos H hH).le) ?_ hsum
  filter_upwards [eventually_gt_atTop 1] with H hH
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (scale_pos H hH).le
  calc ({χ | χ ∈ charSample p L A.badPrimes H ∧ A.selmerTwist χ ≠ ⊥}.ncard : ℝ)
      ≤ ((⋃ i, Gen i H).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard (hsub H) (Set.finite_iUnion fun i => hfinG i H)
    _ ≤ ∑ i, ((Gen i H).ncard : ℝ) := by
        exact_mod_cast Set.ncard_iUnion_le_of_fintype _

theorem rationalSelmerVanishing_of_dualSelmer (hG : Statements.GeneratingClassesOdd)
    {𝒜 : CyclicRealizationClass} (hE : SelmerHypotheses 𝒜)
    (hp2 : p ≠ 2) {A : CyclicRealization p F L} (hA : A ∈ 𝒜 p F L) (hDS : DualSelmerP A) :
    (∀ U, PositiveLowerDensityP p L (charSample p L A.badPrimes) U →
      Tendsto (massIn p L (charSample p L A.badPrimes) U fun χ => A.selmerTwist χ = ⊥)
        atTop (𝓝 1)) ∧
    ∀ U, PositiveLowerDensityP p L (discSample p L) U →
      Tendsto (massIn p L (discSample p L) U fun χ => A.selmerTwist χ = ⊥) atTop (𝓝 1) :=
  rationalSelmerVanishing_of_sparse hE (selmerSparse_of_dualSelmer hG hE hp2 hA hDS)

theorem curveStability_of_dualSelmer (hG : Statements.GeneratingClassesOdd)
    {𝒜 : CyclicRealizationClass} {𝒞 : CurveRealizationClass}
    (hE : StabilityHypotheses 𝒜 𝒞)
    (hp2 : p ≠ 2) {k l : ℕ} {A : Fin k → CyclicRealization p F L}
    {X : Fin l → CurveRealization p F L} (hA : ∀ i, A i ∈ 𝒜 p F L)
    (hDS : ∀ i, DualSelmerP (A i)) (hX : ∀ j, X j ∈ 𝒞 p F L)
    (hDX : ∀ j, DualSelmerP (X j).jacobian) :
    Tendsto (fieldMass p F L fun B => (∀ i, (A i).pointsOver B = (A i).pointsOver ⊥ ∧
      (A i).corank B = (A i).corank ⊥) ∧
      ∀ j, {x : (X j).Pts | ∀ g ∈ B.fixingSubgroup, g • x = x} = {x | ∀ g : Gal(L/F), g • x = x})
      atTop (𝓝 1) :=
  curveStability_of_sparse hE hA
    (fun i => selmerSparse_of_dualSelmer hG hE.toSelmerHypotheses hp2 (hA i) (hDS i))
    hX fun j => selmerSparse_of_dualSelmer hG hE.toSelmerHypotheses hp2
      (hE.abelJacobi p F L (X j) (hX j)).1 (hDX j)

end B0199.Cyclic
