module

public import B0199.Statements.Main
public import B0199.Theorems.DualSelmer
public import B0199.Theorems.Moments

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))

theorem goodBlock_mem {i : Fin D.length} {s : Finset (Fin D.length)} (h : GoodBlock D i s) :
    i ∈ s := by
  rcases h with ⟨rfl, -⟩ | ⟨j, -, rfl, -⟩
  · exact Finset.mem_singleton_self i
  · exact Finset.mem_insert_self i {j}

set_option maxHeartbeats 1600000 in
theorem goodBlock_generating_of_mem (hDS : DualSelmerP A) (hEq : EquivarianceP A)
    (hF : FaltingsP A) (hKE : TwistKummerEndP A) {i : Fin D.length} {s : Finset (Fin D.length)}
    (h : GoodBlock D i s) (χ : PChar p F L)
    (u : cocyclesP p (twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1))
    (hu : Submodule.Quotient.mk u ∈ A.selmerTwist χ) {a : Fin D.length} (ha : a ∈ s)
    (hnc : ¬ ∃ x, ∀ g, D.proj a (u.1 g) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g x - x) :
    IsGeneratingP p L (pieceRep A (blockPiece D s)) (pieceOp A (blockPiece D s)) A.badPrimes
      (pieceConditions A (blockPiece D s)) χ := by
  by_cases hi : ∃ x, ∀ g, D.proj i (u.1 g) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g x - x
  swap
  · exact goodBlock_generating D hDS hEq hF hKE h χ u hu hi
  have hcross := goodBlock_cross D h
  rcases h with ⟨rfl, -⟩ | ⟨j, hji, rfl, hns, x₀, hx₀, y₀, hy₀, h₀⟩
  · rw [Finset.mem_singleton] at ha
    rw [ha] at hnc
    exact absurd hi hnc
  rw [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with ha | ha
  · rw [ha] at hnc
    exact absurd hi hnc
  rw [ha] at hnc
  obtain ⟨x₁, hx₁⟩ := hi
  have hSj := selmer_part_ne_bot D j χ u hu hnc
  obtain ⟨hfi, hfj, hrank⟩ := hDS D i j ⟨x₀, hx₀, y₀, hy₀, h₀⟩ χ
  have hSi : partSelmer A D i χ ≠ ⊥ := by
    intro hbot
    apply hSj
    have h1 : Module.finrank ℚ_[p] (partSelmer A D i χ) = 0 := by
      rw [hbot, finrank_bot]
    rw [h1] at hrank
    exact Submodule.finrank_eq_zero.mp hrank.symm
  obtain ⟨t, ht, hti, htnc⟩ := exists_cocycle_of_selmer_part D hEq hF hKE i χ hSi
  have hu' : Submodule.Quotient.mk (u + t) ∈ A.selmerTwist χ := by
    rw [Submodule.Quotient.mk_add]
    exact Submodule.add_mem _ hu ht
  refine isGenerating_of_block D {i, j} _ (fun _ => rfl) hcross χ (u + t) hu' fun b hb => ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with hb | hb <;> rw [hb]
  · rintro ⟨x, hx⟩
    apply htnc
    refine ⟨x - x₁, fun g => ?_⟩
    have := hx g
    change D.proj i (u.1 g + t.1 g) = _ at this
    rw [map_add, hx₁ g] at this
    rw [eq_sub_of_add_eq' this, map_sub]
    abel
  · rintro ⟨x, hx⟩
    apply hnc
    refine ⟨x, fun g => ?_⟩
    have := hx g
    change D.proj j (u.1 g + t.1 g) = _ at this
    rwa [map_add, D.proj_other j i hji _ (hti g), add_zero] at this

set_option maxHeartbeats 1600000 in
theorem isGenerating_of_blockRank_pos (hDS : DualSelmerP A) (hEq : EquivarianceP A)
    (hF : FaltingsP A) (hKE : TwistKummerEndP A) {i : Fin D.length} {s : Finset (Fin D.length)}
    (h : GoodBlock D i s) (χ : PChar p F L)
    (hpos : 0 < selmerRankP p L (pieceRep A (blockPiece D s)) (pieceOp A (blockPiece D s))
      A.badPrimes (pieceConditions A (blockPiece D s)) χ) :
    IsGeneratingP p L (pieceRep A (blockPiece D s)) (pieceOp A (blockPiece D s)) A.badPrimes
      (pieceConditions A (blockPiece D s)) χ := by
  set Q := blockPiece D s with hQ
  have hne : selmerP p L (pieceRep A Q) (pieceOp A Q) A.badPrimes (pieceConditions A Q) χ ≠ ⊥ := by
    intro hb
    have h0 : selmerRankP p L (pieceRep A Q) (pieceOp A Q) A.badPrimes (pieceConditions A Q) χ =
        0 := by
      unfold selmerRankP
      rw [hb, finrank_bot]
    omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hint := twistP_intertwine p (fun g y => pieceInclusion_rep A Q g y)
    (pieceInclusion_op A Q) χ.1
  let u := cocycleMapP p _ _ (pieceInclusion A Q) hint w
  have hloc : LocalMapP p (pieceRep A Q) (pieceOp A Q) (tensorD p A.rep)
      (zetaOp p (2 * A.dimension)) (pieceInclusion A Q) (pieceConditions A Q) A.twistKummer := by
    intro v ψ u₀ w₀ hw₀ hu₀
    obtain ⟨k, hk, hku⟩ := hu₀
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ k
    have hPQ : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (blockProj D s) :=
      ⟨fun g x => blockProj_commute D s (some g) x, fun x => blockProj_commute D s none x⟩
    have hz' := localMap_of_equivariant hEq hF hKE (blockProj D s) hPQ v ψ z
      (cocycleMapP p _ _ (blockProj D s) (localTwistP_intertwine hPQ v ψ) z) (fun _ => rfl) hk
    have hincl : ∀ d y, pieceInclusion A Q
        (localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ d y) =
        localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d
          (pieceInclusion A Q y) := pieceInclusion_twist A Q v ψ
    have h1 := congrArg (h1MapP p _ _ (pieceInclusion A Q) hincl) hku
    simp only [h1MapP_mk] at h1
    have hw' : (Submodule.Quotient.mk w₀ : H1P p
        (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ)) =
        Submodule.Quotient.mk (cocycleMapP p _ _ (pieceInclusion A Q) hincl u₀) := by
      congr 1
      exact Subtype.ext (funext fun d => hw₀ d)
    rw [hw', ← h1]
    have he : cocycleMapP p _ _ (pieceInclusion A Q) hincl
        (cocycleMapP p _ _ (pieceRetraction A Q) (pieceRetraction_twist A Q v ψ) z) =
        cocycleMapP p _ _ (blockProj D s) (localTwistP_intertwine hPQ v ψ) z :=
      Subtype.ext (funext fun d => pieceInclusion_retraction A Q _)
    rw [he]
    exact hz'
  have hu := mem_selmerP_of_map p (pieceInclusion_rep A Q) (pieceInclusion_op A Q) hloc w u
    (fun _ => rfl) hc
  have hex : ∃ a ∈ s, ¬ ∃ x, ∀ g, D.proj a (u.1 g) =
      twistP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) χ.1 g x - x := by
    by_contra hall
    push Not at hall
    apply hc0
    refine mk_eq_zero_of_sum p s
      (fun a => pieceRetraction A Q ∘ₗ D.proj a ∘ₗ pieceInclusion A Q) (fun y => ?_) w
      fun a ha => ?_
    · have h1 : ∑ a ∈ s, pieceRetraction A Q (D.proj a (pieceInclusion A Q y)) =
          pieceRetraction A Q (blockProj D s (pieceInclusion A Q y)) := by
        rw [blockProj_apply, map_sum]
      have h2 : blockProj D s (pieceInclusion A Q y) = pieceInclusion A Q y :=
        Q.proj_self _ (inclusionP_mem p _)
      simp only [LinearMap.comp_apply]
      rw [h1, h2, pieceRetraction_inclusion]
    · obtain ⟨x, hx⟩ := hall a ha
      refine ⟨pieceRetraction A Q x, fun g => ?_⟩
      simp only [LinearMap.comp_apply]
      have := congrArg (pieceRetraction A Q) (hx g)
      rw [map_sub, twistP_intertwine p (fun g x => pieceRetraction_rep A Q g x)
        (pieceRetraction_op A Q) χ.1 g x] at this
      exact this
  obtain ⟨a, ha, hna⟩ := hex
  exact goodBlock_generating_of_mem D hDS hEq hF hKE h χ u hu ha hna

theorem blockPiece_proj (s : Finset (Fin D.length)) : (blockPiece D s).proj = blockProj D s := rfl

set_option maxHeartbeats 1600000 in
theorem finrank_selmerTwist_le_blocks {s : Fin D.length → Finset (Fin D.length)}
    (hs : ∀ i, i ∈ s i) (χ : PChar p F L)
    (hfd : ∀ i, FiniteDimensional ℚ_[p] (selmerP p L (pieceRep A (blockPiece D (s i)))
      (pieceOp A (blockPiece D (s i))) A.badPrimes (pieceConditions A (blockPiece D (s i))) χ)) :
    Module.finrank ℚ_[p]
        (selmerP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) A.badPrimes A.twistKummer χ) ≤
      ∑ i, selmerRankP p L (pieceRep A (blockPiece D (s i))) (pieceOp A (blockPiece D (s i)))
        A.badPrimes (pieceConditions A (blockPiece D (s i))) χ :=
  finrank_selmerP_le_sum (fun i => pieceRep A (blockPiece D (s i)))
    (fun i => pieceOp A (blockPiece D (s i))) (fun i => pieceConditions A (blockPiece D (s i)))
    (fun i => pieceRetraction A (blockPiece D (s i)))
    (fun i => D.proj i ∘ₗ pieceInclusion A (blockPiece D (s i)))
    (fun i => pieceRetraction_rep A _) (fun i => pieceRetraction_op A _)
    (fun i g y => by
      simp only [LinearMap.comp_apply]
      rw [pieceInclusion_rep]
      exact D.commute i (some g) _)
    (fun i y => by
      simp only [LinearMap.comp_apply]
      rw [pieceInclusion_op]
      exact D.commute i none _)
    (fun i => localMap_pieceRetraction A _)
    (fun x => by
      simp only [LinearMap.comp_apply, pieceInclusion_retraction, blockPiece_proj, proj_blockProj,
        hs, ↓reduceIte]
      exact D.sum x) χ hfd

variable [IsAlgClosure F L]

open scoped Classical in
theorem boundedNewRankMoments_of_dualSelmer (hG : Statements.GeneratingClassesOdd)
    {𝒜 : CyclicRealizationClass} (hE : MomentHypotheses 𝒜)
    (hp2 : p ≠ 2) (hA : A ∈ 𝒜 p F L) (hDS : DualSelmerP A) :
    let n : IntermediateField F L → ℝ := fun B => (A.corank B : ℝ) - A.corank ⊥
    let c : ℝ := constituentCount p (tensorD p A.rep) (zetaOp p (2 * A.dimension))
    let b : ℝ → ℝ := fun X => Real.log (Real.log X)
    let S := A.badPrimes
    let avg : ℝ → (PChar p F L → ℝ) → ℝ := fun H f =>
      (∑ᶠ χ ∈ charSample p L S H, f χ) / ((charSample p L S H).ncard : ℝ)
    ∃ (C : ℝ) (G : ℝ → Set (Set (PrimeIdeal F))),
      (∀ M : ℕ, ∃ C₁ : ℝ, ∀ᶠ X in atTop,
        fieldMass p F L (fun B => A.supportOfField B ∉ G (supportBound p F X)) X * b X ^ M ≤
          C₁) ∧
      (∀ᶠ X in atTop, fieldAverage p F L (fun B => if A.supportOfField B ∈ G (supportBound p F X)
        then (p : ℝ) ^ (n B / ((p - 1) * c)) else 0) X ≤ C) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ᶠ X in atTop,
        fieldMass p F L (fun B => (t : ℝ) * (p - 1) ≤ n B) X ≤ C * (p : ℝ) ^ (-(t : ℝ) / c)) ∧
      (∀ h : ℕ, ∃ C₂ : ℝ, ∀ᶠ X in atTop, fieldAverage p F L (fun B => n B ^ h) X ≤ C₂) ∧
      (∀ M : ℕ, ∃ C₁ : ℝ, ∀ᶠ H in atTop,
        avg H (fun χ => if supportSet p L S χ ∉ G H then 1 else 0) * b H ^ M ≤ C₁) ∧
      (∀ᶠ H in atTop, avg H (fun χ => if supportSet p L S χ ∈ G H
        then (p : ℝ) ^ (n (fieldOf p L χ) / ((p - 1) * c)) else 0) ≤ C) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ᶠ H in atTop,
        avg H (fun χ => if (t : ℝ) * (p - 1) ≤ n (fieldOf p L χ) then 1 else 0) ≤
          C * (p : ℝ) ^ (-(t : ℝ) / c)) ∧
      ∀ h : ℕ, ∃ C₂ : ℝ, ∀ᶠ H in atTop, avg H (fun χ => n (fieldOf p L χ) ^ h) ≤ C₂
  := by
  obtain ⟨D⟩ := nonempty_decomposition _
    (isSemisimpleUnder_tensorD A.rep (hE.faltings p F L A hA).1)
  have hP := hE.polarisation p F L A hA
  choose s hs using exists_goodBlock D hP
  have hSS := hE.selmerShapiro p F L A hA
  have hcore := fun i => piece_coreConclusion (blockPiece D (s i)) hG hE.toSelmerHypotheses hp2 hA
    (goodBlock_form D (hs i))
  have hle := fun χ => finrank_selmerTwist_le_blocks D (fun i => goodBlock_mem D (hs i)) χ
    (fun i => (hcore i).1 χ)
  have hgen := fun i χ hpos => isGenerating_of_blockRank_pos D hDS (hE.equivariance p F L A hA)
    (hE.faltings p F L A hA) (hE.twistKummerEnd p F L A hA) (hs i) χ hpos
  exact boundedNewRankMoments_of_family hE hA (fun i => pieceRep A (blockPiece D (s i)))
    (fun i => pieceOp A (blockPiece D (s i))) (fun i => pieceConditions A (blockPiece D (s i)))
    hcore (selmerSparse_of_dualSelmer hG hE.toSelmerHypotheses hp2 hA hDS)
    (fun χ hχ T hT0 hT => by
      rw [newCorank_eq hSS χ hχ]
      exact rpow_div_le_one_add_sum _ (hle χ) (length_le_constituentCount D)
        (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (sub_one_pos_real (p := p)) T hT0
        fun i hi => hT i (hgen i χ hi))
    (fun h hh χ hχ U hU0 hU => by
      rw [newCorank_eq hSS χ hχ]
      exact pow_le_mul_sum _ (hle χ) hh U hU0 fun i hi => hU i (hgen i χ hi))

end B0199.Cyclic
