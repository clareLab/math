module

public import B0206.Statements.Auxiliary
public import B0206.Base.Carnot.HorizontalBasis
public import B0206.Base.Lie.BakerCampbellHausdorff

@[expose] public section

namespace B0206.Optimal

open B0206.Base

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

theorem layer_one_eq_top_of_step_eq_one (σ : Stratification 𝔤) (h1 : σ.step = 1) :
    σ.layer 1 = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← σ.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun j => ?_
  have hj : (j : ℕ) = 0 := by
    have := j.2
    omega
  rw [hj]

theorem lie_eq_zero_of_step_eq_one (σ : Stratification 𝔤) (h1 : σ.step = 1) (a b : 𝔤) :
    ⁅a, b⁆ = 0 := by
  have htop := layer_one_eq_top_of_step_eq_one σ h1
  have hb : b ∈ σ.layer σ.step := by
    rw [h1, htop]
    exact Submodule.mem_top
  exact σ.bracket_top a (htop ▸ Submodule.mem_top) b hb

theorem bchProduct_step_eq_add (σ : Stratification 𝔤) (h1 : σ.step = 1) (a b : 𝔤) :
    bchProduct σ.step a b = a + b := by
  rw [h1]
  exact bchProduct_of_lie_eq_zero 0 (lie_eq_zero_of_step_eq_one σ h1 a b)

theorem foldl_step_eq_add (σ : Stratification 𝔤) (h1 : σ.step = 1) (l : List 𝔤) (x : 𝔤) :
    l.foldl (bchProduct σ.step) x = x + l.sum := by
  induction l generalizing x with
  | nil => simp
  | cons w l ih =>
    rw [List.foldl_cons, ih, bchProduct_step_eq_add σ h1, List.sum_cons, add_assoc]

variable [FiniteDimensional ℝ 𝔤]

noncomputable def euclideanCoordinates (σ : Stratification 𝔤) (h1 : σ.step = 1) :
    𝔤 →ₗ[ℝ] EuclideanSpace ℝ (Fin σ.horizontalRank) :=
  σ.horizontalEquiv.symm.toLinearMap ∘ₗ
    (LinearEquiv.ofTop (σ.layer 1) (layer_one_eq_top_of_step_eq_one σ h1)).symm.toLinearMap

theorem euclideanCoordinates_coe (σ : Stratification 𝔤) (h1 : σ.step = 1) (w : σ.layer 1) :
    euclideanCoordinates σ h1 w = σ.horizontalEquiv.symm w := by
  simp only [euclideanCoordinates, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  congr 1

theorem sqrt_inner_eq_norm (σ : Stratification 𝔤) (h1 : σ.step = 1) (w : σ.layer 1) :
    Real.sqrt (σ.inner w w) = ‖euclideanCoordinates σ h1 w‖ := by
  rw [euclideanCoordinates_coe, ← σ.sqrt_inner_horizontalEquiv, LinearEquiv.apply_symm_apply]

theorem norm_sub_le_polygonLength (σ : Stratification 𝔤) (h1 : σ.step = 1) (v : List (σ.layer 1))
    (x : 𝔤) : ‖euclideanCoordinates σ h1 ((v.map Subtype.val).foldl (bchProduct σ.step) x) -
      euclideanCoordinates σ h1 x‖ ≤ σ.polygonLength v := by
  induction v generalizing x with
  | nil => simp [Stratification.polygonLength]
  | cons w v ih =>
    have h := ih (x + w)
    simp only [List.map_cons, List.foldl_cons] at h ⊢
    rw [bchProduct_step_eq_add σ h1]
    have hsplit : σ.polygonLength (w :: v) = Real.sqrt (σ.inner w w) + σ.polygonLength v := by
      simp [Stratification.polygonLength]
    rw [hsplit, sqrt_inner_eq_norm σ h1]
    calc _ ≤ ‖euclideanCoordinates σ h1 ((v.map Subtype.val).foldl (bchProduct σ.step) (x + w)) -
          euclideanCoordinates σ h1 (x + w)‖ +
          ‖euclideanCoordinates σ h1 (x + w) - euclideanCoordinates σ h1 x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ σ.polygonLength v + ‖euclideanCoordinates σ h1 w‖ := by
          have e : euclideanCoordinates σ h1 (x + w) - euclideanCoordinates σ h1 x =
              euclideanCoordinates σ h1 w := by
            rw [map_add]
            abel
          rw [e]
          linarith
      _ = _ := add_comm _ _

theorem carnotCaratheodoryDist_eq_norm_of_step_eq_one (σ : Stratification 𝔤) (h1 : σ.step = 1)
    (x y : 𝔤) : carnotCaratheodoryDist σ x y =
      ‖euclideanCoordinates σ h1 x - euclideanCoordinates σ h1 y‖ := by
  have htop := layer_one_eq_top_of_step_eq_one σ h1
  let w : σ.layer 1 := ⟨y - x, htop ▸ Submodule.mem_top⟩
  have hw : ([w].map Subtype.val).foldl (bchProduct σ.step) x = y := by
    simp [w, bchProduct_step_eq_add σ h1]
  have hlen : σ.polygonLength [w] =
      ‖euclideanCoordinates σ h1 x - euclideanCoordinates σ h1 y‖ := by
    rw [σ.polygonLength_singleton, sqrt_inner_eq_norm σ h1]
    change ‖euclideanCoordinates σ h1 (y - x)‖ = _
    rw [map_sub, norm_sub_rev]
  refine le_antisymm (hlen ▸ σ.carnotCaratheodoryDist_le [w] hw) ?_
  rw [σ.carnotCaratheodoryDist_eq]
  refine le_csInf ⟨_, [w], hw, rfl⟩ ?_
  rintro ℓ ⟨v, hv, rfl⟩
  have h := norm_sub_le_polygonLength σ h1 v x
  rw [hv, ← norm_neg, neg_sub] at h
  exact h

theorem one_le_horizontalRank_of_step_eq_one (σ : Stratification 𝔤) (h1 : σ.step = 1) :
    1 ≤ σ.horizontalRank := by
  have hne : σ.layer 1 ≠ ⊥ := by
    have := σ.top_ne_bot
    rwa [h1] at this
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  exact hne (Submodule.finrank_eq_zero.1 h0)

theorem abelianCarnotEuclidean : Auxiliary.AbelianCarnotEuclidean := by
  intro 𝔤 _ _ _ σ h1
  exact ⟨σ.horizontalRank, euclideanCoordinates σ h1, one_le_horizontalRank_of_step_eq_one σ h1,
    carnotCaratheodoryDist_eq_norm_of_step_eq_one σ h1⟩

end B0206.Optimal
