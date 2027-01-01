module

public import B0206.Forest.IncrementBounds
public import B0206.Forest.Gradient
public import B0206.Forest.Nets
public import B0206.Forest.ModulusOfContinuity

@[expose] public section

namespace B0206.Forest

open B0206.Base

theorem exists_scale_le_lt {t : ℝ} (ht : 0 < t) : ∃ j : ℤ, scale j ≤ t ∧ t < 100 * scale j := by
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow ht (by norm_num : (1 : ℝ) < 100)
  refine ⟨-n, ?_, ?_⟩
  · rw [scale, neg_neg]
    exact hn1
  · rw [scale, neg_neg, mul_comm, ← zpow_add_one₀ (by norm_num)]
    exact hn2

theorem exists_scale_le {η : ℝ} (hη : 0 < η) (j : ℤ) : ∃ J : ℤ, j ≤ J ∧ scale J ≤ η := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 100 : ℝ) < 1)
  refine ⟨max j n, le_max_left _ _, (scale_le_scale (le_max_right _ _)).trans ?_⟩
  rw [scale, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
  exact hn.le

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

noncomputable def functionMap {α ι : Type} [Fintype ι] (f : ι → α → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (α → ℝ) :=
  ∑ ν, (LinearMap.proj ν).smulRight (f ν)

theorem functionMap_apply {α ι : Type} [Fintype ι] (f : ι → α → ℝ) (a : ι → ℝ) (x : α) :
    functionMap f a x = ∑ ν, a ν * f ν x := by
  simp [functionMap]

theorem functionMap_single {α ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → α → ℝ) (ν : ι) :
    functionMap f (Pi.single ν 1) = f ν := by
  ext x
  rw [functionMap_apply]
  simp [Pi.single_apply]

noncomputable def variationBound {σ : Stratification 𝔤} (P : TaylorData σ) : ℝ :=
  3 ^ homDim σ * P.CT + 9 ^ homDim σ * P.CR * 100 ^ (homDim σ + 1) / 99 + 1

theorem variationBound_pos {σ : Stratification 𝔤} {P : TaylorData σ}
    (hP : Auxiliary.TaylorEstimates P) :
    0 < variationBound P := by
  have h1 := NetTree.CT_nonneg hP
  have h3 := NetTree.CR_nonneg hP
  unfold variationBound
  have : 0 ≤ 3 ^ homDim σ * P.CT + 9 ^ homDim σ * P.CR * 100 ^ (homDim σ + 1) / 99 := by
    have := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (homDim σ)) h1
    have := mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 9) (homDim σ))
      h3) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) (homDim σ + 1)))
      (by norm_num : (0 : ℝ) ≤ 1 / 99)
    linarith
  linarith

variable {σ : Stratification 𝔤} (h2 : 2 ≤ σ.step) {P : TaylorData σ}
    (hP : Auxiliary.TaylorEstimates P)
include h2 hP

omit hP in
theorem coordinateDist_pos {x y : CoordinateSpace 𝔤} (h : x ≠ y) : 0 < σ.coordinateDist x y :=
  σ.carnotCaratheodoryDist_pos h2 fun e => h ((coordinateEquiv 𝔤).symm.injective e)

omit hP in
theorem exists_levels (S' : Finset (CoordinateSpace 𝔤)) :
    ∃ j0 j1 : ℤ, j0 ≤ j1 ∧ ∀ x ∈ S', ∀ y ∈ S', x ≠ y → ∃ j, j0 ≤ j ∧ j ≤ j1 ∧
      scale j ≤ σ.coordinateDist x y ∧ σ.coordinateDist x y < 100 * scale j := by
  classical
  obtain ⟨jf, hjf⟩ : ∃ jf : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 → ℤ,
      ∀ x y, x ≠ y → scale (jf (x, y)) ≤ σ.coordinateDist x y ∧
        σ.coordinateDist x y < 100 * scale (jf (x, y)) := by
    refine ⟨fun p => if h : p.1 ≠ p.2 then
      Classical.choose (exists_scale_le_lt (coordinateDist_pos h2 h)) else 0, fun x y h => ?_⟩
    simp only [dite_eq_left h]
    exact Classical.choose_spec (exists_scale_le_lt (coordinateDist_pos h2 h))
  obtain ⟨j0, hj0⟩ := ((S' ×ˢ S').image jf).bddBelow
  obtain ⟨j1, hj1⟩ := ((S' ×ˢ S').image jf).bddAbove
  refine ⟨j0, max j0 j1, le_max_left _ _, fun x hx y hy hxy => ⟨jf (x, y), ?_, ?_, hjf x y hxy⟩⟩
  · exact hj0 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hx, hy⟩)))
  · exact le_trans (hj1 (Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (Finset.mem_product.2 ⟨hx, hy⟩)))) (le_max_right _ _)

omit h2 hP in
theorem exists_radius (S' : Finset (CoordinateSpace 𝔤)) (j0 : ℤ) :
    ∃ M : ℝ, 0 < M ∧ ∀ c ∈ S', σ.coordinateDist 0 c + scale j0 + 1 ≤ M := by
  obtain ⟨R0, hR0⟩ := (S'.image fun x => σ.coordinateDist 0 x).bddAbove
  refine ⟨max R0 0 + scale j0 + 1, by have := scale_pos j0; positivity, fun c hc => ?_⟩
  have := (hR0 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc))).trans (le_max_left R0 0)
  linarith

theorem exists_forest (S : Finset 𝔤) :
    ∃ (T : HilbertForest) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (rec : (ι → ℝ) →ₗ[ℝ] T.toNormed.Family) (u : (ι → ℝ) →ₗ[ℝ] (𝔤 → ℝ)),
      T.toNormed.TransferLE 2 ∧
      (∀ a x y, |u a x - u a y| ≤ 2 * T.toNormed.normB (rec a) * carnotCaratheodoryDist σ x y) ∧
      (∀ ν : ι, T.toNormed.normA (rec (Pi.single ν 1)) ≤ variationBound P) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ ν : ι,
        carnotCaratheodoryDist σ x y ≤ 100 * |u (Pi.single ν 1) x - u (Pi.single ν 1) y| := by
  classical
  have hdist : ∀ x y : 𝔤, carnotCaratheodoryDist σ x y =
      σ.coordinateDist (coordinateEquiv 𝔤 x) (coordinateEquiv 𝔤 y) := by
    intro x y
    simp [Stratification.coordinateDist]
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (CoordinateSpace 𝔤), S' = S.image (coordinateEquiv 𝔤) :=
    ⟨_, rfl⟩
  obtain ⟨j0, j1, hj01, hlev⟩ := exists_levels h2 S'
  obtain ⟨M, hM, hMS⟩ := exists_radius (σ := σ) S' j0
  obtain ⟨B, hB⟩ : ∃ B : Finset (CoordinateSpace 𝔤 × ℤ), B = S' ×ˢ Finset.Icc j0 j1 := ⟨_, rfl⟩
  have hbB : ∀ ν : {p // p ∈ B}, ν.1 ∈ S' ×ˢ Finset.Icc j0 j1 := fun ν =>
    hB.le ν.2
  have hbS : ∀ ν : {p // p ∈ B}, ν.1.1 ∈ S' := fun ν => (Finset.mem_product.1 (hbB ν)).1
  have hbk : ∀ ν : {p // p ∈ B}, j0 ≤ ν.1.2 ∧ ν.1.2 ≤ j1 := fun ν =>
    Finset.mem_Icc.1 (Finset.mem_product.1 (hbB ν)).2
  have hGc : ∀ ν : {p // p ∈ B}, Continuous (bumpGradient P ν.1.1 ν.1.2) := fun ν =>
    (continuous_g0 hP).comp (contDiff_displacement (σ := σ) ν.1.1 ν.1.2).continuous
  have hC : IsCompact {x : CoordinateSpace 𝔤 | σ.coordinateDist 0 x ≤ M} :=
    isCompact_closedBall σ h2 0 hM
  obtain ⟨δ, hδ, hmod⟩ := exists_modulus_sum hC (fun ν : {p // p ∈ B} =>
    bumpGradient P ν.1.1 ν.1.2) hGc
  obtain ⟨η, hη, hηd⟩ := exists_coordinateDist_lt_imp_norm_lt σ h2 hC hδ
  obtain ⟨J, hJ, hJη⟩ := exists_scale_le hη j1
  obtain ⟨N, hNb, hNt, hNnet⟩ : ∃ N : NetTree σ, N.bottom = j0 ∧ N.top = J ∧
      N.net = levelNet σ h2 M := ⟨netTree σ h2 j0 J hM, rfl, rfl, rfl⟩
  have hnet := levelNet_spec σ h2 hM
  have hsep : ∀ j, ∀ z ∈ N.net j, ∀ z' ∈ N.net j, z ≠ z' → scale j ≤ σ.coordinateDist z z' := by
    rw [hNnet]
    exact fun j => (hnet j).2.1
  refine ⟨N.forest P, {p // p ∈ B}, inferInstance, Classical.decEq _,
    N.coefficientMap P fun ν => ν.1,
    functionMap fun (ν : {p // p ∈ B}) x => bumpFunction P ν.1.1 ν.1.2 (coordinateEquiv 𝔤 x),
    ?_, ?_, ?_, ?_⟩
  · exact N.norm_transfer_forest_le hP h2
  · intro a x y
    obtain ⟨Ga, hGa⟩ : ∃ Ga : CoordinateSpace 𝔤 → EuclideanSpace ℝ (Fin σ.horizontalRank),
        ∀ w, Ga w = ∑ ν : {p // p ∈ B}, a ν • bumpGradient P ν.1.1 ν.1.2 w := ⟨_, fun _ => rfl⟩
    have hGai : ∀ w i, Ga w i = ∑ ν : {p // p ∈ B}, a ν * bumpGradient P ν.1.1 ν.1.2 w i := by
      intro w i
      rw [hGa]
      simp
    have hU : ∀ w (v : EuclideanSpace ℝ (Fin σ.horizontalRank)), HasDerivAt
        (fun t : ℝ => ∑ ν : {p // p ∈ B}, a ν * bumpFunction P ν.1.1 ν.1.2
          (σ.coordinateMul w (σ.coordinateHorizontal (t • v))))
        (∑ i, v i * Ga w i) 0 := by
      intro w v
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun (ν : {p // p ∈ B}) _ =>
        (hasDerivAt_bumpFunction hP h2 ν.1.1 ν.1.2 w v).const_mul (a ν)
      have e1 : ∑ ν : {p // p ∈ B}, a ν * ∑ i, v i * bumpGradient P ν.1.1 ν.1.2 w i =
          ∑ i, v i * Ga w i := by
        simp only [hGai, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ν _ => ?_
        ring
      rw [e1] at h
      exact h
    have hzero : ∀ w, M < σ.coordinateDist 0 w → Ga w = 0 := by
      intro w hw
      rw [hGa]
      refine Finset.sum_eq_zero fun ν _ => ?_
      rw [bumpGradient, g0_eq_zero hP h2, smul_zero]
      rw [coordinateDist_zero_displacement σ h2, ← zpow_mul_scale ν.1.2]
      refine mul_le_mul_of_nonneg_left ?_ (zpow_pos (by norm_num) _).le
      have h1 := hMS _ (hbS ν)
      have h3 := coordinateDist_zero_mul_le σ h2 ν.1.1 (σ.coordinateMul (-ν.1.1) w)
      rw [σ.coordinateMul_cancel_left h2, coordinateDist_zero_neg_mul σ h2] at h3
      have h4 := scale_le_scale (hbk ν).1
      linarith
    have hC0 : (0 : CoordinateSpace 𝔤) ∈ {x : CoordinateSpace 𝔤 | σ.coordinateDist 0 x ≤ M} := by
      show σ.coordinateDist 0 0 ≤ M
      rw [coordinateDist_self]
      exact hM.le
    have hGcont : Continuous fun w => ‖Ga w‖ := by
      have h := continuous_finsetSum (Finset.univ : Finset {p // p ∈ B})
        fun ν _ => (continuous_const (y := a ν)).smul (hGc ν)
      have e2 : Ga = fun w => ∑ ν ∈ (Finset.univ : Finset {p // p ∈ B}),
          a ν • bumpGradient P ν.1.1 ν.1.2 w := funext hGa
      rw [e2]
      exact h.norm
    obtain ⟨x₀, hx₀, hmax⟩ := hC.exists_isMaxOn ⟨0, hC0⟩ hGcont.continuousOn
    obtain ⟨z, hz, hzx⟩ := (hnet J).2.2 x₀ hx₀
    have hzC : σ.coordinateDist 0 z ≤ M := (hnet J).1 z hz
    have hclose : ‖x₀ - z‖ < δ := by
      rw [norm_sub_rev]
      exact hηd z hzC x₀ hx₀ (lt_of_lt_of_le hzx hJη)
    have hosc : ‖Ga x₀ - Ga z‖ ≤ ‖Ga x₀‖ / 2 := by
      have h := hmod a ‖Ga x₀‖ (norm_nonneg _) (fun w hw => by rw [← hGa]; exact hmax hw)
        x₀ hx₀ z hzC hclose
      rw [← hGa, ← hGa] at h
      exact h
    have hzN : (⟨J, z⟩ : (_ : ℤ) × CoordinateSpace 𝔤) ∈ N.nodes :=
      N.mem_nodes (by rw [hNb]; exact hj01.trans hJ) (by rw [hNt]) (by rw [hNnet]; exact hz)
    have hconst : P.const (N.coefficientMap P (fun ν => ν.1) a ⟨⟨J, z⟩, hzN⟩) = Ga z := by
      rw [N.coefficientMap_apply, Finset.sum_apply, map_sum, hGa]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Pi.smul_apply, map_smul]
      congr 1
      have hk : ν.1.2 ≤ N.level ⟨⟨J, z⟩, hzN⟩ := le_trans (hbk ν).2 hJ
      rw [NetTree.bumpCoefficients_of_le N P _ _ hk]
      exact const_rec hP _ (zpow_pos (by norm_num) _)
    have hzB : ‖Ga z‖ ≤ (N.normedForest P).normB (N.coefficientMap P (fun ν => ν.1) a) := by
      rw [← hconst]
      have h5 :=
        norm_le_normB (N.normedForest P) (N.coefficientMap P (fun ν => ν.1) a) ⟨⟨J, z⟩, hzN⟩
      exact (norm_const_le hP _).trans h5
    have hx₀B : ‖Ga x₀‖ ≤ 2 * (N.normedForest P).normB (N.coefficientMap P (fun ν => ν.1) a) := by
      have := norm_sub_norm_le (Ga x₀) (Ga z)
      linarith only [this, hosc, hzB]
    have hGbound : ∀ w,
        ‖Ga w‖ ≤ 2 * (N.normedForest P).normB (N.coefficientMap P (fun ν => ν.1) a) := by
      intro w
      by_cases hw : σ.coordinateDist 0 w ≤ M
      · exact (hmax hw).trans hx₀B
      · rw [hzero w (not_le.1 hw), norm_zero]
        exact (norm_nonneg _).trans hx₀B
    have h := abs_sub_le_mul_coordinateDist σ h2
      (U := fun w => ∑ ν : {p // p ∈ B}, a ν * bumpFunction P ν.1.1 ν.1.2 w) hU hGbound
      (coordinateEquiv 𝔤 x) (coordinateEquiv 𝔤 y)
    rw [functionMap_apply, functionMap_apply, hdist]
    exact h
  · have h3 : ∀ (d : DecidableEq {p // p ∈ B}) (ν : {p // p ∈ B}),
        (N.normedForest P).normA (N.coefficientMap P (fun ν => ν.1) (Pi.single ν 1)) ≤
          variationBound P := by
      intro d ν
      rw [N.coefficientMap_single P _ ν]
      refine (N.normA_bumpCoefficients_le hP h2 hsep ν.1.1 (by rw [hNb]; exact (hbk ν).1)).trans ?_
      unfold variationBound
      linarith
    exact fun ν => h3 _ ν
  · intro x hx y hy hxy
    have hx' : coordinateEquiv 𝔤 x ∈ S' := by rw [hS']; exact Finset.mem_image_of_mem _ hx
    have hy' : coordinateEquiv 𝔤 y ∈ S' := by rw [hS']; exact Finset.mem_image_of_mem _ hy
    have hne : coordinateEquiv 𝔤 x ≠ coordinateEquiv 𝔤 y := fun h =>
      hxy ((coordinateEquiv 𝔤).injective h)
    obtain ⟨j, hj0, hj1, hjs, hjd⟩ := hlev _ hx' _ hy' hne
    have hjB : (coordinateEquiv 𝔤 x, j) ∈ B := by
      rw [hB]
      exact Finset.mem_product.2 ⟨hx', Finset.mem_Icc.2 ⟨hj0, hj1⟩⟩
    refine ⟨⟨(coordinateEquiv 𝔤 x, j), hjB⟩, ?_⟩
    have h4 : ∀ (d : DecidableEq {p // p ∈ B}) (ν : {p // p ∈ B}),
        functionMap (fun (ν : {p // p ∈ B}) x => bumpFunction P ν.1.1 ν.1.2 (coordinateEquiv 𝔤 x))
          (Pi.single ν 1) = fun x => bumpFunction P ν.1.1 ν.1.2 (coordinateEquiv 𝔤 x) :=
      fun d ν => functionMap_single _ ν
    rw [h4]
    show carnotCaratheodoryDist σ x y ≤ 100 * |bumpFunction P (coordinateEquiv 𝔤 x) j
      (coordinateEquiv 𝔤 x) - bumpFunction P (coordinateEquiv 𝔤 x) j (coordinateEquiv 𝔤 y)|
    have hsx : bumpFunction P (coordinateEquiv 𝔤 x) j (coordinateEquiv 𝔤 x) = scale j := by
      rw [bumpFunction, displacement_self σ h2, psi_zero hP, mul_one]
    have hsy : bumpFunction P (coordinateEquiv 𝔤 x) j (coordinateEquiv 𝔤 y) = 0 := by
      rw [bumpFunction, psi_eq_zero hP, mul_zero]
      rw [coordinateDist_zero_displacement σ h2, ← zpow_mul_scale j]
      exact mul_le_mul_of_nonneg_left hjs (zpow_pos (by norm_num) _).le
    rw [hsx, hsy, sub_zero, abs_of_pos (scale_pos j), hdist]
    exact hjd.le

end B0206.Forest
