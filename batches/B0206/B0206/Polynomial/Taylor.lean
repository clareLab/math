module

public import B0206.Polynomial.Grading
public import B0206.Polynomial.Calculus
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

@[expose] public section

namespace B0206.Polynomial

open B0206.Base Finset Filter Topology
open scoped ContDiff Nat

instance finiteDimensional_continuousMultilinearMap {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (m : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin m => E) V) :=
  Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ) (A := ℝ))
    ContinuousMultilinearMap.toMultilinearMap_injective

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem contDiff_coordinateDilation :
    ContDiff ℝ ∞ (fun p : ℝ × CoordinateSpace 𝔤 => σ.coordinateDilation p.1 p.2) := by
  have h : (fun p : ℝ × CoordinateSpace 𝔤 => σ.coordinateDilation p.1 p.2) = fun p =>
      ∑ j : Fin σ.step, p.1 ^ ((j : ℕ) + 1) • coordinateLayerProjection σ j p.2 :=
    funext fun p => coordinateDilation_eq_sum σ p.1 p.2
  rw [h]
  exact ContDiff.sum fun j _ => (contDiff_fst.pow _).smul
    ((coordinateLayerProjection σ j).contDiff.comp contDiff_snd)


theorem contDiff_coordinateDilation_left (y : CoordinateSpace 𝔤) :
    ContDiff ℝ ∞ (fun t : ℝ => σ.coordinateDilation t y) := by
  have h : (fun t : ℝ => σ.coordinateDilation t y) = fun t =>
      ∑ j : Fin σ.step, t ^ ((j : ℕ) + 1) • coordinateLayerProjection σ j y :=
    funext fun t => coordinateDilation_eq_sum σ t y
  rw [h]
  exact ContDiff.sum fun j _ => (contDiff_id.pow _).smul contDiff_const
theorem coordinateDilation_one (x : CoordinateSpace 𝔤) : σ.coordinateDilation 1 x = x := by
  simp [coordinateDilation_eq_sum, sum_coordinateLayerProjection]

theorem coordinateDilation_zero (r : ℝ) : σ.coordinateDilation r 0 = 0 := map_zero _

abbrev JetSpace (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (D : ℕ)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type :=
  Π m : Fin (D + 1), ContinuousMultilinearMap ℝ (fun _ : Fin m => CoordinateSpace 𝔤) V

noncomputable def jet (D : ℕ) (F : CoordinateSpace 𝔤 → V) : JetSpace 𝔤 D V :=
  fun m => iteratedFDeriv ℝ m F 0

abbrev WeightIndex (D : ℕ) : Type := Σ m : Fin (D + 1), (Fin m → Fin σ.step)

def weight {D : ℕ} (i : WeightIndex σ D) : ℕ := ∑ k, ((i.2 k : ℕ) + 1)

noncomputable def jetTerm {D : ℕ} (J : JetSpace 𝔤 D V) (i : WeightIndex σ D)
    (y : CoordinateSpace 𝔤) : V :=
  (((i.1 : ℕ) ! : ℝ)⁻¹) • J i.1 (fun k => coordinateLayerProjection σ (i.2 k) y)

noncomputable def radialComponent {D : ℕ} (l : ℕ) (J : JetSpace 𝔤 D V) (y : CoordinateSpace 𝔤) :
    V :=
  ∑ i ∈ univ.filter (fun i : WeightIndex σ D => weight σ i = l), jetTerm σ J i y

omit [FiniteDimensional ℝ V] in
theorem jetTerm_add {D : ℕ} (J K : JetSpace 𝔤 D V) (i : WeightIndex σ D) (y : CoordinateSpace 𝔤) :
    jetTerm σ (J + K) i y = jetTerm σ J i y + jetTerm σ K i y := by
  simp [jetTerm, smul_add]

omit [FiniteDimensional ℝ V] in
theorem jetTerm_smul {D : ℕ} (c : ℝ) (J : JetSpace 𝔤 D V) (i : WeightIndex σ D)
    (y : CoordinateSpace 𝔤) : jetTerm σ (c • J) i y = c • jetTerm σ J i y := by
  simp [jetTerm, smul_comm c]

omit [FiniteDimensional ℝ V] in
theorem jetTerm_coordinateDilation {D : ℕ} (J : JetSpace 𝔤 D V) (i : WeightIndex σ D) (t : ℝ)
    (y : CoordinateSpace 𝔤) :
    jetTerm σ J i (σ.coordinateDilation t y) = t ^ weight σ i • jetTerm σ J i y := by
  simp only [jetTerm, coordinateLayerProjection_coordinateDilation,
    ContinuousMultilinearMap.map_smul_univ,
    Finset.prod_pow_eq_pow_sum, weight, smul_comm (t ^ _)]

noncomputable def radialComponentLinear {D : ℕ} (l : ℕ) :
    JetSpace 𝔤 D V →ₗ[ℝ] (CoordinateSpace 𝔤 → V) where
  toFun J := radialComponent σ l J
  map_add' J K := funext fun y => by
    simp only [radialComponent, jetTerm_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c J := funext fun y => by
    simp only [radialComponent, jetTerm_smul, ← Finset.smul_sum, Pi.smul_apply, RingHom.id_apply]

omit [FiniteDimensional ℝ V] in
theorem radialComponent_coordinateDilation {D : ℕ} (l : ℕ) (J : JetSpace 𝔤 D V) (t : ℝ)
    (y : CoordinateSpace 𝔤) :
    radialComponent σ l J (σ.coordinateDilation t y) = t ^ l • radialComponent σ l J y := by
  simp only [radialComponent, jetTerm_coordinateDilation, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

omit [FiniteDimensional ℝ V] in
theorem contDiff_jetTerm {D : ℕ} (J : JetSpace 𝔤 D V) (i : WeightIndex σ D) :
    ContDiff ℝ ∞ (jetTerm σ J i) :=
  ((J i.1).contDiff.comp (contDiff_pi.2 fun k =>
    (coordinateLayerProjection σ (i.2 k)).contDiff)).const_smul _

omit [FiniteDimensional ℝ V] in
theorem contDiff_radialComponent {D : ℕ} (l : ℕ) (J : JetSpace 𝔤 D V) :
    ContDiff ℝ ∞ (radialComponent σ l J) := by
  have h : radialComponent σ l J = fun y =>
      ∑ i ∈ univ.filter (fun i : WeightIndex σ D => weight σ i = l), jetTerm σ J i y := rfl
  rw [h]
  exact ContDiff.sum fun i _ => contDiff_jetTerm σ J i

noncomputable def homogeneousSpace (D : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (l : ℕ) : Submodule ℝ (CoordinateSpace 𝔤 → V) :=
  LinearMap.range (radialComponentLinear σ (D := D) (V := V) l)

abbrev PolynomialSpace (D : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : Type :=
  Π l : Fin (D + 1), homogeneousSpace σ D V l

theorem exists_eq_radialComponent {D : ℕ} {l : ℕ} {p : CoordinateSpace 𝔤 → V}
    (hp : p ∈ homogeneousSpace σ D V l) : ∃ J : JetSpace 𝔤 D V, radialComponent σ l J = p := hp

theorem homogeneousSpace_coordinateDilation {D : ℕ} {l : ℕ} {p : CoordinateSpace 𝔤 → V}
    (hp : p ∈ homogeneousSpace σ D V l) (t : ℝ) (y : CoordinateSpace 𝔤) :
    p (σ.coordinateDilation t y) = t ^ l • p y := by
  obtain ⟨J, rfl⟩ := exists_eq_radialComponent σ hp
  exact radialComponent_coordinateDilation σ l J t y

theorem contDiff_of_mem_homogeneousSpace {D : ℕ} {l : ℕ} {p : CoordinateSpace 𝔤 → V}
    (hp : p ∈ homogeneousSpace σ D V l) : ContDiff ℝ ∞ p := by
  obtain ⟨J, rfl⟩ := exists_eq_radialComponent σ hp
  exact contDiff_radialComponent σ l J

noncomputable def toFunction (D : ℕ) :
    PolynomialSpace σ D V →ₗ[ℝ] (CoordinateSpace 𝔤 → V) where
  toFun q := fun y => ∑ l, (q l : CoordinateSpace 𝔤 → V) y
  map_add' q r := funext fun y => by simp [Finset.sum_add_distrib]
  map_smul' c q := funext fun y => by simp [Finset.smul_sum]

theorem toFunction_apply {D : ℕ} (q : PolynomialSpace σ D V) (y : CoordinateSpace 𝔤) :
    toFunction σ D q y = ∑ l, (q l : CoordinateSpace 𝔤 → V) y := rfl

theorem contDiff_toFunction {D : ℕ} (q : PolynomialSpace σ D V) :
    ContDiff ℝ ∞ (toFunction σ D q) := by
  change ContDiff ℝ ∞ (fun y => ∑ l, (q l : CoordinateSpace 𝔤 → V) y)
  exact ContDiff.sum fun l _ => contDiff_of_mem_homogeneousSpace σ (q l).2

theorem toFunction_coordinateDilation {D : ℕ} (q : PolynomialSpace σ D V) (t : ℝ)
    (y : CoordinateSpace 𝔤) : toFunction σ D q (σ.coordinateDilation t y) =
      ∑ l : Fin (D + 1), t ^ (l : ℕ) • (q l : CoordinateSpace 𝔤 → V) y := by
  simp only [toFunction_apply, homogeneousSpace_coordinateDilation σ (q _).2]

noncomputable def taylorJet (D : ℕ) : JetSpace 𝔤 D V →ₗ[ℝ] PolynomialSpace σ D V :=
  LinearMap.pi fun l => (radialComponentLinear σ (D := D) (V := V) l).rangeRestrict

theorem taylorJet_apply_coe {D : ℕ} (J : JetSpace 𝔤 D V) (l : Fin (D + 1)) :
    (taylorJet σ D J l : CoordinateSpace 𝔤 → V) = radialComponent σ l J := rfl

noncomputable def taylor (D : ℕ) (F : CoordinateSpace 𝔤 → V) : PolynomialSpace σ D V :=
  taylorJet σ D (jet D F)

theorem taylor_apply_coe {D : ℕ} (F : CoordinateSpace 𝔤 → V) (l : Fin (D + 1)) :
    (taylor σ D F l : CoordinateSpace 𝔤 → V) = radialComponent σ l (jet D F) := rfl

theorem continuous_taylorJet (D : ℕ) : Continuous (taylorJet σ (V := V) D) :=
  LinearMap.continuous_of_finiteDimensional _

omit [FiniteDimensional ℝ V] in
theorem jet_add {D : ℕ} {F G : CoordinateSpace 𝔤 → V} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) : jet D (F + G) = jet D F + jet D G := by
  funext m
  exact iteratedFDeriv_add_apply (hF.contDiffAt.of_le (by exact_mod_cast le_top))
    (hG.contDiffAt.of_le (by exact_mod_cast le_top))

omit [FiniteDimensional ℝ V] in
theorem jet_sub {D : ℕ} {F G : CoordinateSpace 𝔤 → V} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) : jet D (F - G) = jet D F - jet D G := by
  funext m
  exact iteratedFDeriv_sub_apply (hF.contDiffAt.of_le (by exact_mod_cast le_top))
    (hG.contDiffAt.of_le (by exact_mod_cast le_top))

omit [FiniteDimensional ℝ V] in
theorem jet_smul {D : ℕ} {F : CoordinateSpace 𝔤 → V} (hF : ContDiff ℝ ∞ F) (c : ℝ) :
    jet D (c • F) = c • jet D F := by
  funext m
  exact iteratedFDeriv_const_smul_apply (hF.contDiffAt.of_le (by exact_mod_cast le_top))

theorem taylor_sub {D : ℕ} {F G : CoordinateSpace 𝔤 → V} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) : taylor σ D (F - G) = taylor σ D F - taylor σ D G := by
  rw [taylor, jet_sub hF hG, map_sub]
  rfl

theorem taylor_smul {D : ℕ} {F : CoordinateSpace 𝔤 → V} (hF : ContDiff ℝ ∞ F) (c : ℝ) :
    taylor σ D (c • F) = c • taylor σ D F := by
  rw [taylor, jet_smul hF, map_smul]
  rfl

omit [FiniteDimensional ℝ V] in
theorem jet_congr {D : ℕ} {F G : CoordinateSpace 𝔤 → V} (h : F =ᶠ[𝓝 0] G) :
    jet D F = jet D G := by
  funext m
  exact (h.iteratedFDeriv ℝ m).eq_of_nhds

theorem taylor_congr {D : ℕ} {F G : CoordinateSpace 𝔤 → V} (h : F =ᶠ[𝓝 0] G) :
    taylor σ D F = taylor σ D G := by
  rw [taylor, taylor, jet_congr h]

omit [FiniteDimensional ℝ V] in
theorem jet_eq_zero {D : ℕ} {F : CoordinateSpace 𝔤 → V} (h : F =ᶠ[𝓝 0] 0) : jet D F = 0 := by
  rw [jet_congr h]
  funext m
  simp [jet]

theorem taylor_eq_zero {D : ℕ} {F : CoordinateSpace 𝔤 → V} (h : F =ᶠ[𝓝 0] 0) :
    taylor σ D F = 0 := by
  rw [taylor, jet_eq_zero h, map_zero]

noncomputable def polynomialDilation (D : ℕ) (τ : ℝ) :
    PolynomialSpace σ D V →ₗ[ℝ] PolynomialSpace σ D V :=
  LinearMap.pi fun l => (τ ^ (l : ℕ)) • LinearMap.proj l

theorem polynomialDilation_apply {D : ℕ} (τ : ℝ) (q : PolynomialSpace σ D V) (l : Fin (D + 1)) :
    polynomialDilation σ D τ q l = τ ^ (l : ℕ) • q l := rfl

omit [FiniteDimensional ℝ V] in
theorem jet_comp_coordinateDilation {D : ℕ} {F : CoordinateSpace 𝔤 → V} (hF : ContDiff ℝ ∞ F)
    (τ : ℝ) (m : Fin (D + 1)) : jet D (fun y => F (σ.coordinateDilation τ y)) m =
      (jet D F m).compContinuousLinearMap (fun _ => σ.coordinateDilation τ) := by
  have h := (σ.coordinateDilation τ).iteratedFDeriv_comp_right hF 0
    (i := m) (by exact_mod_cast le_top)
  simpa [jet, Function.comp_def] using h

theorem taylor_comp_coordinateDilation {D : ℕ} {F : CoordinateSpace 𝔤 → V}
    (hF : ContDiff ℝ ∞ F) (τ : ℝ) :
    taylor σ D (fun y => F (σ.coordinateDilation τ y)) =
      polynomialDilation σ D τ (taylor σ D F) := by
  funext l
  apply Subtype.ext
  funext y
  simp only [taylor_apply_coe, polynomialDilation_apply, Submodule.coe_smul, Pi.smul_apply,
    radialComponent, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.1 hi).2, ← jetTerm_coordinateDilation]
  simp only [jetTerm, jet_comp_coordinateDilation σ hF,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    coordinateDilation_coordinateLayerProjection, coordinateLayerProjection_coordinateDilation]

theorem toFunction_polynomialDilation {D : ℕ} (τ : ℝ) (q : PolynomialSpace σ D V) :
    toFunction σ D (polynomialDilation σ D τ q) =
      fun y => toFunction σ D q (σ.coordinateDilation τ y) := by
  funext y
  simp only [toFunction_apply, polynomialDilation_apply, Submodule.coe_smul, Pi.smul_apply,
    homogeneousSpace_coordinateDilation σ (q _).2]

omit [FiniteDimensional ℝ V] in
theorem sum_pow_smul_jetTerm {D : ℕ} (F : CoordinateSpace 𝔤 → V) (t : ℝ) (y : CoordinateSpace 𝔤) :
    ∑ k ∈ range (D + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k F 0
        (fun _ => σ.coordinateDilation t y) =
      ∑ i : WeightIndex σ D, t ^ weight σ i • jetTerm σ (jet D F) i y := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k F 0
    (fun _ => σ.coordinateDilation t y)), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coordinateDilation_eq_sum, ContinuousMultilinearMap.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [jetTerm, jet, ContinuousMultilinearMap.map_smul_univ, Finset.prod_pow_eq_pow_sum,
    weight, smul_comm (t ^ _)]

omit [FiniteDimensional ℝ V] in
theorem sum_pow_smul_radialComponent {D : ℕ} (J : JetSpace 𝔤 D V) (t : ℝ)
    (y : CoordinateSpace 𝔤) : ∑ k ∈ range (D + 1), t ^ k • radialComponent σ k J y =
      ∑ i ∈ univ.filter (fun i : WeightIndex σ D => weight σ i ≤ D),
        t ^ weight σ i • jetTerm σ J i y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun i : WeightIndex σ D =>
    weight σ i ≤ D)) (t := range (D + 1)) (g := weight σ) (fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hi).2))]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [radialComponent, Finset.smul_sum, Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun i hi => ?_
  · have := Finset.mem_range.1 hk
    constructor
    · intro h
      exact ⟨by omega, h⟩
    · intro h
      exact h.2
  · rw [(Finset.mem_filter.1 hi).2.2]

theorem radialComponent_jet_eq {D : ℕ} {F : CoordinateSpace 𝔤 → V} (hF : ContDiff ℝ ∞ F)
    (y : CoordinateSpace 𝔤) (c : ℕ → V) {C t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖F (σ.coordinateDilation t y) - ∑ k ∈ range (D + 1), t ^ k • c k‖ ≤ C * t ^ (D + 1)) :
    ∀ l, l ≤ D → radialComponent σ l (jet D F) y = c l := by
  obtain ⟨C₂, hC₂⟩ := exists_norm_sub_sum_iteratedFDeriv_le hF D
  set s : ℝ := ∑ j, ‖coordinateLayerProjection σ j y‖ with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => norm_nonneg _
  set B : ℝ := ∑ i : WeightIndex σ D, ‖jetTerm σ (jet D F) i y‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  have key := eq_zero_of_norm_sum_le_mul_pow D (fun k => radialComponent σ k (jet D F) y - c k)
    (C := B + |C₂| * s ^ (D + 1) + C) (t₀ := min t₀ (min 1 (1 / (s + 1)))) (by positivity)
    (fun t ht htt => ?_)
  · intro l hl
    exact sub_eq_zero.1 (key l hl)
  have ht1 : t ≤ 1 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hts : t * s ≤ 1 := by
    have h1 : t ≤ 1 / (s + 1) := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hdil : ‖σ.coordinateDilation t y‖ ≤ t * s := norm_coordinateDilation_le σ ht.le ht1 y
  set T : V := ∑ k ∈ range (D + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k F 0
    (fun _ => σ.coordinateDilation t y) with hT
  have e1 : ∑ k ∈ range (D + 1), t ^ k • (radialComponent σ k (jet D F) y - c k) =
      (∑ k ∈ range (D + 1), t ^ k • radialComponent σ k (jet D F) y - T) +
        (T - F (σ.coordinateDilation t y)) +
          (F (σ.coordinateDilation t y) - ∑ k ∈ range (D + 1), t ^ k • c k) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have b1 : ‖∑ k ∈ range (D + 1), t ^ k • radialComponent σ k (jet D F) y - T‖ ≤
      B * t ^ (D + 1) := by
    rw [hT, sum_pow_smul_jetTerm, sum_pow_smul_radialComponent,
      ← Finset.sum_filter_add_sum_filter_not univ (fun i : WeightIndex σ D => weight σ i ≤ D),
      sub_add_cancel_left, norm_neg, hB, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => by positivity))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 ?_) (norm_nonneg _)
    have := (Finset.mem_filter.1 hi).2
    omega
  have b2 : ‖T - F (σ.coordinateDilation t y)‖ ≤ |C₂| * s ^ (D + 1) * t ^ (D + 1) := by
    rw [norm_sub_rev]
    refine (hC₂ _ (hdil.trans hts)).trans ?_
    calc C₂ * ‖σ.coordinateDilation t y‖ ^ (D + 1) ≤ |C₂| * (t * s) ^ (D + 1) :=
          mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (norm_nonneg _) hdil _)
            (by positivity) (abs_nonneg _)
      _ = |C₂| * s ^ (D + 1) * t ^ (D + 1) := by ring
  have b3 := h t ht (htt.trans (min_le_left _ _))
  rw [e1]
  calc _ ≤ ‖∑ k ∈ range (D + 1), t ^ k • radialComponent σ k (jet D F) y - T‖ +
        ‖T - F (σ.coordinateDilation t y)‖ +
          ‖F (σ.coordinateDilation t y) - ∑ k ∈ range (D + 1), t ^ k • c k‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ B * t ^ (D + 1) + |C₂| * s ^ (D + 1) * t ^ (D + 1) + C * t ^ (D + 1) := by
        linarith
    _ = (B + |C₂| * s ^ (D + 1) + C) * t ^ (D + 1) := by ring

theorem taylor_toFunction {D : ℕ} (q : PolynomialSpace σ D V) :
    taylor σ D (toFunction σ D q) = q := by
  funext l
  apply Subtype.ext
  funext y
  rw [taylor_apply_coe]
  have h := radialComponent_jet_eq σ (D := D) (contDiff_toFunction σ q) y
    (fun k => if hk : k < D + 1 then (q ⟨k, hk⟩ : CoordinateSpace 𝔤 → V) y else 0)
    (C := 0) one_pos (fun t _ _ => by
      rw [toFunction_coordinateDilation, ← Fin.sum_univ_eq_sum_range (fun k => t ^ k •
        (if hk : k < D + 1 then (q ⟨k, hk⟩ : CoordinateSpace 𝔤 → V) y else 0))]
      simp [Fin.is_le]) l (Nat.lt_succ_iff.1 l.2)
  rw [h, dite_eq_left l.2]

theorem coordinateDilation_expansion_of_isPolynomialCurve {D : ℕ} {F : CoordinateSpace 𝔤 → V}
    (hF : ContDiff ℝ ∞ F) {y : CoordinateSpace 𝔤}
    (hy : IsPolynomialCurve D (fun t => F (σ.coordinateDilation t y))) (t : ℝ) :
    F (σ.coordinateDilation t y) =
      ∑ k ∈ range (D + 1), t ^ k • radialComponent σ k (jet D F) y := by
  obtain ⟨c, hc⟩ := hy
  have hc' : ∀ s : ℝ, F (σ.coordinateDilation s y) = ∑ k ∈ range (D + 1), s ^ k • c k := hc
  have h := radialComponent_jet_eq σ (D := D) hF y c (C := 0) one_pos
    (fun s _ _ => by simp [hc' s])
  rw [hc' t]
  exact Finset.sum_congr rfl fun k hk => by
    rw [h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

theorem toFunction_taylor_of_isPolynomialCurve {D : ℕ} {F : CoordinateSpace 𝔤 → V}
    (hF : ContDiff ℝ ∞ F)
    (hy : ∀ y, IsPolynomialCurve D (fun t => F (σ.coordinateDilation t y))) :
    toFunction σ D (taylor σ D F) = F := by
  funext y
  have h := coordinateDilation_expansion_of_isPolynomialCurve σ hF (hy y) 1
  rw [coordinateDilation_one] at h
  rw [h, toFunction_apply, ← Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) ^ k •
    radialComponent σ k (jet D F) y)]
  simp [taylor_apply_coe]

theorem iteratedFDeriv_real_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : ℝ → W) (k : ℕ) (t : ℝ) :
    iteratedFDeriv ℝ k G 0 (fun _ => t) = t ^ k • iteratedFDeriv ℝ k G 0 (fun _ => 1) := by
  have e : (fun _ : Fin k => t) = fun i => t • (fun _ : Fin k => (1 : ℝ)) i := by
    funext i
    simp
  rw [e, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem radialComponent_jet_eq_iteratedFDeriv {D : ℕ} {F : CoordinateSpace 𝔤 → V}
    (hF : ContDiff ℝ ∞ F) (y : CoordinateSpace 𝔤) (l : ℕ) (hl : l ≤ D) :
    radialComponent σ l (jet D F) y = ((l ! : ℝ)⁻¹) •
      iteratedFDeriv ℝ l (fun t => F (σ.coordinateDilation t y)) 0 (fun _ => 1) := by
  let G : ℝ → V := fun t => F (σ.coordinateDilation t y)
  have hG : ContDiff ℝ ∞ G :=
    hF.comp (contDiff_coordinateDilation_left σ y)
  obtain ⟨C, hC⟩ := exists_norm_sub_sum_iteratedFDeriv_le hG D
  refine radialComponent_jet_eq σ (D := D) hF y
    (fun k => ((k ! : ℝ)⁻¹) • iteratedFDeriv ℝ k G 0 (fun _ => 1)) (C := C) one_pos
    (fun t ht ht1 => ?_) l hl
  have h := hC t (by rw [Real.norm_eq_abs, abs_of_pos ht]; exact ht1)
  rw [Real.norm_eq_abs, abs_of_pos ht] at h
  have e : ∑ k ∈ range (D + 1), t ^ k • (((k ! : ℝ)⁻¹) • iteratedFDeriv ℝ k G 0 (fun _ => 1)) =
      ∑ k ∈ range (D + 1), ((k ! : ℝ)⁻¹) • iteratedFDeriv ℝ k G 0 (fun _ => t) :=
    Finset.sum_congr rfl fun k _ => by rw [iteratedFDeriv_real_const G k t]; exact smul_comm _ _ _
  rw [e]
  exact h

end B0206.Polynomial
