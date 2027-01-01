module

public import B0206.Base.Carnot.HorizontalBasis
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

namespace B0206.Base

namespace Stratification

open Filter Topology Finset Metric

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)

theorem continuous_coordinateMul_comp {X : Type*} [TopologicalSpace X]
    {f g : X → CoordinateSpace 𝔤} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => σ.coordinateMul (f x) (g x) := by
  have h := σ.continuous_coordinateMul.comp (hf.prodMk hg)
  exact h

theorem continuous_foldl_coordinateMul {X : Type*} [TopologicalSpace X] :
    ∀ (L : List (X → CoordinateSpace 𝔤)) (g : X → CoordinateSpace 𝔤), (∀ f ∈ L, Continuous f) →
      Continuous g → Continuous fun x => coordinateEquiv 𝔤
        ((L.map fun f => (coordinateEquiv 𝔤).symm (f x)).foldl (bchProduct σ.step)
          ((coordinateEquiv 𝔤).symm (g x)))
  | [], g, _, hg => by simpa using hg
  | f :: t, g, hL, hg => by
    have ih := continuous_foldl_coordinateMul t (fun x => σ.coordinateMul (g x) (f x))
      (fun k hk => hL k (List.mem_cons_of_mem _ hk))
      (σ.continuous_coordinateMul_comp hg (hL f (by simp)))
    refine ih.congr fun x => ?_
    simp only [coordinateMul, LinearEquiv.symm_apply_apply, List.map_cons, List.foldl_cons]

noncomputable def horizontalProduct {K : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    CoordinateSpace 𝔤 :=
  coordinateEquiv 𝔤 (σ.groupProduct (List.ofFn fun k => (σ.horizontalEquiv (a k) : 𝔤)))

theorem continuous_horizontalProduct (K : ℕ) :
    Continuous (σ.horizontalProduct (K := K)) := by
  have hc : ∀ k : Fin K, Continuous fun a : Fin K → EuclideanSpace ℝ (Fin σ.horizontalRank) =>
      coordinateEquiv 𝔤 (σ.horizontalEquiv (a k) : 𝔤) := fun k => by
    have hlin : Continuous fun b : EuclideanSpace ℝ (Fin σ.horizontalRank) =>
        coordinateEquiv 𝔤 (σ.horizontalEquiv b : 𝔤) :=
      (((coordinateEquiv 𝔤).toLinearMap ∘ₗ (σ.layer 1).subtype ∘ₗ
        σ.horizontalEquiv.toLinearMap)).continuous_of_finiteDimensional
    exact hlin.comp (continuous_apply k)
  have h := σ.continuous_foldl_coordinateMul
    (List.ofFn fun k => fun a : Fin K → EuclideanSpace ℝ (Fin σ.horizontalRank) =>
      coordinateEquiv 𝔤 (σ.horizontalEquiv (a k) : 𝔤)) (fun _ => 0)
    (fun f hf => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hf
      exact hc k) continuous_const
  refine h.congr fun a => ?_
  simp only [horizontalProduct, groupProduct, List.map_ofFn, map_zero, Function.comp_def,
    LinearEquiv.symm_apply_apply]

theorem polygonLength_ofFn {K : ℕ} (a : Fin K → EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    σ.polygonLength (List.ofFn fun k => σ.horizontalEquiv (a k)) = ∑ k, ‖a k‖ := by
  simp only [polygonLength, List.map_ofFn, Function.comp_def, sqrt_inner_horizontalEquiv,
    List.sum_ofFn]

theorem carnotCaratheodoryDist_horizontalProduct_le {K : ℕ}
    (a : Fin K → EuclideanSpace ℝ (Fin σ.horizontalRank)) :
    σ.coordinateDist 0 (σ.horizontalProduct a) ≤ ∑ k, ‖a k‖ := by
  rw [← σ.polygonLength_ofFn]
  refine σ.carnotCaratheodoryDist_le _ ?_
  simp only [horizontalProduct, LinearEquiv.symm_apply_apply, map_zero, groupProduct,
    List.map_ofFn, Function.comp_def]

theorem exists_horizontalProduct_eq (h2 : 2 ≤ σ.step) (x : CoordinateSpace 𝔤) :
    ∃ (n K : ℕ) (a : Fin K → EuclideanSpace ℝ (Fin σ.horizontalRank)),
      ∑ k, ‖a k‖ ≤ n ∧ σ.horizontalProduct a = x := by
  obtain ⟨v, hv⟩ := σ.exists_polygon h2 0 ((coordinateEquiv 𝔤).symm x)
  refine ⟨⌈σ.polygonLength v⌉₊, v.length, fun k => σ.horizontalEquiv.symm (v.get k), ?_, ?_⟩
  · have h := σ.polygonLength_ofFn (fun k => σ.horizontalEquiv.symm (v.get k))
    simp only [LinearEquiv.apply_symm_apply, List.ofFn_get] at h
    rw [← h]
    exact Nat.le_ceil _
  · have hl : (List.ofFn fun k => ((σ.horizontalEquiv (σ.horizontalEquiv.symm (v.get k)) :
        σ.layer 1) : 𝔤)) = v.map Subtype.val := by
      simp only [LinearEquiv.apply_symm_apply]
      conv_rhs => rw [← List.ofFn_get v, List.map_ofFn]
      rfl
    simp only [horizontalProduct]
    rw [hl, groupProduct, hv, LinearEquiv.apply_symm_apply]

variable (h2 : 2 ≤ σ.step)
include h2

omit [FiniteDimensional ℝ 𝔤] in
theorem carnotCaratheodoryDist_zero_bchProduct_le (a b : 𝔤) :
    carnotCaratheodoryDist σ 0 (bchProduct σ.step a b) ≤
      carnotCaratheodoryDist σ 0 a + carnotCaratheodoryDist σ 0 b := by
  have h := σ.carnotCaratheodoryDist_triangle h2 0 a (bchProduct σ.step a b)
  have e := σ.carnotCaratheodoryDist_bchProduct_left (by omega) a 0 b
  rw [σ.bchProduct_zero_right' (by omega)] at e
  linarith

omit [FiniteDimensional ℝ 𝔤] in
theorem carnotCaratheodoryDist_zero_neg (a : 𝔤) :
    carnotCaratheodoryDist σ 0 (-a) = carnotCaratheodoryDist σ 0 a := by
  have e := σ.carnotCaratheodoryDist_bchProduct_left (by omega) a 0 (-a)
  rw [σ.bchProduct_zero_right' (by omega), σ.bchProduct_neg_right (by omega)] at e
  rw [← e, σ.carnotCaratheodoryDist_comm h2]

omit [FiniteDimensional ℝ 𝔤] in
theorem carnotCaratheodoryDist_eq_zero_bchProduct (x y : 𝔤) :
    carnotCaratheodoryDist σ x y = carnotCaratheodoryDist σ 0 (bchProduct σ.step (-x) y) := by
  rw [← σ.bchProduct_neg_left (by omega) x, σ.carnotCaratheodoryDist_bchProduct_left (by omega)]

omit [FiniteDimensional ℝ 𝔤] in
theorem carnotCaratheodoryDist_zero_dilation {r : ℝ} (hr : 0 < r) (a : 𝔤) :
    carnotCaratheodoryDist σ 0 (σ.dilation r a) = r * carnotCaratheodoryDist σ 0 a := by
  have h := σ.carnotCaratheodoryDist_dilation (by omega) hr 0 a
  rwa [map_zero] at h

theorem coordinateMul_zero_right (u : CoordinateSpace 𝔤) : σ.coordinateMul u 0 = u := by
  rw [coordinateMul, map_zero, σ.bchProduct_zero_right' (by omega),
    LinearEquiv.apply_symm_apply]

theorem exists_nhds_coordinateDist_le :
    ∃ C : ℝ, ∃ W ∈ 𝓝 (0 : CoordinateSpace 𝔤), ∀ x ∈ W, σ.coordinateDist 0 x ≤ C := by
  set f : ℕ × ℕ → Set (CoordinateSpace 𝔤) := fun p =>
    σ.horizontalProduct '' {a : Fin p.2 → EuclideanSpace ℝ (Fin σ.horizontalRank) |
      ∑ k, ‖a k‖ ≤ p.1} with hf
  have hcompact : ∀ p : ℕ × ℕ, IsCompact (f p) := by
    intro p
    refine IsCompact.image ?_ (σ.continuous_horizontalProduct p.2)
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_finsetSum _ fun k _ => (continuous_apply k).norm)
        continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := 0) (r := (p.1 : ℝ))).subset fun a ha => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun k => ?_
    exact le_trans (Finset.single_le_sum (fun k _ => norm_nonneg (a k)) (Finset.mem_univ k)) ha
  have hcover : ⋃ p, f p = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n, K, a, ha, rfl⟩ := σ.exists_horizontalProduct_eq h2 x
    exact Set.mem_iUnion.2 ⟨(n, K), a, ha, rfl⟩
  obtain ⟨⟨n, K⟩, u, hu⟩ := nonempty_interior_of_iUnion_of_closed
    (fun p => (hcompact p).isClosed) hcover
  have hbound : ∀ y ∈ f (n, K), σ.coordinateDist 0 y ≤ n := by
    rintro _ ⟨a, ha, rfl⟩
    exact (σ.carnotCaratheodoryDist_horizontalProduct_le a).trans ha
  refine ⟨2 * n, (fun x => σ.coordinateMul u x) ⁻¹' interior (f (n, K)), ?_, fun x hx => ?_⟩
  · have hcont : Continuous fun x => σ.coordinateMul u x :=
      σ.continuous_coordinateMul_comp continuous_const continuous_id
    refine hcont.continuousAt.preimage_mem_nhds ?_
    show interior (f (n, K)) ∈ 𝓝 (σ.coordinateMul u 0)
    rw [σ.coordinateMul_zero_right h2]
    exact isOpen_interior.mem_nhds hu
  · have hux := hbound _ (interior_subset hx)
    have hu' := hbound _ (interior_subset hu)
    simp only [coordinateDist, map_zero, coordinateMul, LinearEquiv.symm_apply_apply] at hux hu' ⊢
    set U := (coordinateEquiv 𝔤).symm u
    set X := (coordinateEquiv 𝔤).symm x
    have key : X = bchProduct σ.step (-U) (bchProduct σ.step U X) := by
      rw [← σ.bchProduct_assoc, σ.bchProduct_neg_left (by omega),
        σ.bchProduct_zero_left' (by omega)]
    rw [key]
    refine (σ.carnotCaratheodoryDist_zero_bchProduct_le h2 _ _).trans ?_
    rw [σ.carnotCaratheodoryDist_zero_neg h2]
    linarith

theorem tendsto_coordinateDist_zero :
    Tendsto (σ.coordinateDist 0) (𝓝 (0 : CoordinateSpace 𝔤)) (𝓝 0) := by
  obtain ⟨C, W, hW, hC⟩ := σ.exists_nhds_coordinateDist_le h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  set r : ℝ := ε / (2 * (|C| + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hmem : ∀ᶠ x in 𝓝 (0 : CoordinateSpace 𝔤), σ.coordinateDilation r⁻¹ x ∈ W := by
    have h := (σ.coordinateDilation r⁻¹).continuous.tendsto 0
    rw [map_zero] at h
    exact h hW
  filter_upwards [hmem] with x hx
  have hd := hC _ hx
  have hscale : σ.coordinateDist 0 x = r * σ.coordinateDist 0 (σ.coordinateDilation r⁻¹ x) := by
    simp only [coordinateDist, map_zero, coordinateDilation_apply, LinearEquiv.symm_apply_apply]
    rw [← σ.carnotCaratheodoryDist_zero_dilation h2 hr0, σ.dilation_dilation,
      mul_inv_cancel₀ hr0.ne', σ.dilation_one]
  have hnn : 0 ≤ σ.coordinateDist 0 x := σ.carnotCaratheodoryDist_nonneg _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  calc σ.coordinateDist 0 x = r * σ.coordinateDist 0 (σ.coordinateDilation r⁻¹ x) := hscale
    _ ≤ r * |C| := mul_le_mul_of_nonneg_left (hd.trans (le_abs_self C)) hr0.le
    _ < ε := by
      rw [hr]
      have h1 : 0 < |C| + 1 := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]

theorem tendsto_coordinateDist_self (x₀ : CoordinateSpace 𝔤) :
    Tendsto (σ.coordinateDist x₀) (𝓝 x₀) (𝓝 0) := by
  have hcont : Continuous fun x => σ.coordinateMul (-x₀) x :=
    σ.continuous_coordinateMul_comp continuous_const continuous_id
  have h0 : σ.coordinateMul (-x₀) x₀ = 0 := by
    rw [coordinateMul, map_neg, σ.bchProduct_neg_left (by omega), map_zero]
  have ht := hcont.tendsto x₀
  rw [h0] at ht
  refine (σ.tendsto_coordinateDist_zero h2).comp ht |>.congr fun x => ?_
  simp only [Function.comp_apply, coordinateDist, coordinateMul, map_zero, map_neg,
    LinearEquiv.symm_apply_apply]
  exact (σ.carnotCaratheodoryDist_eq_zero_bchProduct h2 _ _).symm

theorem coordinateDist_comm (x y : CoordinateSpace 𝔤) :
    σ.coordinateDist x y = σ.coordinateDist y x :=
  σ.carnotCaratheodoryDist_comm h2 _ _

theorem coordinateDist_triangle (x y z : CoordinateSpace 𝔤) :
    σ.coordinateDist x z ≤ σ.coordinateDist x y + σ.coordinateDist y z :=
  σ.carnotCaratheodoryDist_triangle h2 _ _ _

theorem continuous_coordinateDist :
    Continuous fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 => σ.coordinateDist p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 := (σ.tendsto_coordinateDist_self h2 x₀).comp
    (continuous_fst.tendsto (x₀, y₀))
  have h2' := (σ.tendsto_coordinateDist_self h2 y₀).comp
    (continuous_snd.tendsto (x₀, y₀))
  refine squeeze_zero (g := fun p => σ.coordinateDist x₀ p.1 + σ.coordinateDist y₀ p.2)
    (fun p => dist_nonneg) (fun p => ?_) (by simpa using h1.add h2')
  rw [Real.dist_eq, abs_le]
  have t1 := σ.coordinateDist_triangle h2 p.1 y₀ p.2
  have t2 := σ.coordinateDist_triangle h2 p.1 x₀ y₀
  have t3 := σ.coordinateDist_triangle h2 x₀ p.1 y₀
  have t4 := σ.coordinateDist_triangle h2 p.1 p.2 y₀
  have c1 := σ.coordinateDist_comm h2 p.1 x₀
  have c2 := σ.coordinateDist_comm h2 p.2 y₀
  constructor <;> linarith

end Stratification

end B0206.Base
