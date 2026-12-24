module

public import B0082.Cone.CATZero
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace B0082

open Real
open scoped NNReal

variable {Y : Type*} (δ : Y → Y → ℝ)

noncomputable abbrev coneUnitBallPseudoMetric (h0 : ∀ p, δ p p = 0) (hs : ∀ p q, δ p q = δ q p)
    (ht : ∀ p q r, δ p r ≤ δ p q + δ q r) : PseudoMetricSpace {y : ℝ≥0 × Y // y.1 ≤ 1} where
  dist a b := euclideanConeDist δ a.1 b.1
  dist_self a := euclideanConeDist_self δ h0 a.1
  dist_comm a b := euclideanConeDist_comm δ hs a.1 b.1
  dist_triangle a b c := euclideanConeDist_triangle δ h0 hs ht a.1 b.1 c.1

theorem euclideanConeDist_apex_left (p : Y) (y : ℝ≥0 × Y) :
    euclideanConeDist δ (0, p) y = y.1 := by
  show √(((0 : ℝ≥0) : ℝ) ^ 2 + (y.1 : ℝ) ^ 2 -
    2 * ((0 : ℝ≥0) : ℝ) * y.1 * Real.cos (min π (δ p y.2))) = y.1
  simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    mul_zero, zero_mul, sub_zero]
  exact Real.sqrt_sq (NNReal.coe_nonneg _)

theorem radius_le_one_of_geodesic (hs : ∀ p q, δ p q = δ q p)
    (hcat : IsCATZero (euclideanConeDist δ)) {y z : ℝ≥0 × Y} (hy : (y.1 : ℝ) ≤ 1)
    (hz : (z.1 : ℝ) ≤ 1) {γ : ℝ → ℝ≥0 × Y} (hγ : IsGeodesicPath (euclideanConeDist δ) y z γ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ((γ t).1 : ℝ) ≤ 1 := by
  obtain ⟨η, hη⟩ := hcat.2.2.2.1 y (0, y.2)
  have h := hcat.2.2.2.2 y (0, y.2) z η γ hη hγ 1 ⟨zero_le_one, le_rfl⟩ t ht
  rw [hη.2.1, euclideanConeDist_apex_left, euclideanConeDist_comm δ hs y (0, y.2),
    euclideanConeDist_apex_left, euclideanConeDist_apex_left] at h
  have hr := NNReal.coe_nonneg (γ t).1
  have hy0 := NNReal.coe_nonneg y.1
  have hz0 := NNReal.coe_nonneg z.1
  have hb := sq_nonneg (euclideanConeDist δ y z)
  have h1 : ((γ t).1 : ℝ) ^ 2 ≤ 1 := by
    have e1 : (y.1 : ℝ) ^ 2 ≤ 1 := by nlinarith
    have e2 : (z.1 : ℝ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  nlinarith

theorem isCATZero_coneUnitBall (h0 : ∀ p, δ p p = 0) (hs : ∀ p q, δ p q = δ q p)
    (ht : ∀ p q r, δ p r ≤ δ p q + δ q r) (hcat : IsCATZero (euclideanConeDist δ)) :
    IsCATZero fun a b : {y : ℝ≥0 × Y // y.1 ≤ 1} => euclideanConeDist δ a.1 b.1 := by
  refine ⟨fun a => euclideanConeDist_self δ h0 a.1, fun a b => euclideanConeDist_comm δ hs a.1 b.1,
    fun a b c => euclideanConeDist_triangle δ h0 hs ht a.1 b.1 c.1, fun a b => ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := hcat.2.2.2.1 a.1 b.1
    have hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 ≤ 1 := fun t htt =>
      radius_le_one_of_geodesic δ hs hcat (NNReal.coe_le_coe.mpr a.2)
        (NNReal.coe_le_coe.mpr b.2) hγ htt
    classical
    refine ⟨fun t => if htt : t ∈ Set.Icc (0 : ℝ) 1 then ⟨γ t, hr t htt⟩ else a, ?_, ?_, ?_⟩
    · beta_reduce
      rw [dite_eq_left (Set.left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))]
      exact Subtype.ext hγ.1
    · beta_reduce
      rw [dite_eq_left (Set.right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))]
      exact Subtype.ext hγ.2.1
    · intro s hss t htt
      beta_reduce
      rw [dite_eq_left hss, dite_eq_left htt]
      exact hγ.2.2 s hss t htt
  · intro x y z γ η hγ hη s hs' t ht'
    have lift : ∀ {u v : {y : ℝ≥0 × Y // y.1 ≤ 1}} {ζ : ℝ → {y : ℝ≥0 × Y // y.1 ≤ 1}},
        IsGeodesicPath (fun a b : {y : ℝ≥0 × Y // y.1 ≤ 1} => euclideanConeDist δ a.1 b.1) u v ζ →
          IsGeodesicPath (euclideanConeDist δ) u.1 v.1 fun r => (ζ r).1 :=
      fun hζ => ⟨congrArg Subtype.val hζ.1, congrArg Subtype.val hζ.2.1, hζ.2.2⟩
    exact hcat.2.2.2.2 x.1 y.1 z.1 _ _ (lift hγ) (lift hη) s hs' t ht'

theorem isCATZero_separationQuotient {B : Type*} [PseudoMetricSpace B]
    (h : IsCATZero (dist : B → B → ℝ)) :
    IsCATZero (dist : SeparationQuotient B → SeparationQuotient B → ℝ) := by
  let out := Function.surjInv (SeparationQuotient.surjective_mk (X := B))
  have hout : ∀ a, SeparationQuotient.mk (out a) = a :=
    Function.surjInv_eq (SeparationQuotient.surjective_mk (X := B))
  have hd : ∀ a b, dist (out a) (out b) = dist a b := by
    intro a b
    rw [← SeparationQuotient.dist_mk, hout, hout]
  refine ⟨fun a => dist_self a, fun a b => dist_comm a b, fun a b c => dist_triangle a b c,
    fun a b => ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := h.2.2.2.1 (out a) (out b)
    refine ⟨fun t => SeparationQuotient.mk (γ t), ?_, ?_, fun s hs t ht => ?_⟩
    · show SeparationQuotient.mk (γ 0) = a
      rw [hγ.1, hout]
    · show SeparationQuotient.mk (γ 1) = b
      rw [hγ.2.1, hout]
    · show dist (SeparationQuotient.mk (γ s)) (SeparationQuotient.mk (γ t)) = _
      rw [SeparationQuotient.dist_mk, hγ.2.2 s hs t ht, hd]
  · intro x y z γ η hγ hη s hs t ht
    have lift : ∀ {u v : SeparationQuotient B} {ζ : ℝ → SeparationQuotient B},
        IsGeodesicPath dist u v ζ → IsGeodesicPath dist (out u) (out v) fun r => out (ζ r) := by
      intro u v ζ hζ
      refine ⟨?_, ?_, fun s hs t ht => ?_⟩
      · show out (ζ 0) = out u
        rw [hζ.1]
      · show out (ζ 1) = out v
        rw [hζ.2.1]
      · show dist (out (ζ s)) (out (ζ t)) = |s - t| * dist (out u) (out v)
        rw [hd, hd, hζ.2.2 s hs t ht]
    have := h.2.2.2.2 (out x) (out y) (out z) _ _ (lift hγ) (lift hη) s hs t ht
    simp only [hd] at this
    exact this

end B0082
