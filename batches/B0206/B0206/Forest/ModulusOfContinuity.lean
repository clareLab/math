module

public import B0206.Forest.Packing
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

namespace B0206.Forest

open B0206.Base Filter Topology

theorem exists_modulus_sum {X E : Type} [NormedAddCommGroup X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type} [Fintype ι] {C : Set X} (hC : IsCompact C) (F : ι → X → E)
    (hF : ∀ ν, Continuous (F ν)) :
    ∃ δ > 0, ∀ (a : ι → ℝ) (T : ℝ), 0 ≤ T → (∀ x ∈ C, ‖∑ ν, a ν • F ν x‖ ≤ T) →
      ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ < δ → ‖∑ ν, a ν • F ν x - ∑ ν, a ν • F ν y‖ ≤ T / 2 := by
  classical
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  set f : ι → BoundedContinuousFunction C E := fun ν =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => F ν x, (hF ν).comp continuous_subtype_val⟩
  set Λ : (ι → ℝ) →ₗ[ℝ] BoundedContinuousFunction C E :=
    ∑ ν, (LinearMap.proj ν).smulRight (f ν)
  have hΛ : ∀ a (x : C), Λ a x = ∑ ν, a ν • F ν x := by
    intro a x
    simp [Λ, f]
  set R := LinearMap.range Λ
  set b := Module.finBasis ℝ R
  set φ : Fin (Module.finrank ℝ R) → R →L[ℝ] ℝ := fun k =>
    LinearMap.toContinuousLinearMap (b.coord k)
  set c : ℝ := ∑ k, ‖φ k‖ + 1
  have hc : 0 < c := by positivity
  have hε : 0 < 1 / (2 * c) := by positivity
  have hU : ∀ k, ∀ᶠ p in uniformity C,
      dist ((b k : BoundedContinuousFunction C E) p.1) ((b k : BoundedContinuousFunction C E) p.2)
        < 1 / (2 * c) := fun k =>
    (CompactSpace.uniformContinuous_of_continuous (b k : BoundedContinuousFunction C E).continuous)
      (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.1 (eventually_all.2 hU)
  refine ⟨δ, hδ, fun a T hT haT x hx y hy hxy => ?_⟩
  set g : R := ⟨Λ a, LinearMap.mem_range_self Λ a⟩
  have hg : ‖(g : BoundedContinuousFunction C E)‖ ≤ T :=
    (BoundedContinuousFunction.norm_le hT).2 fun z => by
      rw [show (g : BoundedContinuousFunction C E) = Λ a from rfl, hΛ]
      exact haT z z.2
  have hsum : (g : BoundedContinuousFunction C E) =
      ∑ k, b.repr g k • (b k : BoundedContinuousFunction C E) := by
    have h := congrArg Subtype.val (b.sum_repr g)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul] at h
    exact h.symm
  have hxy' : dist (⟨x, hx⟩ : C) ⟨y, hy⟩ < δ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact hxy
  have hk := hδU hxy'
  have e : ∑ ν, a ν • F ν x - ∑ ν, a ν • F ν y =
      ∑ k, b.repr g k • ((b k : BoundedContinuousFunction C E) ⟨x, hx⟩ -
        (b k : BoundedContinuousFunction C E) ⟨y, hy⟩) := by
    rw [← hΛ a ⟨x, hx⟩, ← hΛ a ⟨y, hy⟩, show Λ a = (g : BoundedContinuousFunction C E) from rfl,
      hsum]
    simp [smul_sub, Finset.sum_sub_distrib]
  rw [e]
  have hrepr : ∀ k, |b.repr g k| ≤ ‖φ k‖ * ‖(g : BoundedContinuousFunction C E)‖ := by
    intro k
    have := (φ k).le_opNorm g
    rw [Real.norm_eq_abs] at this
    simpa [φ, Module.Basis.coord_apply] using this
  calc ‖∑ k, b.repr g k • ((b k : BoundedContinuousFunction C E) ⟨x, hx⟩ -
          (b k : BoundedContinuousFunction C E) ⟨y, hy⟩)‖
      ≤ ∑ k, ‖b.repr g k • ((b k : BoundedContinuousFunction C E) ⟨x, hx⟩ -
          (b k : BoundedContinuousFunction C E) ⟨y, hy⟩)‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖φ k‖ * T * (1 / (2 * c)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        have h1 := hk k
        rw [dist_eq_norm] at h1
        calc |b.repr g k| * ‖(b k : BoundedContinuousFunction C E) ⟨x, hx⟩ -
              (b k : BoundedContinuousFunction C E) ⟨y, hy⟩‖
            ≤ (‖φ k‖ * T) * (1 / (2 * c)) :=
              mul_le_mul ((hrepr k).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg (φ k))))
                h1.le (norm_nonneg _) (by positivity)
          _ = ‖φ k‖ * T * (1 / (2 * c)) := rfl
    _ = (∑ k, ‖φ k‖) * T / (2 * c) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring
    _ ≤ T / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (∑ k, ‖φ k‖) ≤ c := by simp [c]
        nlinarith

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
  (h2 : 2 ≤ σ.step)
include h2

theorem exists_coordinateDist_lt_imp_norm_lt {C : Set (CoordinateSpace 𝔤)} (hC : IsCompact C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ x ∈ C, ∀ y ∈ C, σ.coordinateDist x y < η → ‖x - y‖ < δ := by
  set K := (C ×ˢ C) ∩ {p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 | δ ≤ ‖p.1 - p.2‖}
  have hK : IsCompact K :=
    (hC.prod hC).inter_right (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx y hy _ => ?_⟩
    by_contra hxy
    have : (x, y) ∈ K := ⟨⟨hx, hy⟩, not_lt.1 hxy⟩
    rw [he] at this
    exact this
  · have hcont : ContinuousOn (fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 =>
        σ.coordinateDist p.1 p.2) K := (σ.continuous_coordinateDist h2).continuousOn
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hcont
    have hpne : p.1 ≠ p.2 := fun h => by
      have := hp.2
      simp only [Set.mem_ofPred_eq, h, sub_self, norm_zero] at this
      linarith
    have hpos : 0 < σ.coordinateDist p.1 p.2 :=
      σ.carnotCaratheodoryDist_pos h2 fun h => hpne ((coordinateEquiv 𝔤).symm.injective h)
    refine ⟨σ.coordinateDist p.1 p.2, hpos, fun x hx y hy hxy => ?_⟩
    by_contra hn
    have hmem : (x, y) ∈ K := ⟨⟨hx, hy⟩, not_lt.1 hn⟩
    exact absurd (hmin hmem) (not_le.2 hxy)

end B0206.Forest
