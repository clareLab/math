module

public import B0206.Embedding.Target
public import Mathlib.Topology.Metrizable.Basic

@[expose] public section

namespace B0206.Embedding

noncomputable section

open B0206 B0206.Base B0206.Statements Filter
  Topology TopologicalSpace

theorem exists_countable_pullback {A M : Type} [PseudoMetricSpace M] [SeparableSpace M]
    (f : A → M) :
    ∃ D : Set A, D.Countable ∧ ∀ x (ε : ℝ), 0 < ε → ∃ y ∈ D, dist (f x) (f y) < ε := by
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense M
  let c : M → ℕ → Set A := fun q n =>
    {a | ∃ h : ∃ b, dist (f b) q < 1 / ((n : ℝ) + 1), a = Classical.choose h}
  refine ⟨⋃ q ∈ Q, ⋃ n : ℕ, c q n, hQc.biUnion fun q _ => Set.countable_iUnion fun n => ?_,
    fun x ε hε => ?_⟩
  · refine Set.Subsingleton.countable fun a ha b hb => ?_
    obtain ⟨h, rfl⟩ := ha
    obtain ⟨h', rfl⟩ := hb
    rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨q, hq, hxq⟩ := hQd.exists_dist_lt (f x) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  have h : ∃ b, dist (f b) q < 1 / ((n : ℝ) + 1) := ⟨x, hxq⟩
  refine ⟨Classical.choose h, Set.mem_biUnion hq (Set.mem_iUnion.2 ⟨n, h, rfl⟩), ?_⟩
  have h1 := Classical.choose_spec h
  have h2 : 2 / ε < (n : ℝ) + 1 := by linarith
  have h3 : 2 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hn1]
    rw [div_lt_iff₀ hε] at h2
    linarith
  calc dist (f x) (f (Classical.choose h)) ≤ dist (f x) q + dist q (f (Classical.choose h)) :=
        dist_triangle _ _ _
    _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
        rw [dist_comm q]
        exact add_lt_add hxq h1
    _ = 2 / ((n : ℝ) + 1) := by ring
    _ < ε := h3

theorem exists_countable_dense_carnot (hAbel : Auxiliary.AbelianCarnotEuclidean) {𝔤 : Type}
    [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤) :
    ∃ D : Set 𝔤, D.Countable ∧ ∀ x (ε : ℝ), 0 < ε → ∃ y ∈ D, carnotCaratheodoryDist σ x y < ε := by
  by_cases h2 : 2 ≤ σ.step
  · obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense (CoordinateSpace 𝔤)
    let e := coordinateEquiv 𝔤
    refine ⟨e.symm '' Q, hQc.image _, fun x ε hε => ?_⟩
    have ht := σ.tendsto_coordinateDist_self h2 (e x)
    have hev : ∀ᶠ z in 𝓝 (e x), σ.coordinateDist (e x) z < ε := ht (gt_mem_nhds hε)
    obtain ⟨t, hts, hto, hxt⟩ := mem_nhds_iff.1 hev
    obtain ⟨q, hqQ, hqt⟩ := hQd.exists_mem_open hto ⟨e x, hxt⟩
    refine ⟨e.symm q, Set.mem_image_of_mem _ hqQ, ?_⟩
    have := hts hqt
    simpa [Stratification.coordinateDist, e] using this
  · have h1 : σ.step = 1 := by have := step_ne_zero σ; omega
    obtain ⟨h, f, -, hf⟩ := hAbel 𝔤 σ h1
    obtain ⟨D, hD, hdense⟩ := exists_countable_pullback f
    refine ⟨D, hD, fun x ε hε => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hdense x ε hε
    exact ⟨y, hy, by rw [hf, ← dist_eq_norm]; exact hxy⟩

theorem euclidean_cast {m m' : ℕ} (h : m = m') :
    ∃ L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m'), ∀ v, ‖L v‖ = ‖v‖ := by
  subst h
  exact ⟨LinearMap.id, fun v => rfl⟩

theorem localEuclideanLE_submodule {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) {n : ℕ} {D : ℝ} (h : LocalEuclideanLE X n D) :
    LocalEuclideanLE W n D := by
  intro F h1 hn
  let e : F ≃ₗ[ℝ] F.map W.subtype := Submodule.equivMapOfInjective W.subtype W.injective_subtype F
  have hr : Module.finrank ℝ (F.map W.subtype) = Module.finrank ℝ F := e.finrank_eq.symm
  obtain ⟨T, hT⟩ := h (F.map W.subtype) (hr ▸ h1) (hr ▸ hn)
  obtain ⟨L, hL⟩ := euclidean_cast hr
  have hnorm : ∀ x : F, ‖e x‖ = ‖x‖ := by
    intro x
    rw [← Submodule.norm_coe, Submodule.coe_equivMapOfInjective_apply, ← Submodule.norm_coe,
      ← Submodule.norm_coe]
    rfl
  refine ⟨L ∘ₗ T ∘ₗ e.toLinearMap, fun x => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hL]
  rw [← hnorm x]
  exact hT (e x)

theorem rademacherMean_submodule {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) {n : ℕ} (x : Fin n → W) :
    rademacherMean x = rademacherMean (fun i => (x i : X)) := by
  simp only [rademacherMean, ← Submodule.norm_coe, Submodule.coe_sum, Submodule.coe_smul]

theorem typeConst_submodule {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) {a T : ℝ} (h : TypeConst X a T) : TypeConst W a T := by
  intro n x
  rw [rademacherMean_submodule]
  simpa only [← Submodule.norm_coe] using h n (fun i => (x i : X))

theorem cotypeConst_submodule {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) {b C : ℝ} (h : CotypeConst X b C) : CotypeConst W b C := by
  intro n x
  rw [rademacherMean_submodule]
  simpa only [← Submodule.norm_coe] using h n (fun i => (x i : X))

theorem spanInherits (hAbel : Auxiliary.AbelianCarnotEuclidean) {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Φ : CarnotMaps X)
    (hΦ : ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
      (σ : Stratification 𝔤), IsCarnotEmbedding4 σ (Φ 𝔤 σ)) :
    SpanInherits X Φ := by
  intro K _ 𝔤 _ _ _ σ X'
  have hsep : ∀ k, IsSeparable (Set.range (Φ (𝔤 k) (σ k))) := by
    intro k
    obtain ⟨D, hD, hdense⟩ := exists_countable_dense_carnot hAbel (σ k)
    refine ((hD.image (Φ (𝔤 k) (σ k))).isSeparable.closure).mono ?_
    rintro _ ⟨x, rfl⟩
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := hdense x (ε / 4) (by positivity)
    obtain ⟨c, -, hc⟩ := hΦ (𝔤 k) (σ k)
    refine ⟨Φ (𝔤 k) (σ k) y, Set.mem_image_of_mem _ hy, ?_⟩
    rw [dist_eq_norm]
    linarith [(hc x y).2]
  refine ⟨?_, fun k x => ?_, fun n D h => localEuclideanLE_submodule X' h,
    fun a T h => typeConst_submodule X' h, fun b C h => cotypeConst_submodule X' h⟩
  · have hs : IsSeparable (X' : Set X) := by
      change IsSeparable ((Submodule.span ℝ (⋃ k, Set.range (Φ (𝔤 k) (σ k)))).topologicalClosure :
        Set X)
      rw [Submodule.topologicalClosure_coe]
      exact (IsSeparable.iUnion hsep).span.closure
    exact hs.separableSpace
  · exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_iUnion.2 ⟨k, Set.mem_range_self x⟩))

end

end B0206.Embedding
