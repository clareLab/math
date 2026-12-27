module

public import B0172.Stability.Rearrangement
public import B0172.Propeller.Duality

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace

theorem exists_subseq_tendsto_coordinates {c : ℕ → ℕ → ℕ → ℝ} (hc : ∀ m i j, |c m i j| ≤ 1) :
    ∃ c₀ : ℕ → ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i j, Tendsto (fun m ↦ c (φ m) i j) atTop (𝓝 (c₀ i j)) := by
  have hK : IsCompact (Set.univ.pi fun _ : ℕ ↦ Set.univ.pi fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ m, c m ∈ Set.univ.pi fun _ : ℕ ↦ Set.univ.pi fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1 :=
    fun m i _ j _ ↦ abs_le.1 (hc m i j)
  obtain ⟨c₀, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨c₀, φ, hφ, fun i j ↦ ?_⟩
  have h1 := tendsto_pi_nhds.1 hlim i
  exact tendsto_pi_nhds.1 h1 j

theorem tendsto_coordinateVector {c : ℕ → ℕ → ℕ → ℝ} {c₀ : ℕ → ℕ → ℝ}
    (hlim : ∀ i j, Tendsto (fun m ↦ c m i j) atTop (𝓝 (c₀ i j))) (N i : ℕ) :
    Tendsto (fun m ↦ coordinateVector (c m) N i) atTop (𝓝 (coordinateVector c₀ N i)) := by
  have h : Tendsto (fun m ↦ fun j : Fin N ↦ c m i j) atTop (𝓝 fun j : Fin N ↦ c₀ i j) :=
    tendsto_pi_nhds.2 fun j ↦ hlim i j
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h

theorem tendsto_vecCons_coordinateVector {c : ℕ → ℕ → ℕ → ℝ} {c₀ : ℕ → ℕ → ℝ}
    (hlim : ∀ i j, Tendsto (fun m ↦ c m i j) atTop (𝓝 (c₀ i j))) (N : ℕ) :
    Tendsto (fun m ↦ Matrix.vecCons (0 : EuclideanSpace ℝ (Fin N))
      fun i : Fin N ↦ coordinateVector (c m) N i) atTop
      (𝓝 (Matrix.vecCons 0 fun i : Fin N ↦ coordinateVector c₀ N i)) := by
  refine tendsto_pi_nhds.2 fun a ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) a
  · simp only [Matrix.cons_val_zero]
    exact tendsto_const_nhds
  · simp only [Matrix.cons_val_succ]
    exact tendsto_coordinateVector hlim N i

theorem isLimitCoordinates_of_tendsto {c : ℕ → ℕ → ℕ → ℝ} {δ : ℕ → ℝ} {c₀ : ℕ → ℕ → ℝ}
    (hc : ∀ m, IsApproximateCoordinates (c m) (δ m)) (hδ : Tendsto δ atTop (𝓝 0))
    (hlim : ∀ i j, Tendsto (fun m ↦ c m i j) atTop (𝓝 (c₀ i j))) : IsLimitCoordinates c₀ := by
  have hv := tendsto_coordinateVector hlim
  refine ⟨fun i j hij ↦ ?_, fun N ↦ ?_, fun N ↦ ?_, fun N ↦ ?_, fun N i j hij ↦ ?_⟩
  · have h0 : (fun m ↦ c m i j) = fun _ ↦ 0 := funext fun m ↦ (hc m).1 i j hij
    have := hlim i j
    rw [h0] at this
    exact (tendsto_nhds_unique tendsto_const_nhds this).symm
  · have ht : Tendsto (fun m ↦ ∑ i : Fin N, ‖coordinateVector (c m) N i‖ ^ 2) atTop
        (𝓝 (∑ i : Fin N, ‖coordinateVector c₀ N i‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ ↦ ((hv N i).norm).pow 2
    exact le_of_tendsto' ht fun m ↦ (hc m).2.2.1 N
  · have ht : Tendsto (fun m ↦ expectedMaximum (Matrix.vecCons (0 : EuclideanSpace ℝ (Fin N))
        fun i : Fin N ↦ coordinateVector (c m) N i)) atTop
        (𝓝 (expectedMaximum (Matrix.vecCons 0 fun i : Fin N ↦ coordinateVector c₀ N i))) :=
      (continuous_expectedMaximum.tendsto _).comp (tendsto_vecCons_coordinateVector hlim N)
    have hl : Tendsto (fun m ↦ 9 / (8 * Real.pi) - tailBound N - δ m) atTop
        (𝓝 (9 / (8 * Real.pi) - tailBound N - 0)) :=
      tendsto_const_nhds.sub hδ
    rw [sub_zero] at hl
    exact le_of_tendsto_of_tendsto' hl ht fun m ↦ (hc m).2.2.2.1 N
  · have hs : Tendsto (fun m ↦ ∑ i : Fin N, coordinateVector (c m) N i) atTop
        (𝓝 (∑ i : Fin N, coordinateVector c₀ N i)) :=
      tendsto_finsetSum _ fun i _ ↦ hv N i
    have ht : Tendsto (fun m ↦ ‖∑ i : Fin N, coordinateVector (c m) N i‖ ^ 2) atTop
        (𝓝 (‖∑ i : Fin N, coordinateVector c₀ N i‖ ^ 2)) :=
      hs.norm.pow 2
    have hl : Tendsto (fun m ↦ tailBound N + δ m) atTop (𝓝 (tailBound N + 0)) :=
      tendsto_const_nhds.add hδ
    rw [add_zero] at hl
    exact le_of_tendsto_of_tendsto' ht hl fun m ↦ (hc m).2.2.2.2.1 N
  · have ht : Tendsto (fun m ↦ ⟪coordinateVector (c m) N i, coordinateVector (c m) N j⟫) atTop
        (𝓝 ⟪coordinateVector c₀ N i, coordinateVector c₀ N j⟫) :=
      (hv N i).inner (hv N j)
    have hl : Tendsto (fun m ↦ δ m / 2) atTop (𝓝 (0 / 2)) := hδ.div_const 2
    rw [zero_div] at hl
    exact le_of_tendsto_of_tendsto' ht hl fun m ↦ (hc m).2.2.2.2.2 N i j hij

end B0172
