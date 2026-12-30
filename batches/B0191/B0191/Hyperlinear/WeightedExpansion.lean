module

public import B0191.Hyperlinear.WeightedFamily

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} {d : ℕ} {S : Finset G} {U : G → UnitaryMatrix d}
  {r : ComplexMatrix d} {L : List (ComplexMatrix d)} {c γ κ α : ℝ}

structure CornerFamily (S : Finset G) (U : G → UnitaryMatrix d) (k ε : ℝ) where
  size : ℕ
  p : Fin size → ComplexMatrix d
  W : Fin size → ComplexMatrix d
  selfAdjoint : ∀ i, star (p i) = p i
  idempotent : ∀ i, p i * p i = p i
  supported : ∀ i, p i * W i = W i
  expansion : ∀ i, HasCornerExpansion S U (p i) k
  dimension : (∑ i, normalizedTrace (p i)) ≤ 17
  energy : (∑ i, commutatorEnergy S U (p i)) ≤ ε
  contraction : (1 - ∑ i, star (W i) * W i).PosSemidef
  defect : normalizedTrace (1 - ∑ i, star (W i) * W i) ≤ ε
  commutator : (∑ i, commutatorEnergy S U (W i)) ≤ ε

theorem IsProjectionSequence.exists_cornerFamily
    (h : IsProjectionSequence (commutatorEnergy S U) r 0 κ α L)
    (hd : 0 < d) (hr : star r = r) (hr' : r * r = r) (hk : 0 < κ)
    (hc : 0 < c) (hγ : 0 < γ) (hb : ‖matrixVector (1 - r)‖ ^ 2 ≤ α)
    (ht : (L.map fun p => ‖matrixVector p‖ ^ 2).sum ≤ 17)
    (hu : (L.map (commutatorEnergy S U)).sum ≤ 34 * α)
    (hv : ‖matrixVector (upperSpectralProjection (resolvent L.sum))‖ ^ 2 ≤
      1024 * Real.sqrt (76 * α) / κ + 16384 * α)
    {ε E D : ℝ} (hE : Real.sqrt (c / γ * (34 * α)) / γ ≤ E)
    (hD : 4096 * (4 * E + 2 * κ * (17 / (c * γ)) +
      18 * (1 + 5 * κ) * (α / γ)) / κ ≤ D)
    (h₁ : 2 * E + 2 * D ≤ ε)
    (h₂ : D + 34 * γ + (1024 * Real.sqrt (76 * α) / κ + 16384 * α) + 64 / c ≤ ε)
    (h₃ : 2 * c * (34 * α) / γ + 102 * γ + 2 * D ≤ ε) :
    Nonempty (CornerFamily S U (κ / 4096) ε) := by
  obtain ⟨s, hs, hq⟩ := h.projections.spectralCut_energy S U hd hc.le hγ
  let Q := fun i => spectralCut s (resolventDifference c L i)
  have hp (i) : star (Q i) = Q i ∧ Q i * Q i = Q i := Spectral.cut_projection _ _
  have hq' : (∑ i, commutatorEnergy S U (Q i)) ≤ E := by
    refine hq.trans (le_trans ?_ hE)
    gcongr
  obtain ⟨e, he, hl⟩ := h.exists_spectral_corners hd hr hr' hk hc hγ hs.1.le
  have he₁ i := (he i).1
  have he₂ i := (he i).2.1
  have he₃ i := (he i).2.2.1
  have hs' := hγ.trans hs.1
  have hle : (∑ i, (normalizedTrace (Q i) - normalizedTrace (e i))) ≤ D := by
    refine le_trans ?_ hD
    rw [le_div_iff₀ hk, mul_comm]
    refine hl.trans ?_
    gcongr
  have hm : s * (L.map fun p => ‖matrixVector p‖ ^ 2).sum ≤ 34 * γ := by
    linarith only [mul_le_mul_of_nonneg_left ht hs'.le, hs.2]
  refine ⟨⟨L.length, e, fun i => weightedCorner (e i) (resolventDifference c L i),
    he₁, he₂, fun i => weightedCorner_range (he₂ i) _, fun i => (he i).2.2.2,
    (h.projections.sum_corner_trace hc.le hs' he₁ he₂ he₃).trans ht, ?_,
    h.projections.weighted_sum hc.le he₁ he₂, ?_, ?_⟩⟩
  · have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      projection_complement_energy S U (hp i).1 (hp i).2 (he₁ i) (he₂ i) (he₃ i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
    exact hh.trans ((add_le_add (by gcongr) (by gcongr)).trans h₁)
  · refine (h.projections.weighted_trace hd hc hs' he₁ he₂ he₃).trans (le_trans ?_ h₂)
    exact add_le_add_left (add_le_add (add_le_add hle hm) hv) _
  · refine (h.projections.weighted_energy S U hc.le hs' he₁ he₂ he₃).trans (le_trans ?_ h₃)
    have ha : 0 ≤ α := (sq_nonneg _).trans hb
    have hh : 2 * c * (L.map (commutatorEnergy S U)).sum / s ≤ 2 * c * (34 * α) / γ :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) hs'.le).trans
        (div_le_div_of_nonneg_left (by positivity) hγ hs.1.le)
    exact add_le_add (add_le_add hh (by linarith only [hm]))
      (mul_le_mul_of_nonneg_left hle (by norm_num))

end

end B0191
