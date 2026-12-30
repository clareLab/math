module

public import B0191.Hyperlinear.CornerCoverage

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} {d : ℕ} {S : Finset G} {U : G → UnitaryMatrix d}
  {r : ComplexMatrix d} {L : List (ComplexMatrix d)} {c γ s κ α : ℝ}

def HasExpandingCorners (S : Finset G) (U : G → UnitaryMatrix d) (k ε B : ℝ) : Prop :=
  ∃ (m : ℕ) (e : Fin m → ComplexMatrix d),
    (∀ i, star (e i) = e i ∧ e i * e i = e i ∧ HasCornerExpansion S U (e i) k) ∧
    (∑ i, normalizedTrace (e i)) ≤ 17 ∧
    (∑ i, commutatorEnergy S U (e i)) ≤ ε ∧
    (∀ X : ComplexMatrix d, (∑ i, ‖matrixVector (X * e i)‖ ^ 2) ≤
      B * ‖matrixVector X‖ ^ 2) ∧
    ∀ X : ComplexMatrix d, ((4 : ℝ) • (1 : ComplexMatrix d) - star X * X).PosSemidef →
      ‖matrixVector X‖ ^ 2 ≤ (∑ i, ‖matrixVector (X * e i)‖ ^ 2) + ε

theorem IsProjectionList.sum_corner_trace (h : IsProjectionList L)
    (hc : 0 ≤ c) (hs : 0 < s) {e : Fin L.length → ComplexMatrix d}
    (he : ∀ i, star (e i) = e i) (he' : ∀ i, e i * e i = e i)
    (hqe : ∀ i, spectralCut s (resolventDifference c L i) * e i = e i) :
    (∑ i, normalizedTrace (e i)) ≤ (L.map fun p => ‖matrixVector p‖ ^ 2).sum := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h.sum_resolventDifference_rank hc)
  have ht : (e i).rank ≤ (resolventDifference c L i).rank := by
    conv_lhs => rw [← hqe i]
    exact (Matrix.rank_mul_le_left _ _).trans
      (rank_cut_le (h.resolventDifference_posSemidef hc i).1 hs)
  rw [normalizedTrace, trace_projection_eq_rank (he i) (he' i)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (Nat.cast_nonneg _)

theorem IsProjectionSequence.expanding_corners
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
    (h₂ : 4 * (D + 34 * γ + (1024 * Real.sqrt (76 * α) / κ + 16384 * α) + 64 / c) ≤ ε) :
    HasExpandingCorners S U (κ / 4096) ε (1 / γ) := by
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
  refine ⟨L.length, e, fun i => ⟨he₁ i, he₂ i, (he i).2.2.2⟩,
    (h.projections.sum_corner_trace hc.le hs' he₁ he₂ he₃).trans ht, ?_, ?_, ?_⟩
  · have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      projection_complement_energy S U (hp i).1 (hp i).2 (he₁ i) (he₂ i) (he₃ i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
    exact hh.trans ((add_le_add (by gcongr) (by gcongr)).trans h₁)
  · intro X
    rw [one_div, inv_mul_eq_div]
    exact (Finset.sum_le_sum fun i _ => projection_mul_sq_le (he₁ i) (he₂ i) (he₃ i) X).trans
      (h.projections.sum_spectralCut_mul hc.le hγ hs.1.le X)
  · intro X hx
    refine (h.projections.norm_coverage hd hc hs' he₁ he₂ he₃ (by norm_num) hx).trans
      (add_le_add_right (le_trans ?_ h₂) _)
    have hm : s * (L.map fun p => ‖matrixVector p‖ ^ 2).sum ≤ 34 * γ := by
      linarith only [mul_le_mul_of_nonneg_left ht hs'.le, hs.2]
    gcongr

end

end B0191
