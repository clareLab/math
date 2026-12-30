module

public import B0191.Hyperlinear.SpectralRemainder

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {L : List (ComplexMatrix d)} {c s b : ℝ} {X : ComplexMatrix d}

theorem IsProjectionList.resolventDifference_le_one (h : IsProjectionList L)
    (hc : 0 ≤ c) (i : Fin L.length) :
    (1 - resolventDifference c L i).PosSemidef := by
  rw [resolventDifference, getElem_resolventDifferences _ _ _ _ i.isLt,
    zero_add, zero_add, sub_sub_eq_add_sub, add_sub_right_comm]
  exact (one_sub_resolvent ((h.posSemidef_take _).smul hc)).add
    (resolvent_posDef ((h.posSemidef_take _).smul hc)).posSemidef

theorem IsProjectionList.sum_resolventDifference_rank (h : IsProjectionList L)
    (hc : 0 ≤ c) :
    (∑ i, ((resolventDifference c L i).rank : ℝ) / d) ≤
      (L.map fun p => ‖matrixVector p‖ ^ 2).sum := by
  let g (p : ComplexMatrix d) := ‖matrixVector p‖ ^ 2
  have he : (∑ i, g (L.get i)) = (L.map g).sum := by
    rw [← Fin.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  refine le_trans ?_ he.le
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := h _ (List.get_mem L i)
  unfold g
  rw [matrixVector_projection_sq_rank hp.1 hp.2]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (h.resolventDifference_rank hc i))
    (Nat.cast_nonneg _)

theorem IsProjectionList.trace_coverage (h : IsProjectionList L)
    (hd : 0 < d) (hc : 0 < c) (hs : 0 < s) {e : Fin L.length → ComplexMatrix d}
    (he : ∀ i, star (e i) = e i) (he' : ∀ i, e i * e i = e i)
    (hqe : ∀ i, spectralCut s (resolventDifference c L i) * e i = e i)
    (hb : 0 ≤ b) (hx : X.PosSemidef) (hx' : (b • (1 : ComplexMatrix d) - X).PosSemidef) :
    normalizedTrace X ≤ (∑ i, normalizedTrace (X * e i)) +
      b * ((∑ i, (normalizedTrace (spectralCut s (resolventDifference c L i)) -
        normalizedTrace (e i))) + s * (L.map fun p => ‖matrixVector p‖ ^ 2).sum +
        ‖matrixVector (upperSpectralProjection (resolvent L.sum))‖ ^ 2 + 64 / c) := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    normalizedTrace_spectralCut_loss (h.resolventDifference_posSemidef hc.le i)
      (h.resolventDifference_le_one hc.le i) hs hx hx' (he i) (he' i) (hqe i)
  rw [← normalizedTrace_finset_sum, ← Finset.mul_sum, sum_resolventDifference,
    mul_sub, mul_one, normalizedTrace_sub, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  have hu := (normalizedTrace_mul_upper hx'
    (resolvent_posDef (h.posSemidef.smul hc.le)).posSemidef).trans
      (mul_le_mul_of_nonneg_left (normalizedTrace_scaled_resolvent h.posSemidef hd hc) hb)
  have hv := mul_le_mul_of_nonneg_left (h.sum_resolventDifference_rank hc.le) (mul_nonneg hb hs.le)
  linarith only [ht, hu, hv]

theorem IsProjectionList.norm_coverage (h : IsProjectionList L)
    (hd : 0 < d) (hc : 0 < c) (hs : 0 < s) {e : Fin L.length → ComplexMatrix d}
    (he : ∀ i, star (e i) = e i) (he' : ∀ i, e i * e i = e i)
    (hqe : ∀ i, spectralCut s (resolventDifference c L i) * e i = e i)
    (hb : 0 ≤ b) (hx : (b • (1 : ComplexMatrix d) - star X * X).PosSemidef) :
    ‖matrixVector X‖ ^ 2 ≤ (∑ i, ‖matrixVector (X * e i)‖ ^ 2) +
      b * ((∑ i, (normalizedTrace (spectralCut s (resolventDifference c L i)) -
        normalizedTrace (e i))) + s * (L.map fun p => ‖matrixVector p‖ ^ 2).sum +
        ‖matrixVector (upperSpectralProjection (resolvent L.sum))‖ ^ 2 + 64 / c) := by
  have hh : (star X * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have ht := h.trace_coverage hd hc hs he he' hqe hb hh hx
  simpa only [normalizedTrace_star_mul, normalizedTrace_mul_projection (he _) (he' _)] using ht

end

end B0191
