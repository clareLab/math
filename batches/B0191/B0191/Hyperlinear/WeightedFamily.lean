module

public import B0191.Hyperlinear.WeightedCorner

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} {d : ℕ} {L : List (ComplexMatrix d)} {c s : ℝ}

theorem IsProjectionList.weighted_sum (h : IsProjectionList L)
    (hc : 0 ≤ c) {e : Fin L.length → ComplexMatrix d}
    (he : ∀ i, star (e i) = e i) (he' : ∀ i, e i * e i = e i) :
    let W := fun i => weightedCorner (e i) (resolventDifference c L i)
    (1 - ∑ i, star (W i) * W i).PosSemidef := by
  let W := fun i => weightedCorner (e i) (resolventDifference c L i)
  have ht (i) : (resolventDifference c L i - star (W i) * W i).PosSemidef := by
    unfold W
    rw [weightedCorner_complement (he i) (he' i) (h.resolventDifference_posSemidef hc i)]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hs (t : Finset (Fin L.length)) :
      (∑ i ∈ t, (resolventDifference c L i - star (W i) * W i)).PosSemidef := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
    | insert i t hi ih => rw [Finset.sum_insert hi]; exact (ht i).add ih
  have hh := hs Finset.univ
  rw [Finset.sum_sub_distrib, sum_resolventDifference] at hh
  have h₀ := (resolvent_posDef (h.posSemidef.smul hc)).posSemidef.add hh
  rw [← add_sub_assoc, add_sub_cancel] at h₀
  exact h₀

theorem IsProjectionList.weighted_trace (h : IsProjectionList L)
    (hd : 0 < d) (hc : 0 < c) (hs : 0 < s) {e : Fin L.length → ComplexMatrix d}
    (he : ∀ i, star (e i) = e i) (he' : ∀ i, e i * e i = e i)
    (hqe : ∀ i, spectralCut s (resolventDifference c L i) * e i = e i) :
    let W := fun i => weightedCorner (e i) (resolventDifference c L i)
    normalizedTrace (1 - ∑ i, star (W i) * W i) ≤
      (∑ i, (normalizedTrace (spectralCut s (resolventDifference c L i)) -
        normalizedTrace (e i))) + s * (L.map fun p => ‖matrixVector p‖ ^ 2).sum +
        ‖matrixVector (upperSpectralProjection (resolvent L.sum))‖ ^ 2 + 64 / c := by
  let D := resolventDifference c L
  let W := fun i => weightedCorner (e i) (D i)
  have hb (i) : normalizedTrace (D i - star (W i) * W i) ≤
      normalizedTrace (spectralCut s (D i)) - normalizedTrace (e i) +
        s * ((D i).rank / (d : ℝ)) := by
    have hh := h.resolventDifference_posSemidef hc.le i
    unfold W D
    rw [weightedCorner_complement (he i) (he' i) hh, normalizedTrace_star_mul]
    exact weightedCorner_loss (he i) (he' i) hh (h.resolventDifference_le_one hc.le i) hs (hqe i)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [← normalizedTrace_finset_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at ht
  unfold D at ht
  rw [sum_resolventDifference, normalizedTrace_sub, normalizedTrace_sub] at ht
  dsimp only
  rw [normalizedTrace_sub]
  unfold W D at *
  linarith only [ht, normalizedTrace_scaled_resolvent h.posSemidef hd hc,
    mul_le_mul_of_nonneg_left (h.sum_resolventDifference_rank hc.le) hs.le]

theorem IsProjectionList.weighted_energy (h : IsProjectionList L)
    (S : Finset G) (U : G → UnitaryMatrix d)
    (hc : 0 ≤ c) (hs : 0 < s) {e : Fin L.length → ComplexMatrix d}
    (he : ∀ i, star (e i) = e i) (he' : ∀ i, e i * e i = e i)
    (hqe : ∀ i, spectralCut s (resolventDifference c L i) * e i = e i) :
    (∑ i, commutatorEnergy S U (weightedCorner (e i) (resolventDifference c L i))) ≤
      2 * c * (L.map (commutatorEnergy S U)).sum / s +
        3 * s * (L.map fun p => ‖matrixVector p‖ ^ 2).sum +
        2 * (∑ i, (normalizedTrace (spectralCut s (resolventDifference c L i)) -
          normalizedTrace (e i))) := by
  refine (Finset.sum_le_sum fun i _ => weightedCorner_energy S U (he i) (he' i)
    (h.resolventDifference_posSemidef hc i) (h.resolventDifference_le_one hc i) hs (hqe i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_div, sum_resolventDifference_map c L (commutatorEnergy S U)]
  exact add_le_add_left (add_le_add (div_le_div_of_nonneg_right
    (energy_resolventDifferences S U hc h) hs.le) (mul_le_mul_of_nonneg_left
      (h.sum_resolventDifference_rank hc) (by positivity))) _

end

end B0191
