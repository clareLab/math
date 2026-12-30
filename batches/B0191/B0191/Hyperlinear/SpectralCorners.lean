module

public import B0191.Hyperlinear.ResolventFamily

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {G : Type} {d : ℕ} {S : Finset G} {U : G → UnitaryMatrix d}
  {r : ComplexMatrix d} {L : List (ComplexMatrix d)} {c γ s κ α : ℝ}

theorem IsProjectionList.resolventDifference_rank (h : IsProjectionList L)
    (hc : 0 ≤ c) (i : Fin L.length) :
    (resolventDifference c L i).rank ≤ (L.get i).rank := by
  rw [List.get_eq_getElem]
  exact rank_resolventDifferences Matrix.PosSemidef.zero hc h i.val i.isLt

theorem IsProjectionList.sum_projectionError (h : IsProjectionList L)
    (S : Finset G) (U : G → UnitaryMatrix d) (r : ComplexMatrix d)
    (hk : 0 < κ) (hc : 0 < c) (hγ : 0 < γ) (hs : γ ≤ s) :
    let Q := fun i => spectralCut s (resolventDifference c L i)
    (∑ i, projectionError S U κ r (L.take i.val).sum (Q i)) ≤
      4 * (∑ i, commutatorEnergy S U (Q i)) +
      2 * κ * ((L.map fun p => ‖matrixVector p‖ ^ 2).sum / (c * γ)) +
      18 * (1 + 5 * κ) * (‖matrixVector (1 - r)‖ ^ 2 / γ) := by
  dsimp only [projectionError]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left (h.sum_spectralCut_prefix hc hγ hs) (by positivity)) _)
    (mul_le_mul_of_nonneg_left (h.sum_spectralCut_mul hc.le hγ hs _) (by positivity))

theorem IsProjectionSequence.exists_spectral_corners
    (h : IsProjectionSequence (commutatorEnergy S U) r 0 κ α L)
    (hd : 0 < d) (hr : star r = r) (hr' : r * r = r)
    (hk : 0 < κ) (hc : 0 < c) (hγ : 0 < γ) (hs : γ ≤ s) :
    let Q := fun i => spectralCut s (resolventDifference c L i)
    ∃ e : Fin L.length → ComplexMatrix d,
      (∀ i, star (e i) = e i ∧ e i * e i = e i ∧ Q i * e i = e i ∧
        HasCornerExpansion S U (e i) (κ / 4096)) ∧
      κ * (∑ i, (normalizedTrace (Q i) - normalizedTrace (e i))) ≤
        4096 * (4 * (∑ i, commutatorEnergy S U (Q i)) +
          2 * κ * ((L.map fun p => ‖matrixVector p‖ ^ 2).sum / (c * γ)) +
          18 * (1 + 5 * κ) * (‖matrixVector (1 - r)‖ ^ 2 / γ)) := by
  let Q := fun i => spectralCut s (resolventDifference c L i)
  have hp (i) : star (Q i) = Q i ∧ Q i * Q i = Q i := Spectral.cut_projection _ _
  have hl (i) : (Q i).rank ≤ (L.get i).rank :=
    (rank_cut_le (h.projections.resolventDifference_posSemidef hc.le i).1
      (hγ.trans_le hs)).trans (h.projections.resolventDifference_rank hc.le i)
  choose e he he' hqe hb hg using fun i => (h.get i).exists_corner
    (h.projections.posSemidef_take i.val) hk hr hr' (hp i).1 (hp i).2 (hl i) hd
  refine ⟨e, fun i => ⟨he i, he' i, hqe i, hg i⟩, ?_⟩
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.projections.sum_projectionError S U r hk hc hγ hs)
    (by norm_num)

theorem IsProjectionList.spectralCut_energy (h : IsProjectionList L)
    (S : Finset G) (U : G → UnitaryMatrix d) (hd : 0 < d) (hc : 0 ≤ c)
    (hγ : 0 < γ) :
    ∃ s ∈ Set.Ioc γ (2 * γ),
      (∑ i, commutatorEnergy S U (spectralCut s (resolventDifference c L i))) ≤
        Real.sqrt (c / γ * (L.map (commutatorEnergy S U)).sum) / γ := by
  obtain ⟨s, hs, _, _, _, he⟩ := exists_resolvent_cuts S U hd hc h hγ
  refine ⟨s, hs, ?_⟩
  rw [sum_resolventDifference_map c L (fun x => commutatorEnergy S U (spectralCut s x))]
  rwa [List.map_map] at he

end

end B0191
