module

public import B0191.Hyperlinear.ResolventTraceBound
public import B0191.Statements.Estimates

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A : ComplexMatrix d} {ι : Type*} [Fintype ι]

theorem resolvent_trace_bound_of_differential (ha : A.PosSemidef)
    (L : ι → ComplexMatrix d)
    (hq : (1 - ∑ i, star (L i) * L i).PosSemidef)
    (hp : (1 - ∑ i, L i * star (L i)).PosSemidef)
    {ε : ℝ} (h : resolventDifferential A ((∑ i, L i * A * star (L i)) - A) ≤ ε) :
    let B := ∑ i, L i * A * star (L i)
    let C := resolventCommutator A
    (∑ i, normalizedTrace (C (L i) * (1 + A) * star (C (L i)))) ≤
      ε + 2 * normalizedTrace (A - B) := by
  let B := ∑ i, L i * A * star (L i)
  have he : star (resolvent A) = resolvent A := (resolvent_posDef ha).isHermitian
  change resolventDifferential A (B - A) ≤ ε at h
  rw [resolventDifferential, normalizedTrace_conjugate, he, mul_sub,
    normalizedTrace_sub, normalizedTrace_sub] at h
  refine (resolvent_trace_bound ha L hq hp).trans ?_
  change normalizedTrace ((1 - resolvent A * resolvent A) * (A - B)) ≤ _
  rw [sub_mul, one_mul, mul_sub, normalizedTrace_sub, normalizedTrace_sub, normalizedTrace_sub]
  unfold B at *
  linarith only [h]

theorem completelyPositiveResolventBound : Statements.CompletelyPositiveResolventBound := by
  intro d hd A ha m L hq hp
  have hh := resolvent_trace_bound ha L hq hp
  dsimp only [normalizedTrace] at hh
  rw [← Finset.sum_div] at hh
  exact (div_le_div_iff_of_pos_right (show (0 : ℝ) < d by exact_mod_cast hd)).mp hh

end

end B0191
