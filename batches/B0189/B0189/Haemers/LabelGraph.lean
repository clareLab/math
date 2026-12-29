module

public import B0189.Haemers.PartialCapacity
public import B0189.Haemers.SingleMeasurement
public import B0189.Haemers.RelativeSeparation

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G H : Graph}

def HasLabelledMeasurement (G H : Graph) (f : Fin H.n → Fin G.n) : Prop :=
  ∃ (P : Fin G.n → Fin H.n → Matrix (Fin 6) (Fin 6) ℂ) (x : Fin G.n),
    IsMeasurementFamily G H P ∧ (∀ i y, P i y ≠ 0 → f y = i) ∧
    (∀ i, i ≠ x → ∀ y, IsIdempotentElem (P i y)) ∧
    ∃ e : Fin 4 ↪ Fin H.n, (∀ y, P x y ≠ 0 ↔ y ∈ Set.range e) ∧
      ∀ i, P x (e i) * P x (e i) = (3 / 4 : ℂ) • P x (e i)

theorem code_on_labelGraph {f : Fin H.n → Fin G.n} (h : HasLabelledMeasurement G H f) :
    HasFourOutcomeMeasurement G H ∧
      HasFourOutcomeMeasurement (edgeless G.n) (labelGraph G H f) := by
  obtain ⟨P, x, ⟨hp, hs, ho⟩, hf, he⟩ := h
  refine ⟨⟨P, x, ⟨hp, hs, ho⟩, he⟩, P, x, ⟨hp, hs, ?_⟩, he⟩
  intro i j y z hij hyz
  by_cases h₁ : P i y = 0
  · rw [h₁, zero_mul]
  by_cases h₂ : P j z = 0
  · rw [h₂, mul_zero]
  have hi := hf i y h₁
  have hj := hf j z h₂
  rcases hyz with h | ⟨h, h'⟩
  · exact (hij (hi.symm.trans (h.trans hj))).elim
  · rw [hi, hj] at h
    exact ho _ _ _ _ h h'

theorem independenceSeparation_of_relativeCapacity (hG : G.n = 9630) (hH : H.n = 27494)
    {f : Fin H.n → Fin G.n} (h : HasLabelledMeasurement G H f)
    (hh : haemersBound H = 5)
    (hr : haemersBound H < relativeCapacity ClassicalCohomomorphism haemersBound G) :
    IndependenceSeparation := by
  let L := labelGraph G H f
  have he : HasFourOutcomeMeasurement (edgeless G.n) L := (code_on_labelGraph h).2
  have hc : ClassicalCohomomorphism L (edgeless G.n) :=
    ⟨f, fun i j hij h => hij (Or.inl h)⟩
  have ht := tracialPackingNumber_lt_of_relativeCapacity (G := G) (H := H) f hr
  change tracialPackingNumber L < G.n at ht
  rw [hG] at he hc ht
  have hu : tracialPackingNumber L < 9630 := by exact_mod_cast ht
  have hv := independenceNumbers_of_packing (n := 9629) he hc ht
  have hf := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hle := hf.2.2.2 _ _ hc
  rw [fractionalHaemersBound_edgeless, Nat.cast_ofNat] at hle
  have hlo : 9630 ≤ fractionalHaemersBound ℂ L := by
    obtain ⟨P, x, hP, hx, _⟩ := he
    simpa using singleMeasurementBound L 9630 6 (by decide) P hP (Or.inr ⟨x, hx⟩)
  have hl := commutingQuantumIndependenceNumber_le_tracialPackingNumber L
  rw [hv.2.2.2, Nat.cast_ofNat] at hl
  have hb := tracialPackingNumber_le_of_relativeCapacity (G := G) (H := H) f
    ((haemersBound_nonneg H).trans_lt hr)
  rw [hG, hh] at hb
  refine ⟨L, hH, he, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hle.antisymm hlo, hl, hu,
    G, H, hG, hH, (code_on_labelGraph h).1, hh, hh.ge.trans_lt hr, ?_⟩
  norm_num at hb
  exact hb

theorem separations_of_labelledMeasurement (hG : G.n = 9630) (hH : H.n = 27494)
    {f : Fin H.n → Fin G.n} (h : HasLabelledMeasurement G H f)
    (hh : haemersBound H ≤ 5) (ha : ClassicalCohomomorphism (edgeless 5) H)
    {n m k : ℕ} (hn : 0 < n) (hm : 5 * n < m) (hd : IsFittingPencilDegeneration G n m k) :
    HaemersSeparation ∧ SpectrumSeparation ∧ IndependenceSeparation ∧ CapacitySeparation := by
  obtain ⟨he, hs, hc⟩ := separations_of_degeneration hG hH (code_on_labelGraph h).1 hh ha hn hm hd
  have hf := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hl := hf.2.2.2 _ _ ha
  rw [fractionalHaemersBound_edgeless, Nat.cast_ofNat] at hl
  have heq := hh.antisymm (hl.trans (fractionalHaemersBound_le_haemersBound H))
  refine ⟨he, hs, independenceSeparation_of_relativeCapacity hG hH h heq ?_, hc⟩
  refine lt_of_le_of_lt hh (lt_of_lt_of_le ?_ (auxiliaryGraphs G n m k hn (by omega) hd).1)
  rw [lt_div_iff₀ (by positivity : 0 < (n : ℝ))]
  exact_mod_cast hm

end B0189

end
