module

public import B0189.Spectrum.CapacityMinimum
public import B0189.Haemers.RankRatios

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G H : Graph}

theorem capacitySeparation_of_relativeCapacity (hH : 0 < H.n)
    (hGH : MaximallyEntangledInDimension 6 G H)
    (hr : haemersBound H < relativeCapacity ClassicalCohomomorphism haemersBound G) :
    CapacitySeparation := by
  obtain ⟨x, ⟨k, C, hk, hc, rfl⟩, hx⟩ := exists_lt_of_lt_csSup
    (relativeValues_nonempty ClassicalCohomomorphism haemersBound G) hr
  let Z := strongProduct (strongPower H k) C
  let T := strongProduct (strongPower G k) C
  let s := independenceNumber ClassicalCohomomorphism T
  have hf := independenceNumber_mem_of_bounds le_rfl
    (classical_le_quantum.trans quantum_le_idempotent) T
  have hi := maximallyEntangledInDimension_of_classical one_pos
    (show ClassicalCohomomorphism C C from ⟨id, fun _ _ => id⟩)
  have he : MaximallyEntangledInDimension (6 ^ k) (edgeless s) Z := by
    simpa only [mul_one] using ((hGH.power k).tensor hi).comp_classical hf
  have hp : 0 < Z.n := by
    simp only [Z, strongProduct, ofRelation, Fintype.card_prod, Fintype.card_fin, order_strongPower]
    positivity
  refine capacitySeparation_of_code hk hp he ?_
  have hpos := one_pos.trans_le (one_le_haemersBound hc)
  have hlt := pow_lt_pow_left₀ hx (haemersBound_nonneg H) hk.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne', lt_div_iff₀ hpos] at hlt
  exact ((haemersBound_strongProduct_le _ _).trans
    (mul_le_mul_of_nonneg_right (haemersBound_strongPower_le H k) hpos.le)).trans_lt hlt

theorem separations_of_relativeCapacity (hG : G.n = 9630) (hH : H.n = 27494)
    (hGH : HasFourOutcomeMeasurement G H)
    (hh : haemersBound H ≤ 5) (ha : ClassicalCohomomorphism (edgeless 5) H)
    (hb : 5 < fittingRate G Set.univ)
    (hr : 5 < relativeCapacity ClassicalCohomomorphism haemersBound G) :
    HaemersSeparation ∧ SpectrumSeparation ∧ CapacitySeparation := by
  have hf := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hG' := hr.trans_le (relativeCapacity_le_spectralPoint hf hf
    fractionalHaemersBound_le_haemersBound G)
  have hl := hf.2.2.2 _ _ ha
  rw [fractionalHaemersBound_edgeless, Nat.cast_ofNat] at hl
  have hu := fractionalHaemersBound_le_haemersBound H
  have he := (hu.trans hh).antisymm hl
  have hα : independenceNumber ClassicalCohomomorphism H = 5 := by
    have hle := (independenceNumber_le_spectralPoint hf hf H).trans he.le
    exact Nat.le_antisymm (by exact_mod_cast hle) (classicalCode_le_independenceNumber ha)
  have hm : MaximallyEntangledInDimension 6 G H := by
    obtain ⟨P, _, hP, _⟩ := hGH
    exact ⟨by decide, P, hP⟩
  have hs := entanglementAssisted_of_maximallyEntangled ⟨6, hm⟩
  have hgap := he.le.trans_lt hG'
  refine ⟨⟨G, H, hG, hH, hGH, hr, hs, not_quantum_of_lt hgap, hb, ?_, he,
    hh.antisymm (hl.trans hu),
    hα, fun l j hq => ?_⟩, spectrumSeparation_of_lt hs hgap,
    capacitySeparation_of_relativeCapacity (by omega) hm (hh.trans_lt hr)⟩
  · refine csSup_le (show (FittingPencil.ratios G).Nonempty from ⟨0, Or.inl rfl⟩) ?_
    rintro _ (rfl | ⟨p, q, k, hp, hq, _, hd, rfl⟩)
    · exact fractionalHaemersBound_nonneg _ _
    · exact (auxiliaryGraphs G p q k hp hq hd).1.trans
        (relativeCapacity_le_spectralPoint hf hf fractionalHaemersBound_le_haemersBound G)
  simpa only [he] using power_le_of_idempotent (by rw [he]; norm_num) hq

theorem separations_of_degeneration (hG : G.n = 9630) (hH : H.n = 27494)
    (hGH : HasFourOutcomeMeasurement G H)
    (hh : haemersBound H ≤ 5) (ha : ClassicalCohomomorphism (edgeless 5) H)
    {n m h : ℕ} (hn : 0 < n) (hm : 5 * n < m) (hd : IsFittingPencilDegeneration G n m h) :
    HaemersSeparation ∧ SpectrumSeparation ∧ CapacitySeparation := by
  refine separations_of_relativeCapacity hG hH hGH hh ha ?_ ?_
  · have hb : BddAbove (FittingPencil.ratios G) :=
      ⟨_, FittingPencil.upper_bound (FittingPencil.order_mem G)⟩
    refine lt_of_lt_of_le ?_ (le_csSup hb
      (Or.inr ⟨n, m, h, hn, by omega, Set.mem_univ _, hd, rfl⟩))
    rw [lt_div_iff₀ (by positivity : 0 < (n : ℝ))]
    exact_mod_cast hm
  refine lt_of_lt_of_le ?_ (auxiliaryGraphs G n m h hn (by omega) hd).1
  rw [lt_div_iff₀ (by positivity : 0 < (n : ℝ))]
  exact_mod_cast hm

end B0189

end
