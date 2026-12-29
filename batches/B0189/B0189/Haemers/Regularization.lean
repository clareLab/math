module

public import B0189.Haemers.RelativeSeparation

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Filter Topology

variable {G : Graph} {n m k : ℕ}

theorem relativeCapacity_power (G : Graph) (k : ℕ) :
    relativeCapacity ClassicalCohomomorphism haemersBound (strongPower G k) =
      relativeCapacity ClassicalCohomomorphism haemersBound G ^ k := by
  have he (H) := relativeCapacity_eq_classical H ClassicalCohomomorphism haemersBound
    (Or.inl rfl) (Or.inr rfl)
  rw [he, he]
  obtain ⟨φ, hφ, hle, hv⟩ := (relativeHaemers G).1.1
  obtain ⟨ψ, hψ, hu, hw⟩ := (relativeHaemers (strongPower G k)).1.1
  apply le_antisymm
  · have hh := relativeCapacity_le_spectralPoint hφ hφ hle (strongPower G k)
    rwa [spectralPoint_strongPower hφ, ← hv] at hh
  · rw [hw, spectralPoint_strongPower hψ, hv]
    exact pow_le_pow_left₀ (spectralPoint_nonneg hφ G)
      (hv.ge.trans (relativeCapacity_le_spectralPoint hψ hψ hu G)) k

def fittingRates (G : Graph) (E : Set ℕ) : Set ℝ :=
  {x | ∃ k n m h : ℕ, 0 < k ∧ 0 < n ∧ 0 < m ∧ h ∈ E ∧
    IsFittingPencilDegeneration (strongPower G k) n m h ∧ x = ((m : ℝ) / n) ^ (k : ℝ)⁻¹}

theorem le_relativeCapacity_of_rate {E : Set ℕ} {x : ℝ} (hx : x ∈ fittingRates G E) :
    x ≤ relativeCapacity ClassicalCohomomorphism haemersBound G := by
  obtain ⟨k, n, m, h, hk, hn, hm, _, hd, rfl⟩ := hx
  have hb := (auxiliaryGraphs _ n m h hn hm hd).1
  rw [relativeCapacity_power] at hb
  have hpos := relativeCapacity_nonneg le_rfl (classical_le_quantum.trans quantum_le_idempotent)
    fractionalHaemersBound_le_haemersBound G
  exact (Real.rpow_le_rpow (by positivity) hb (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast hpos hk.ne')

theorem le_of_upperBounds_fittingRates {E : Set ℕ} (hE : 0 ∈ E)
    {b : ℝ} (hb : b ∈ upperBounds (fittingRates G E)) (hG : 0 < G.n) :
    relativeCapacity ClassicalCohomomorphism haemersBound G ≤ b := by
  rw [relativeCapacity_eq_classical G ClassicalCohomomorphism haemersBound (Or.inl rfl)
    (Or.inr rfl)]
  have he (k : ℕ) (H : Graph) (hk : 0 < k) (hc : 0 < H.n) :
      let m := independenceNumber ClassicalCohomomorphism (strongProduct (strongPower G k) H)
      0 < m ∧ ∀ t : ℕ, 0 < t →
        ∀ M : Matrix (Fin H.n × Fin t) (Fin H.n × Fin t) ℂ, IsFittingMatrix H t M →
          ((m : ℝ) / ((M.rank : ℝ) / t)) ^ (k : ℝ)⁻¹ ≤ b := by
    intro m
    let T := strongProduct (strongPower G k) H
    have ht : 0 < T.n := by
      simp only [T, strongProduct, ofRelation, Fintype.card_prod, Fintype.card_fin,
        order_strongPower]
      positivity
    have hm : 0 < m := classicalCode_le_independenceNumber
      (show ClassicalCohomomorphism (edgeless 1) T from
        ⟨fun _ => ⟨0, ht⟩, fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim⟩)
    refine ⟨hm, fun t hpos M hM => ?_⟩
    have hu := classical_le_quantum.trans quantum_le_idempotent
    have hf := hu _ _ (independenceNumber_mem_of_bounds le_rfl hu T)
    obtain ⟨d, hd, hx⟩ := fittingPencilDegeneration_of_code (G := strongPower G k) (H := H) hf hM
    have hr := rank_pos_of_fit hc hpos hM
    refine hb ⟨k, M.rank * d, m * (t * d), 0, hk, by positivity, by positivity, hE, hx, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    congr 1
    field_simp
  have hb' : 0 ≤ b := by
    have h := (he 1 (edgeless 1) one_pos one_pos).2 1 one_pos 1 (isFittingMatrix_one _ _)
    exact le_trans (by positivity) h
  refine csSup_le (relativeValues_nonempty _ _ _) ?_
  rintro _ ⟨k, C, hk, hc, rfl⟩
  have hs := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hp := one_pos.trans_le (one_le_spectralPoint hs hc)
  let m := independenceNumber ClassicalCohomomorphism (strongProduct (strongPower G k) C)
  have hl : (m : ℝ) ≤ b ^ k * fractionalHaemersBound ℂ C := by
    refine le_mul_csInf (fractionalHaemersValues_nonempty ℂ C) (pow_nonneg hb' k) ?_
    rintro _ ⟨t, ht, M, hM, rfl⟩
    have hr := rank_pos_of_fit hc ht hM
    have hx := (he k C hk hc).2 t ht M hM
    have hw := pow_le_pow_left₀ (by positivity) hx k
    rwa [Real.rpow_inv_natCast_pow (by positivity) hk.ne', div_le_iff₀ (by positivity)] at hw
  exact (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hp).mpr hl)
    (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans_eq (Real.pow_rpow_inv_natCast hb' hk.ne')

theorem fittingRates_isLUB (G : Graph) (hG : 0 < G.n) {E : Set ℕ} (hE : 0 ∈ E) :
    IsLUB (fittingRates G E) (relativeCapacity ClassicalCohomomorphism haemersBound G) :=
  ⟨fun _ hx => le_relativeCapacity_of_rate hx,
    fun _ hb => le_of_upperBounds_fittingRates hE hb hG⟩

end B0189

end
