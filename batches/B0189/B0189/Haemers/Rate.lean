module

public import B0189.Haemers.Degeneration
public import B0189.Haemers.PowerBounds

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G : Graph} {m n h : ℕ}

theorem classicalCode_le_independenceNumber
    (hf : ClassicalCohomomorphism (edgeless m) G) :
    m ≤ independenceNumber ClassicalCohomomorphism G := by
  have hb : BddAbove {j | ClassicalCohomomorphism (edgeless j) G} :=
    (bddAbove_entanglementAssisted G).mono fun _ hj =>
      entanglementAssisted_of_quantum (quantumCohomomorphism_of_classical hj)
  exact le_csSup hb hf

theorem le_relativeCapacity_of_code {C : Graph} {k : ℕ} (hk : 0 < k) (hc : 0 < C.n)
    (hf : ClassicalCohomomorphism (edgeless m) (strongProduct (strongPower G k) C)) :
    (m : ℝ) ≤ relativeCapacity ClassicalCohomomorphism haemersBound G ^ k * haemersBound C := by
  let S : Set ℝ := {x | ∃ (n : ℕ) (D : Graph), 0 < n ∧ 0 < D.n ∧
    x = ((independenceNumber ClassicalCohomomorphism (strongProduct (strongPower G n) D) : ℝ) /
      haemersBound D) ^ (n : ℝ)⁻¹}
  have hs := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  have hb : BddAbove S := by
    refine ⟨fractionalHaemersBound ℂ G, ?_⟩
    rintro _ ⟨j, D, hj, hD, rfl⟩
    have hu := independenceNumber_le_spectralPoint hs hs (strongProduct (strongPower G j) D)
    rw [hs.2.2.1, spectralPoint_strongPower hs] at hu
    have hpos := one_pos.trans_le (one_le_haemersBound hD)
    have hle := (div_le_iff₀ hpos).mpr (hu.trans (mul_le_mul_of_nonneg_left
      (fractionalHaemersBound_le_haemersBound D)
      (pow_nonneg (fractionalHaemersBound_nonneg _ _) j)))
    exact (Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (j : ℝ)⁻¹)).trans_eq
      (Real.pow_rpow_inv_natCast (fractionalHaemersBound_nonneg ℂ G) hj.ne')
  let a := independenceNumber ClassicalCohomomorphism (strongProduct (strongPower G k) C)
  have he : ((a : ℝ) / haemersBound C) ^ (k : ℝ)⁻¹ ≤
      relativeCapacity ClassicalCohomomorphism haemersBound G :=
    le_csSup hb ⟨k, C, hk, hc, rfl⟩
  have hpos := one_pos.trans_le (one_le_haemersBound hc)
  have hn : 0 ≤ (a : ℝ) / haemersBound C := by positivity
  have hl := pow_le_pow_left₀ (Real.rpow_nonneg hn _) he k
  rw [Real.rpow_inv_natCast_pow hn hk.ne'] at hl
  have hm : (m : ℝ) ≤ a := by exact_mod_cast classicalCode_le_independenceNumber hf
  exact hm.trans ((div_le_iff₀ hpos).mp hl)

theorem linear_le_pow (h k : ℕ) : h * (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sq_nonneg (k : ℝ))]

theorem auxiliaryGraphs : AuxiliaryGraphs := by
  intro G n m h hn hm hd
  refine ⟨?_, auxiliaryGraph_of_degeneration hd⟩
  let b := relativeCapacity ClassicalCohomomorphism haemersBound G
  have hb : 0 ≤ b := by
    obtain ⟨C, hc, _, hf, _⟩ := auxiliaryGraph_of_degeneration hd 1
    have hp : 0 < C.n := by rw [hc, pow_one]; exact hm
    have he := le_relativeCapacity_of_code one_pos hp hf
    simp only [pow_one] at he
    have hc' := one_pos.trans_le (one_le_haemersBound hp)
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans he) hc'
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))]
  refine le_of_pow_le_mul_pow (c := (h : ℝ)) (mul_nonneg hb (Nat.cast_nonneg n)) ?_
  intro k hk
  obtain ⟨C, hc, hu, hf, _⟩ := auxiliaryGraph_of_degeneration hd k
  have hp : 0 < C.n := by rw [hc]; positivity
  have he := le_relativeCapacity_of_code hk hp hf
  rw [Nat.cast_pow] at he
  calc
    (m : ℝ) ^ k ≤ b ^ k * haemersBound C := he
    _ ≤ b ^ k * (((k : ℝ) + 1) ^ h * (n : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left (hu.trans
        (mul_le_mul_of_nonneg_right (linear_le_pow h k) (by positivity))) (by positivity)
    _ = _ := by rw [Real.rpow_natCast, mul_pow]; ring

end B0189

end
