module

public import B0167.Subset.ChainBlocks

@[expose] public section

namespace B0167

open Finset Matrix

noncomputable section

variable {n : ℕ} {J : ℕ} {T : ℕ → Matrix (Fin n) (Fin n) ℝ} {m : ℕ} {B : Finset (Fin n)}

def levelExcess (J : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (B : Finset (Fin n))
    (h : ℕ) (ω : Fin (J + 1) → Fin n) : ℝ :=
  blockSum (chainBlocks n J) h
    (fun x => max (levelDensity J T m B (h - 1) x - 2) 0 * chainLaw J T x) ω

theorem levelExcess_nonneg (hT : IsStochasticFrom T J) (h : ℕ) (ω : Fin (J + 1) → Fin n) :
    0 ≤ levelExcess J T m B h ω :=
  blockSum_nonneg (fun x => mul_nonneg (le_max_right _ _) (chainLaw_nonneg J T hT x)) ω

theorem capacity_step_le (hT : IsStochasticFrom T J) {h : ℕ} (h1 : 1 ≤ h) (hJ : h ≤ J)
    (ω : Fin (J + 1) → Fin n) :
    capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω -
        capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (h + 1) ω ≤
      doubleLaw J T ω * (2 * (levelExcess J T m B h ω / blockFactor J T h ω) +
        (if 3 / 2 < levelDensity J T m B h ω then 1 else 0)) := by
  have hs₀ := source_nonneg hT m B
  have hc₀ := doubleLaw_nonneg hT (J := J)
  have hm := (masses_nonneg (Bk := chainBlocks n J) hs₀ hc₀) h
  have e : capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω -
      capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) (h + 1) ω =
      capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω *
        (matchedMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω /
          blockSum (chainBlocks n J) h
            (capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h) ω) := by
    rw [capacityMass_succ]
    ring
  have hμ0 := matchedMass_nonneg (Bk := chainBlocks n J) hs₀ hc₀ h ω
  have hμC : matchedMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω ≤
      blockSum (chainBlocks n J) h
        (capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h) ω :=
    min_le_right _ _
  have hμS : matchedMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω ≤
      blockSum (chainBlocks n J) h
        (sourceMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h) ω :=
    min_le_left _ _
  have hq := div_blockSum_mem hμ0 hμC
  have hc0 := (hm ω).2
  have hcle := capacityMass_le_init (m := m) (B := B) hT h ω
  have hX0 := levelExcess_nonneg (m := m) (B := B) hT h ω
  have hU0 := blockFactor_nonneg hT hJ ω
  have hD0 := hc₀ ω
  have hinv := blockSum_sub_invariant (Bk := chainBlocks n J) hs₀ hc₀ h ω
  rw [blockSum_source_sub_eq hT hJ ω] at hinv
  have hS0 : 0 ≤ blockSum (chainBlocks n J) h
      (sourceMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h) ω :=
    blockSum_nonneg (fun x => (hm x).1) ω
  have hSX : blockSum (chainBlocks n J) h
      (sourceMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h) ω =
      levelExcess J T m B h ω := by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [blockSum_sourceMass_chain hT hJ ω]
    rfl
  have hP : chainLaw J T ω ≤ blockFactor J T h ω := by
    rw [← blockSum_chainLaw_eq hT hJ ω]
    exact le_blockSum (chainLaw_nonneg J T hT) ω
  rw [e]
  generalize capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω = c
    at hc0 hcle ⊢
  generalize matchedMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h ω = μ
    at hμ0 hμC hμS hq ⊢
  generalize blockSum (chainBlocks n J) h
    (capacityMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h) ω = C
    at hμC hq hinv ⊢
  generalize blockSum (chainBlocks n J) h
    (sourceMass (chainBlocks n J) (subsetSource J T m B) (doubleLaw J T) h) ω = S
    at hμS hinv hS0 hSX
  subst hSX
  generalize levelExcess J T m B h ω = X at hX0 hμS hinv hS0 ⊢
  generalize blockFactor J T h ω = U at hU0 hinv hP ⊢
  have hXU : 0 ≤ X / U := div_nonneg hX0 hU0
  by_cases ha : 3 / 2 < levelDensity J T m B h ω
  · rw [ite_eq_left ha]
    have h2 : c * (μ / C) ≤ c := by nlinarith [hq.1]
    nlinarith
  rw [ite_eq_right ha, add_zero]
  push Not at ha
  rcases hU0.eq_or_lt with hU | hUpos
  · have hD : doubleLaw J T ω = 0 := by
      unfold doubleLaw
      have := chainLaw_nonneg J T hT ω
      rw [← hU] at hP
      linarith
    have hc : c = 0 := le_antisymm (hcle.trans hD.le) hc0
    rw [hc, hD]
    simp
  have hC : U / 2 ≤ C := by nlinarith
  have hCpos : 0 < C := lt_of_lt_of_le (by linarith) hC
  have h3 : μ / C ≤ 2 * (X / U) := by
    rw [div_le_iff₀ hCpos]
    have : 2 * (X / U) * C ≥ 2 * (X / U) * (U / 2) :=
      mul_le_mul_of_nonneg_left hC (by linarith [hXU])
    have e2 : 2 * (X / U) * (U / 2) = X := by field_simp
    linarith
  calc c * (μ / C) ≤ doubleLaw J T ω * (μ / C) := mul_le_mul_of_nonneg_right hcle hq.1
    _ ≤ doubleLaw J T ω * (2 * (X / U)) := mul_le_mul_of_nonneg_left h3 hD0

end

end B0167
