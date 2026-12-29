module

public import B0174.Rational.BlockHypothesis
public import B0174.Rational.Cauchy

@[expose] public section

namespace B0174

open Matrix Module B0038 Statements

noncomputable section

theorem gradedHypothesis_of_injective {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']
    (S : V' →ₗ[k] V) (hS : Function.Injective S) (hdim : finrank k V' = finrank k V)
    (B : Fin 5 → Module.End k V) (B' : Fin 5 → Module.End k V')
    (hSB : ∀ i, S ∘ₗ B' i = B i ∘ₗ S) (γ c₁ : ℝ)
    (hH : ∀ W : Submodule k V,
      ((min (finrank k W) (finrank k V - finrank k W) : ℕ) : ℝ) / 2 ≤
        (defect (B 4) W : ℝ) + γ * (defect (B 1) W + defect (B 2) W + defect (B 3) W) + c₁)
    (W' : Submodule k V') :
    ((min (finrank k W') (finrank k V' - finrank k W') : ℕ) : ℝ) / 2 ≤
      (defect (B' 4) W' : ℝ) + γ * (defect (B' 1) W' + defect (B' 2) W' + defect (B' 3) W') +
        c₁ := by
  have hdef : ∀ i, defect (B' i) W' = defect (B i) (W'.map S) := by
    intro i
    rw [← expansion_eq_defect, ← expansion_eq_defect]
    unfold expansion
    have e : (W' ⊔ W'.map (B' i)).map S = W'.map S ⊔ (W'.map S).map (B i) := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hSB i, Submodule.map_comp]
    rw [← finrank_map_of_injective S hS (W' ⊔ W'.map (B' i)), e,
      finrank_map_of_injective S hS W']
  have h := hH (W'.map S)
  rw [finrank_map_of_injective S hS W', ← hdim] at h
  rw [hdef 1, hdef 2, hdef 3, hdef 4]
  exact h

variable {p : ℕ} [Fact p.Prime] {s : ℕ}

theorem planeBlock_hblock (hs2 : 2 ≤ s) (hs : s < p)
    (W : Submodule ℂ (Fin s × Fin (planeDim p) → ℂ)) :
    ∃ I : Finset (Fin s), (symDim W (blockSpan I) : ℝ) ≤
      4 * (9 * 39600 ^ 2) * (defect (toLin' (planeBlockRep s (elemA p))) W +
        defect (toLin' (planeBlockRep s (cycB p))) W + defect (toLin' (powerBlockRep s)) W : ℝ) +
        2 * 0 := by
  obtain ⟨hd1, hd2⟩ := planeBlockReps_distinct (p := p) hs2
  have hsum : ∀ f : Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ → ℝ,
      ∑ B ∈ ({planeBlockRep s (elemA p), planeBlockRep s (cycB p), powerBlockRep s} :
        Finset (Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ)), f B =
        f (planeBlockRep s (elemA p)) + f (planeBlockRep s (cycB p)) + f (powerBlockRep s) := by
    intro f
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton, add_assoc]
  have hblockDiag : ∀ M : Fin s → Matrix (Fin (planeDim p)) (Fin (planeDim p)) ℂ,
      (∀ i, M i * (M i)ᴴ = 1) → (∀ i, (M i)ᴴ * M i = 1) →
      blockDiag M ∈ unitary _ ∧ ∀ i j a b, i ≠ j → blockDiag M (i, a) (j, b) = 0 := by
    intro M h1 h2
    refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, fun i j a b hij => ?_⟩
    · rw [Matrix.star_eq_conjTranspose]
      exact blockDiag_unitary' M h2
    · rw [Matrix.star_eq_conjTranspose]
      exact blockDiag_unitary M h1
    · simp [blockDiag, hij]
  obtain ⟨I, hI⟩ := blockLemma s (planeDim p) (9 * 39600 ^ 2) 0 (by positivity) le_rfl
    {planeBlockRep s (elemA p), planeBlockRep s (cycB p), powerBlockRep s}
    (by
      intro B hB
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · exact hblockDiag _ (fun _ => planeRep_mul_conjTranspose _)
          (fun _ => conjTranspose_planeRep_mul _)
      · exact hblockDiag _ (fun _ => planeRep_mul_conjTranspose _)
          (fun _ => conjTranspose_planeRep_mul _)
      · exact hblockDiag _ (fun _ => planeRep_mul_conjTranspose _)
          (fun _ => conjTranspose_planeRep_mul _))
    (by
      intro P _ _
      rw [hsum, add_zero]
      exact planeBlock_spectral hs P)
    W
  refine ⟨I, ?_⟩
  rw [hsum] at hI
  simp only [expansion_eq_defect] at hI
  exact hI

theorem card_filter_lt_fin {s h : ℕ} (hh : h ≤ s) :
    (Finset.univ.filter fun i : Fin s => (i : ℕ) < h).card = h := by
  have e : (Finset.univ.filter fun i : Fin s => (i : ℕ) < h) =
      (Finset.range h).attachFin (fun i hi => by rw [Finset.mem_range] at hi; omega) := by
    ext i
    simp
  rw [e, Finset.card_attachFin, Finset.card_range]

theorem card_filter_ge_fin {s h : ℕ} (_hh : h ≤ s) :
    (Finset.univ.filter fun i : Fin s => h ≤ (i : ℕ)).card = s - h := by
  have e : (Finset.univ.filter fun i : Fin s => h ≤ (i : ℕ)) =
      (Finset.Ico h s).attachFin (fun i hi => by rw [Finset.mem_Ico] at hi; omega) := by
    ext i
    simp
  rw [e, Finset.card_attachFin, Nat.card_Ico]

theorem cauchy_hcross {m h : ℕ} (hs : s = 2 * h) (I : Finset (Fin s)) :
    m * min (I.filter fun i : Fin s => (i : ℕ) < h).card
        (h - (I.filter fun i : Fin s => h ≤ (i : ℕ)).card) ≤
      defect (toLin' (scalarTensor (n := m) (cauchyMat ℂ h s))) (blockSpan I) ∧
    m * min (I.filter fun i : Fin s => h ≤ (i : ℕ)).card
        (h - (I.filter fun i : Fin s => (i : ℕ) < h).card) ≤
      defect (toLin' (scalarTensor (n := m) (cauchyMat ℂ h s))) (blockSpan I) := by
  have hh : h ≤ s := by omega
  constructor
  · have hsub : (I.filter fun i : Fin s => h ≤ (i : ℕ)) ⊆
        Finset.univ.filter fun i : Fin s => h ≤ (i : ℕ) :=
      Finset.filter_subset_filter _ (Finset.subset_univ I)
    have hR := Finset.card_sdiff_of_subset hsub
    rw [card_filter_ge_fin hh, show s - h = h by omega] at hR
    rw [← hR]
    refine finrank_le_defect_cauchy I _ _ ?_ (Finset.filter_subset _ _) ?_
    · intro r hr hrI
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hr
      exact hr.2 ⟨hrI, hr.1.2⟩
    · intro r hr q hq
      rw [Finset.mem_sdiff, Finset.mem_filter] at hr
      rw [Finset.mem_filter] at hq
      have := hr.1.2
      have := hq.2
      omega
  · have hsub : (I.filter fun i : Fin s => (i : ℕ) < h) ⊆
        Finset.univ.filter fun i : Fin s => (i : ℕ) < h :=
      Finset.filter_subset_filter _ (Finset.subset_univ I)
    have hR := Finset.card_sdiff_of_subset hsub
    rw [card_filter_lt_fin hh] at hR
    rw [← hR]
    refine finrank_le_defect_cauchy I _ _ ?_ (Finset.filter_subset _ _) ?_
    · intro r hr hrI
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hr
      exact hr.2 ⟨hrI, hr.1.2⟩
    · intro r hr q hq
      rw [Finset.mem_sdiff, Finset.mem_filter] at hr
      rw [Finset.mem_filter] at hq
      have := hr.1.2
      have := hq.2
      omega

def orthoBlocks (p : ℕ) [Fact p.Prime] (s h : ℕ) :
    Fin 5 → Module.End ℂ (Fin s × Fin (planeDim p) → ℂ) :=
  ![1, toLin' (planeBlockRep s (elemA p)), toLin' (planeBlockRep s (cycB p)),
    toLin' (powerBlockRep s), toLin' (scalarTensor (n := planeDim p) (cauchyMat ℂ h s))]

theorem orthoBlocks_hypothesis {h : ℕ} (hs : s = 2 * h) (h1 : 1 ≤ h) (hsp : s < p)
    (W : Submodule ℂ (Fin s × Fin (planeDim p) → ℂ)) :
    ((min (finrank ℂ W) (finrank ℂ (Fin s × Fin (planeDim p) → ℂ) - finrank ℂ W) : ℕ) : ℝ) /
        2 ≤
      (defect (orthoBlocks p s h 4) W : ℝ) + 6 * (9 * 39600 ^ 2) *
        (defect (orthoBlocks p s h 1) W + defect (orthoBlocks p s h 2) W +
          defect (orthoBlocks p s h 3) W) + 3 * 0 :=
  graded_hypothesis_of_blocks hs (orthoBlocks p s h) (9 * 39600 ^ 2) 0
    (fun W => planeBlock_hblock (by omega) hsp W) (fun I => cauchy_hcross hs I) W

end

end B0174
