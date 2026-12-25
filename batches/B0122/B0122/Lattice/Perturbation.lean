module

public import B0122.Lattice.Superposition
public import B0122.Entropy.Continuity

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

section Entropy

variable {k : ℕ} {Λ : Finset Site}

theorem sum_norm_sq_eq_one {ψ : Configuration k Λ → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ c, ‖ψ c‖ ^ 2 = 1 := by
  rw [star_dotProduct_self_eq] at hψ
  exact_mod_cast hψ

theorem log_card_qubitsOn_le (X : Finset Site) :
    Real.log (Fintype.card (∀ _i : {i // i ∈ qubitsOn k Λ X}, Fin 2)) ≤
      k * Λ.card * Real.log 2 := by
  rw [Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Finset.card_univ,
    Fintype.card_coe]
  push_cast
  rw [Real.log_pow]
  have h1 : (qubitsOn k Λ X).card ≤ Λ.card * k := by
    have := Finset.card_le_univ (qubitsOn k Λ X)
    simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using this
  have h2 : ((qubitsOn k Λ X).card : ℝ) ≤ k * Λ.card := by
    have : ((qubitsOn k Λ X).card : ℝ) ≤ (Λ.card * k : ℕ) := by exact_mod_cast h1
    push_cast at this
    linarith
  exact mul_le_mul_of_nonneg_right h2 (Real.log_nonneg (by norm_num))

noncomputable def entropyBound (k n : ℕ) (s : ℝ) : ℝ :=
  (s * (k * n * Real.log 2) + Real.negMulLog s + s) / Real.log 2

theorem abs_siteEntropy_sub_le {ψ φ : Configuration k Λ → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hφ : star φ ⬝ᵥ φ = 1) (X : Finset Site) {s : ℝ}
    (hs : 2 * Real.sqrt (∑ c, ‖ψ c - φ c‖ ^ 2) ≤ s) (hs1 : s ≤ Real.exp (-1)) :
    |siteEntropy ψ X - siteEntropy φ X| ≤ entropyBound k Λ.card s := by
  have h := abs_vonNeumannEntropy_reducedState_sub_le (D := fun _ => 2) ψ φ (qubitsOn k Λ X)
    (sum_norm_sq_eq_one hψ).le (sum_norm_sq_eq_one hφ).le hs hs1
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hlog := log_card_qubitsOn_le (k := k) (Λ := Λ) X
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine h.trans ?_
  unfold entropyBound
  gcongr

theorem abs_a1Defect_sub_le {ψ φ : Configuration k Λ → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hφ : star φ ⬝ᵥ φ = 1) (B C D : Finset Site) {s : ℝ}
    (hs : 2 * Real.sqrt (∑ c, ‖ψ c - φ c‖ ^ 2) ≤ s) (hs1 : s ≤ Real.exp (-1)) :
    |a1Defect ψ B C D - a1Defect φ B C D| ≤ 4 * entropyBound k Λ.card s := by
  have h1 := abs_le.mp (abs_siteEntropy_sub_le hψ hφ (B ∪ C) hs hs1)
  have h2 := abs_le.mp (abs_siteEntropy_sub_le hψ hφ (C ∪ D) hs hs1)
  have h3 := abs_le.mp (abs_siteEntropy_sub_le hψ hφ B hs hs1)
  have h4 := abs_le.mp (abs_siteEntropy_sub_le hψ hφ D hs hs1)
  unfold a1Defect
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Entropy

variable {L N : ℕ} {κ : ℝ} {G : Finset (ℝ × ℝ)} {s : ℝ × ℝ → ℝ} {σ : ℝ × ℝ → Bool}

theorem superposedVector_sub_referenceVector :
    superposedVector L N κ G s σ - referenceVector L N =
      ((Real.sqrt (1 - branchTotal κ L G) - 1 : ℝ) : ℂ) • referenceVector L N +
        tailVector L N κ G s σ := by
  funext c
  simp only [superposedVector, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem sum_norm_sq_superposedVector_sub_le (hN : 1 ≤ N) (hM : G.card ≤ L)
    (hQ : branchTotal κ L G ≤ 1) (hs : ∀ g ∈ G, s g ∈ Set.Icc (0 : ℝ) 1) :
    ∑ c, ‖superposedVector L N κ G s σ c - referenceVector L N c‖ ^ 2 ≤
      2 * branchTotal κ L G := by
  set a : ℝ := Real.sqrt (1 - branchTotal κ L G) - 1 with ha
  have hQ0 := branchTotal_nonneg κ L G
  have key := star_dotProduct_self_eq (superposedVector L N κ G s σ - referenceVector L N)
  have hTR : star (tailVector L N κ G s σ) ⬝ᵥ referenceVector L N = 0 := by
    have h := star_reference_dotProduct_tail (κ := κ) (s := s) (σ := σ) hN hM
    have h' := congrArg star h
    rwa [star_dotProduct, star_star, star_zero] at h'
  simp only [superposedVector_sub_referenceVector, star_add, add_dotProduct, dotProduct_add,
    star_smul, smul_dotProduct, dotProduct_smul, star_dotProduct_referenceVector,
    star_reference_dotProduct_tail hN hM, star_tail_dotProduct hN hM hs, hTR,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at key
  have key' : ((∑ c, ‖(superposedVector L N κ G s σ - referenceVector L N) c‖ ^ 2 : ℝ) : ℂ) =
      ((a * a + branchTotal κ L G : ℝ) : ℂ) := by
    rw [superposedVector_sub_referenceVector, ← key, ha]
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hsum := Complex.ofReal_injective key'
  simp only [Pi.sub_apply] at hsum
  rw [hsum]
  have ht0 : 0 ≤ Real.sqrt (1 - branchTotal κ L G) := Real.sqrt_nonneg _
  have ht1 : Real.sqrt (1 - branchTotal κ L G) ≤ 1 := by
    calc Real.sqrt (1 - branchTotal κ L G) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have ht2 : Real.sqrt (1 - branchTotal κ L G) ^ 2 = 1 - branchTotal κ L G :=
    Real.sq_sqrt (by linarith)
  rw [ha]
  nlinarith

end B0122
