module

public import B0139.Polarization.Gain
public import B0139.Polarization.Limit
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace B0139

open Finset Real Matrix B0061
open scoped Kronecker

section Triangular

variable {K : Type*} [Field K] {d : ℕ}

theorem diag_ne_zero_of_lower {A : Matrix (Fin d) (Fin d) K} (hA : IsUnit A)
    (hlow : ∀ i j, i < j → A i j = 0) (i : Fin d) : A i i ≠ 0 := by
  have hL : A.IsLowerTriangular := fun a b h => hlow a b h
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
  exact (hL.det_ne_zero_iff).1 hdet i

theorem exists_offDiag_ne_zero {A : Matrix (Fin d) (Fin d) K} (hdiag : ∀ i, A i i ≠ 0)
    (hA : ¬ B0034.Statements.IsMonomial A) : ∃ l₀ j₀, j₀ ≠ l₀ ∧ A l₀ j₀ ≠ 0 := by
  by_contra h
  push Not at h
  refine hA ⟨fun i => ⟨i, hdiag i, fun j hj => ?_⟩, fun j => ⟨j, hdiag j, fun i hi => ?_⟩⟩
  · by_contra hji
    exact hj (h i j hji)
  · by_contra hij
    exact hi (h i j (Ne.symm hij))

theorem wordKron_ne_zero_le {A : Matrix (Fin d) (Fin d) K} (hlow : ∀ i j, i < j → A i j = 0)
    {k : ℕ} {x y : Fin k → Fin d} (h : wordKron A k x y ≠ 0) (l : Fin k) : y l ≤ x l := by
  by_contra hlt
  push Not at hlt
  exact h (prod_eq_zero (mem_univ l) (hlow _ _ hlt))

theorem wordKron_diag_ne_zero {A : Matrix (Fin d) (Fin d) K} (hdiag : ∀ i, A i i ≠ 0) (k : ℕ)
    (x : Fin k → Fin d) : wordKron A k x x ≠ 0 := by
  show ∏ l, A (x l) (x l) ≠ 0
  exact prod_ne_zero_iff.2 fun l _ => hdiag (x l)

theorem finFunctionFinEquiv_le {k : ℕ} {x y : Fin k → Fin d} (h : ∀ l, y l ≤ x l) :
    (finFunctionFinEquiv y : ℕ) ≤ finFunctionFinEquiv x := by
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
  exact sum_le_sum fun l _ => Nat.mul_le_mul_right _ (h l)

theorem wordKron_succ_apply (A : Matrix (Fin d) (Fin d) K) (k : ℕ)
    (i j : Fin d × (Fin k → Fin d)) :
    wordKron A (k + 1) (consE d k i) (consE d k j) = A i.1 j.1 * wordKron A k i.2 j.2 := by
  have h := congrFun (congrFun (wordKron_succ A k) i) j
  rw [submatrix_apply] at h
  rw [h]
  rfl

theorem wordKron_add_apply (A : Matrix (Fin d) (Fin d) K) (k : ℕ)
    (i j : (Fin k → Fin d) × (Fin k → Fin d)) :
    wordKron A (k + k) (appE d k i) (appE d k j) = wordKron A k i.1 j.1 * wordKron A k i.2 j.2 := by
  have h := congrFun (congrFun (wordKron_add A k) i) j
  rw [submatrix_apply] at h
  rw [h]
  rfl

end Triangular

section Family

variable {p : ℕ} [Fact p.Prime] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {d : ℕ}

theorem outputEntropy_swap (μ : ZMod p × 𝒴 → ℝ) (A : Matrix (Fin d) (Fin d) (ZMod p)) (k : ℕ)
    (S : Finset ((Fin k → Fin d) × (Fin k → Fin d))) :
    outputEntropy μ (wordKron A (k + k))
        ((S.map (Equiv.prodComm _ _).toEmbedding).map (appE d k).toEmbedding) =
      outputEntropy μ (wordKron A (k + k)) (S.map (appE d k).toEmbedding) := by
  set σ := (appE d k).symm.trans ((Equiv.prodComm _ _).trans (appE d k)) with hσdef
  have hσ : ∀ a, σ (appE d k a) = appE d k a.swap := fun a => by simp [σ]
  have hmap : (S.map (Equiv.prodComm _ _).toEmbedding).map (appE d k).toEmbedding =
      (S.map (appE d k).toEmbedding).map σ.toEmbedding := by
    ext z
    simp only [mem_map, Equiv.coe_toEmbedding, Equiv.coe_prodComm]
    constructor
    · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨appE d k a, ⟨a, ha, rfl⟩, hσ a⟩
    · rintro ⟨w, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a.swap, ⟨a, ha, rfl⟩, (hσ a).symm⟩
  have hperm : ∀ i j, wordKron A (k + k) (σ i) (σ j) = wordKron A (k + k) i j := by
    intro i j
    obtain ⟨a, rfl⟩ := (appE d k).surjective i
    obtain ⟨b, rfl⟩ := (appE d k).surjective j
    rw [hσ, hσ, wordKron_add_apply, wordKron_add_apply]
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  unfold outputEntropy
  rw [hmap, sideEntropy_perm μ σ hperm]

theorem isKroneckerFamily_outputEntropy {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ)
    {A : Matrix (Fin d) (Fin d) (ZMod p)} (hA : IsUnit A) (hlow : ∀ i j, i < j → A i j = 0)
    (hmono : ¬ B0034.Statements.IsMonomial A) :
    IsKroneckerFamily d (fun k => outputEntropy μ (wordKron A k)) (sourceEntropy μ)
      (1 / (256 * (p : ℝ) ^ 5)) := by
  have hdiag := diag_ne_zero_of_lower hA hlow
  obtain ⟨l₀, j₀, hne, hA0⟩ := exists_offDiag_ne_zero hdiag hmono
  have hL := log_prime_pos (p := p)
  refine ⟨fun k => isPolymatroid_outputEntropy hμ (wordKron_isUnit hA k), fun k S' => ?_,
    fun k s hs0 hs1 y S'' hy => ?_, fun k S => outputEntropy_swap μ A k S, fun k S => ?_⟩
  · rw [outputEntropy_block hμ hA (consE d k) (wordKron_succ_apply A k) S', Fintype.card_fin]
  · exact outputEntropy_defect_ge hμ hA hlow hdiag hne hA0 (wordKron_isUnit hA k) (consE d k)
      (wordKron_succ_apply A k) hs0 hs1 hy
  · have h := sideEntropy_slice hμ (fun x : Fin k → Fin d => (finFunctionFinEquiv x : ℕ))
      (fun x y hxy => finFunctionFinEquiv.injective (Fin.ext hxy))
      (fun x y hxy => finFunctionFinEquiv_le (wordKron_ne_zero_le hlow hxy))
      (wordKron_diag_ne_zero hdiag k) (wordKron_add_apply A k) S
    unfold outputEntropy
    rw [← sum_div]
    exact div_le_div_of_nonneg_right h hL.le

end Family

end B0139
