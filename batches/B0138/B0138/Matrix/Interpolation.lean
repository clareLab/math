module

public import B0138.Matrix.OneParameter
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace B0138

open Matrix Finset

variable {K : Type} [Field K]

theorem mulVec_eq_toCols {m n₁ n₂ : Type} [Fintype n₁] [Fintype n₂]
    (A : Matrix m (n₁ ⊕ n₂) K) (v : n₁ ⊕ n₂ → K) :
    A *ᵥ v = A.toCols₁ *ᵥ (v ∘ Sum.inl) + A.toCols₂ *ᵥ (v ∘ Sum.inr) := by
  conv_lhs => rw [← fromCols_toCols A]
  rw [fromCols_mulVec]

theorem rank_le_rank_of_mulVec_eq_zero {m m' n : Type} [Fintype n] (A : Matrix m n K)
    (B : Matrix m' n K) (h : ∀ v, A *ᵥ v = 0 → B *ᵥ v = 0) : B.rank ≤ A.rank := by
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin := fun v hv => by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    exact h v hv
  have := Submodule.finrank_mono hker
  unfold Matrix.rank
  omega

theorem exists_kernel_interpolation {ℓ c : ℕ} (A₁ : Matrix (Fin ℓ) (Fin ℓ) K)
    (B₁ : Matrix (Fin ℓ) (Fin c) K) (C₁ : Matrix (Fin c) (Fin ℓ) K) (D₁ : Matrix (Fin c) (Fin c) K)
    (Δ : Finset K) (h0 : (0 : K) ∈ Δ)
    (hrank : ∀ ξ ∈ Δ, (fromBlocks (1 + ξ • A₁) (ξ • B₁) (ξ • C₁) (ξ • D₁)).rank ≤ ℓ) :
    ∃ G : Submodule K (Fin c → K), (c - Module.finrank K G) * (Δ.card - 1) ≤ ℓ ∧
      ∀ y ∈ G, ∃ v : K → Fin ℓ ⊕ Fin c → K,
        (∀ ξ ∈ Δ, fromBlocks (1 + ξ • A₁) (ξ • B₁) (ξ • C₁) (ξ • D₁) *ᵥ v ξ = 0) ∧
        ∑ ξ ∈ Δ, v ξ = Sum.elim (-(B₁ *ᵥ y)) (0 : Fin c → K) ∧
          ∑ ξ ∈ Δ, ξ • v ξ = Sum.elim (0 : Fin ℓ → K) y := by
  classical
  let Q : Submodule K (K → Fin ℓ ⊕ Fin c → K) := ⨅ ξ ∈ Δ, LinearMap.ker
    ((fromBlocks (1 + ξ • A₁) (ξ • B₁) (ξ • C₁) (ξ • D₁)).mulVecLin ∘ₗ LinearMap.proj ξ)
  have hQ : ∀ v, v ∈ Q ↔
      ∀ ξ ∈ Δ, fromBlocks (1 + ξ • A₁) (ξ • B₁) (ξ • C₁) (ξ • D₁) *ᵥ v ξ = 0 := fun v => by
    simp only [Q, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.proj_apply, mulVecLin_apply]
  let N : (K → Fin ℓ ⊕ Fin c → K) →ₗ[K] (Fin ℓ ⊕ Fin c) ⊕ (Fin ℓ ⊕ Fin c) → K :=
    { toFun := fun v => Sum.elim (∑ ξ ∈ Δ, v ξ) (∑ ξ ∈ Δ, ξ • v ξ)
      map_add' := fun v w => by
        funext α
        cases α <;> simp [Finset.sum_add_distrib, smul_add]
      map_smul' := fun a v => by
        funext α
        cases α <;> simp [Finset.mul_sum, mul_left_comm] }
  have hN : ∀ v, N v = Sum.elim (∑ ξ ∈ Δ, v ξ) (∑ ξ ∈ Δ, ξ • v ξ) := fun _ => rfl
  let P := Q.map N
  let f : ((Fin ℓ ⊕ Fin c) ⊕ (Fin ℓ ⊕ Fin c) → K) →ₗ[K]
      (Fin (Module.finrank K (((Fin ℓ ⊕ Fin c) ⊕ (Fin ℓ ⊕ Fin c) → K) ⧸ P)) → K) :=
    ((Module.finBasis K (((Fin ℓ ⊕ Fin c) ⊕ (Fin ℓ ⊕ Fin c) → K) ⧸ P)).equivFun :
      _ →ₗ[K] _) ∘ₗ P.mkQ
  have hfP : ∀ x, f x = 0 ↔ x ∈ P := fun x => by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  set Λ := LinearMap.toMatrix' f
  have hΛf : ∀ x, Λ *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec f x
  have hker : ∀ ξ ∈ Δ, ∀ w, fromBlocks (1 + ξ • A₁) (ξ • B₁) (ξ • C₁) (ξ • D₁) *ᵥ w = 0 →
      Λ *ᵥ Sum.elim w (ξ • w) = 0 := fun ξ hξ w hw => by
    rw [hΛf, hfP]
    refine Submodule.mem_map.2 ⟨Pi.single ξ w, (hQ _).2 fun η _ => ?_, ?_⟩
    · by_cases hηξ : η = ξ
      · rw [hηξ, Pi.single_eq_same]
        exact hw
      · rw [Pi.single_eq_of_ne hηξ, mulVec_zero]
    · rw [hN, Finset.sum_eq_single ξ (fun η _ hηξ => by rw [Pi.single_eq_of_ne hηξ])
          (fun h => absurd hξ h),
        Finset.sum_eq_single ξ (fun η _ hηξ => by rw [Pi.single_eq_of_ne hηξ, smul_zero])
          (fun h => absurd hξ h),
        Pi.single_eq_same]
  set Λ₀' := Λ.toCols₁.toCols₁
  set Λ₀'' := Λ.toCols₁.toCols₂
  set Λ₁' := Λ.toCols₂.toCols₁
  set Λ₁'' := Λ.toCols₂.toCols₂
  have hsplit : ∀ v w : Fin ℓ ⊕ Fin c → K, Λ *ᵥ Sum.elim v w =
      Λ₀' *ᵥ (v ∘ Sum.inl) + Λ₀'' *ᵥ (v ∘ Sum.inr) +
        (Λ₁' *ᵥ (w ∘ Sum.inl) + Λ₁'' *ᵥ (w ∘ Sum.inr)) := fun v w => by
    rw [mulVec_eq_toCols, mulVec_eq_toCols Λ.toCols₁, mulVec_eq_toCols Λ.toCols₂,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hΛ₀'' : Λ₀'' = 0 := by
    ext i j
    have h := hker 0 h0 (Sum.elim (0 : Fin ℓ → K) (Pi.single j 1)) (by
      simp only [zero_smul, add_zero, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        mulVec_zero, Matrix.zero_mulVec, Sum.elim_zero_zero])
    rw [zero_smul, hsplit, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.zero_comp, Pi.zero_comp]
      at h
    simp only [mulVec_zero, zero_add, add_zero, mulVec_single_one] at h
    exact congrFun h i
  have hMrank : ∀ ξ ∈ Δ, (fromBlocks (1 + ξ • A₁) (ξ • B₁) (Λ₀' + ξ • Λ₁') (ξ • Λ₁'')).rank ≤
      Fintype.card (Fin ℓ) := fun ξ hξ => by
    rw [Fintype.card_fin]
    refine (rank_le_rank_of_mulVec_eq_zero (fromBlocks (1 + ξ • A₁) (ξ • B₁) (ξ • C₁) (ξ • D₁))
      _ fun w hw => ?_).trans (hrank ξ hξ)
    have hb : Λ₀' *ᵥ (w ∘ Sum.inl) + ξ • (Λ₁' *ᵥ (w ∘ Sum.inl)) +
        ξ • (Λ₁'' *ᵥ (w ∘ Sum.inr)) = 0 := by
      have hb := hker ξ hξ w hw
      rw [hsplit, hΛ₀'', Matrix.zero_mulVec, add_zero, Pi.smul_comp, Pi.smul_comp, mulVec_smul,
        mulVec_smul] at hb
      rw [add_assoc]
      exact hb
    have ht : (fromBlocks (1 + ξ • A₁) (ξ • B₁) (ξ • C₁) (ξ • D₁) *ᵥ w) ∘ Sum.inl = 0 := by
      rw [hw]
      rfl
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl] at ht
    have hbot : (Λ₀' + ξ • Λ₁') *ᵥ (w ∘ Sum.inl) + (ξ • Λ₁'') *ᵥ (w ∘ Sum.inr) = 0 := by
      rw [add_mulVec, smul_mulVec, smul_mulVec]
      exact hb
    simp only [fromBlocks_mulVec]
    rw [ht, hbot, Sum.elim_zero_zero]
  have hone := rank_sub_mul_mul_card_le A₁ B₁ Λ₀' Λ₁' Λ₁'' Δ h0 hMrank
  rw [Fintype.card_fin] at hone
  refine ⟨LinearMap.ker (Λ₁'' - Λ₀' * B₁).mulVecLin, ?_, fun y hy => ?_⟩
  · have hrn := LinearMap.finrank_range_add_finrank_ker (Λ₁'' - Λ₀' * B₁).mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have hr : (Λ₁'' - Λ₀' * B₁).rank =
        Module.finrank K (LinearMap.range (Λ₁'' - Λ₀' * B₁).mulVecLin) := rfl
    rw [show c - Module.finrank K (LinearMap.ker (Λ₁'' - Λ₀' * B₁).mulVecLin) =
      (Λ₁'' - Λ₀' * B₁).rank by omega]
    exact hone
  · rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec] at hy
    have hC : f (Sum.elim (Sum.elim (-(B₁ *ᵥ y)) (0 : Fin c → K))
        (Sum.elim (0 : Fin ℓ → K) y)) = 0 := by
      rw [← hΛf, hsplit]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero, zero_add,
        mulVec_neg, mulVec_mulVec]
      rw [neg_add_eq_sub]
      exact hy
    obtain ⟨v, hv, hNv⟩ := Submodule.mem_map.1 ((hfP _).1 hC)
    rw [hN] at hNv
    refine ⟨v, (hQ v).1 hv, ?_, ?_⟩
    · have h1 := congrArg (· ∘ Sum.inl) hNv
      simp only [Sum.elim_comp_inl] at h1
      exact h1
    · have h1 := congrArg (· ∘ Sum.inr) hNv
      simp only [Sum.elim_comp_inr] at h1
      exact h1

end B0138
