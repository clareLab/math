module

public import B0090.IntegerMatrices
public import B0090.Statements.Main

@[expose] public section

namespace B0090

open Module

variable {K : Type*} [Field K] {M : Type*} [Fintype M] [DecidableEq M]

theorem exists_selection_surjective [CharZero K] {p : ℕ} (W : Submodule K (M → K))
    (hW : p ≤ finrank K W) :
    ∃ σ : Fin p → M, ∀ z : Fin p → K, ∃ y ∈ W, intMulVec (selectionMatrix σ) y = z := by
  have hId :
      SurjectiveOnSubspacesOfFinrankGt (fun _ : Unit => (LinearMap.id : K →ₗ[K] K)) 0 := by
    intro W' hW'
    refine ⟨(), fun z => ?_⟩
    have hne : W' ≠ ⊥ := fun h => by subst h; simp at hW'
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨(z * w⁻¹) • w, W'.smul_mem _ hw, ?_⟩
    simp only [LinearMap.id_apply, smul_eq_mul]
    exact inv_mul_cancel_right₀ hw0 z
  have hconn : IsPolynomialPathConnected (fun _ : Unit => (LinearMap.id : K →ₗ[K] K)) :=
    fun _ _ => ⟨fun _ => (), rfl, rfl, isPolynomialFamily_const _⟩
  obtain ⟨s, _, hs⟩ := existsSurjectiveTuple_of_finrank hconn hId (by simp) p W (slices W)
    (jointlyInjective_slices W) (by simpa using hW)
  refine ⟨s, fun z => ?_⟩
  obtain ⟨y, hy⟩ := hs z
  refine ⟨y.1, y.2, funext fun j => ?_⟩
  rw [intMulVec_selectionMatrix]
  exact congrFun hy j

theorem exists_intMulMulTranspose_surjective [CharZero K] [Nonempty M] {p p' : ℕ} (hp' : 1 ≤ p')
    (W : Submodule K (M → M → K))
    (hW : Fintype.card M * (p' - 1) + p * Fintype.card M ≤ finrank K W) :
    ∃ (s : Fin p → M) (A' : Matrix (Fin p') M ℤ),
      ∀ z, ∃ y ∈ W, intMulMulTranspose (selectionMatrix s) A' y = z := by
  have hR : SurjectiveOnSubspacesOfFinrankGt
      (fun A : Matrix (Fin p') M ℤ => intMulVec (K := K) A) (p' - 1) := by
    intro W' hW'
    obtain ⟨σ, hσ⟩ := exists_selection_surjective (p := p') W' (by omega)
    exact ⟨selectionMatrix σ, hσ⟩
  have hY : finrank K (M → K) = Fintype.card M := Module.finrank_fintype_fun_eq_card K
  obtain ⟨s, A', hs⟩ := existsSurjectiveTuple_of_finrank (isPolynomialPathConnected_intMulVec p')
    hR (by rw [hY]; exact Fintype.card_pos) p W (slices W) (jointlyInjective_slices W)
    (by rw [hY]; exact hW)
  refine ⟨s, A', fun z => ?_⟩
  obtain ⟨y, hy⟩ := hs z
  refine ⟨y.1, y.2, funext fun j => ?_⟩
  rw [intMulMulTranspose_selectionMatrix]
  exact congrFun hy j

theorem finrank_fun_fun (α β : Type*) [Fintype α] [Fintype β] :
    finrank K (α → β → K) = Fintype.card α * Fintype.card β := by
  simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]

theorem arrayCompression : Statements.ArrayCompression := by
  intro K _ _ M _ _ p₁ p₂ p₃ U hp₂ hp₃ hU
  classical
  obtain ⟨r, rfl⟩ : ∃ r, p₃ = r + 1 := ⟨p₃ - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card M * (p₂ + r) = b + 1 :=
    ⟨Fintype.card M * (p₂ + r) - 1, by
      have := Nat.mul_pos (Fintype.card_pos (α := M)) (show 0 < p₂ + r by omega)
      omega⟩
  have hT : SurjectiveOnSubspacesOfFinrankGt
      (fun A : Matrix (Fin p₂) M ℤ × Matrix (Fin (r + 1)) M ℤ =>
        intMulMulTranspose (K := K) A.1 A.2) b := by
    intro W hW
    obtain ⟨s, A', hs⟩ := exists_intMulMulTranspose_surjective (p := p₂) (p' := r + 1)
      (by omega) W (by
        rw [Nat.add_sub_cancel]
        calc Fintype.card M * r + p₂ * Fintype.card M = Fintype.card M * (p₂ + r) := by ring
          _ ≤ _ := by omega)
    exact ⟨(selectionMatrix s, A'), hs⟩
  have : Nonempty (Fin p₂) := ⟨⟨0, hp₂⟩⟩
  obtain ⟨σ, BC, hs⟩ := existsSurjectiveTuple_of_finrank
    (isPolynomialPathConnected_intMulMulTranspose p₂ (r + 1)) hT
    (by rw [finrank_fun_fun]; exact Nat.mul_pos Fintype.card_pos Fintype.card_pos) p₁ U
    (slices U) (jointlyInjective_slices U) (by
      rw [finrank_fun_fun, ← sq]
      have h : (p₁ + p₂ + (r + 1) - 1) * Fintype.card M ^ 2 =
          Fintype.card M * b + p₁ * Fintype.card M ^ 2 + Fintype.card M := by
        rw [show p₁ + p₂ + (r + 1) - 1 = p₁ + (p₂ + r) by omega]
        calc (p₁ + (p₂ + r)) * Fintype.card M ^ 2 =
            Fintype.card M * (Fintype.card M * (p₂ + r)) + p₁ * Fintype.card M ^ 2 := by ring
          _ = _ := by rw [hb]; ring
      omega)
  refine ⟨σ, BC.1, BC.2, injective_of_surjective_pi hs, fun z => ?_⟩
  obtain ⟨x, hx⟩ := hs z
  exact ⟨x, by rw [← hx]; rfl⟩

end B0090
