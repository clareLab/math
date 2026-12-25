module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0120

open Module

theorem finite_image_of_eq {α : Type*} (f : α → ℝ) (u v : α → ℕ) (N : ℕ) (g : ℕ → ℕ → ℝ)
    (hu : ∀ W, u W ≤ N) (hv : ∀ W, v W ≤ N) (hf : ∀ W, f W = g (u W) (v W)) (S : Set α) :
    (f '' S).Finite := by
  refine (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).image
    (fun p => g p.1 p.2)).finite_toSet.subset ?_
  rintro _ ⟨W, -, rfl⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range]
  exact ⟨(u W, v W), ⟨Nat.lt_succ_of_le (hu W), Nat.lt_succ_of_le (hv W)⟩, (hf W).symm⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finrank_inf_add_finrank_inf_le (X A B : Submodule K V) :
    finrank K ↥(X ⊓ A) + finrank K ↥(X ⊓ B) ≤
      finrank K ↥(X ⊓ (A ⊔ B)) + finrank K ↥(X ⊓ (A ⊓ B)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ A) (X ⊓ B)
  have h1 : X ⊓ A ⊔ X ⊓ B ≤ X ⊓ (A ⊔ B) :=
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  have h2 : X ⊓ A ⊓ (X ⊓ B) = X ⊓ (A ⊓ B) := by
    rw [inf_inf_inf_comm, inf_idem]
  rw [h2] at h
  have := Submodule.finrank_mono h1
  omega

theorem finrank_sup_inf_of_le {A P₁ P : Submodule K V} (h : P₁ ≤ P) :
    finrank K ↥((A ⊔ P₁) ⊓ P) + finrank K ↥(A ⊓ P₁) = finrank K ↥(A ⊓ P) + finrank K P₁ := by
  have e1 : (A ⊔ P₁) ⊓ P = P₁ ⊔ A ⊓ P := by
    rw [sup_comm]; exact sup_inf_assoc_of_le A h
  have e2 : P₁ ⊓ (A ⊓ P) = A ⊓ P₁ := by
    rw [inf_left_comm, inf_eq_left.2 h]
  have := Submodule.finrank_sup_add_finrank_inf_eq P₁ (A ⊓ P)
  rw [e1, ← e2]
  omega

theorem exists_largest_maximiser (L : Submodule K V → Prop) (f : Submodule K V → ℝ)
    (hne : ∃ W, L W) (hsup : ∀ A B, L A → L B → L (A ⊔ B))
    (hinf : ∀ A B, L A → L B → L (A ⊓ B)) (hfin : (f '' {W | L W}).Finite)
    (hsm : ∀ A B, L A → L B → f A + f B ≤ f (A ⊔ B) + f (A ⊓ B)) :
    ∃ W, L W ∧ (∀ A, L A → f A ≤ f W) ∧ ∀ A, L A → f A = f W → A ≤ W := by
  obtain ⟨W₀, hW₀⟩ := hne
  obtain ⟨_, ⟨W₁, hW₁, rfl⟩, hm⟩ :=
    Set.exists_max_image (f '' {W | L W}) id hfin ⟨f W₀, W₀, hW₀, rfl⟩
  have hmax : ∀ A, L A → f A ≤ f W₁ := fun A hA => hm _ ⟨A, hA, rfl⟩
  have hSfin : ((fun W : Submodule K V => finrank K W) '' {W | L W ∧ f W = f W₁}).Finite :=
    (Set.finite_le_nat (finrank K V)).subset (by
      rintro _ ⟨W, -, rfl⟩
      exact Submodule.finrank_le W)
  obtain ⟨_, ⟨W, ⟨hW, hfW⟩, rfl⟩, hn⟩ :=
    Set.exists_max_image _ id hSfin ⟨_, W₁, ⟨hW₁, rfl⟩, rfl⟩
  refine ⟨W, hW, fun A hA => hfW ▸ hmax A hA, fun A hA hfA => ?_⟩
  have hAW : L (A ⊔ W) := hsup A W hA hW
  have h1 := hsm A W hA hW
  have h2 := hmax _ (hinf A W hA hW)
  have h3 := hmax _ hAW
  have heq : f (A ⊔ W) = f W₁ := by linarith
  have hle : finrank K ↥(A ⊔ W) ≤ finrank K W := hn _ ⟨A ⊔ W, ⟨hAW, heq⟩, rfl⟩
  have hWe : W = A ⊔ W := Submodule.eq_of_le_of_finrank_le le_sup_right hle
  calc A ≤ A ⊔ W := le_sup_left
    _ = W := hWe.symm

end B0120
