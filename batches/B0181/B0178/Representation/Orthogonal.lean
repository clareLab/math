module

public import B0178.Statements.Main
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section

noncomputable section

namespace B0178

open Module

variable {K : Type} [Field K] {α : Type} [Fintype α] [DecidableEq α]

def orthogonal (V : Submodule K (α → K)) : Submodule K (α → K) :=
  V.dualAnnihilator.comap (dotProductEquiv K α).toLinearMap

theorem mem_orthogonal {V : Submodule K (α → K)} {w : α → K} :
    w ∈ orthogonal V ↔ ∀ v ∈ V, w ⬝ᵥ v = 0 := by
  simp [orthogonal, Submodule.mem_dualAnnihilator]

theorem finrank_orthogonal_add_finrank (V : Submodule K (α → K)) :
    finrank K (orthogonal V) + finrank K V = Fintype.card α := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  have h2 : finrank K (orthogonal V) = finrank K V.dualAnnihilator := by
    rw [orthogonal, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  rw [Module.finrank_fintype_fun_eq_card] at h
  omega

theorem orthogonal_orthogonal (V : Submodule K (α → K)) : orthogonal (orthogonal V) = V := by
  have hle : V ≤ orthogonal (orthogonal V) := by
    intro v hv
    rw [mem_orthogonal]
    intro w hw
    rw [dotProduct_comm]
    exact mem_orthogonal.1 hw v hv
  have h1 := finrank_orthogonal_add_finrank V
  have h2 := finrank_orthogonal_add_finrank (orthogonal V)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

def restrictTo (V : Submodule K (α → K)) (B : Set α) : V →ₗ[K] (B → K) :=
  (LinearMap.funLeft K K (Subtype.val : B → α)).comp V.subtype

theorem bijective_restrictTo_orthogonal {V : Submodule K (α → K)} {B : Set α}
    (h : Function.Bijective (restrictTo V B)) :
    Function.Bijective (restrictTo (orthogonal V) Bᶜ) := by
  classical
  have hV : finrank K V = Fintype.card B := by
    rw [(LinearEquiv.ofBijective _ h).finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hc : Fintype.card (Bᶜ : Set α) + Fintype.card B = Fintype.card α := by
    rw [Fintype.card_compl_set]
    have : Fintype.card B ≤ Fintype.card α :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    omega
  have hdim : finrank K (orthogonal V) = finrank K ((Bᶜ : Set α) → K) := by
    rw [Module.finrank_fintype_fun_eq_card]
    have := finrank_orthogonal_add_finrank V
    omega
  have hinj : Function.Injective (restrictTo (orthogonal V) Bᶜ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    funext e
    by_cases he : e ∈ B
    · obtain ⟨v, hv⟩ := h.2 (Pi.single ⟨e, he⟩ 1)
      have h0 := mem_orthogonal.1 w.2 v v.2
      rw [dotProduct] at h0
      rw [Finset.sum_eq_single e] at h0
      · have hve : (v : α → K) e = 1 := by
          simpa [restrictTo] using congrFun hv ⟨e, he⟩
        simpa [hve] using h0
      · intro j _ hj
        by_cases hjB : j ∈ B
        · have hvj : (v : α → K) j = 0 := by
            have := congrFun hv ⟨j, hjB⟩
            simp only [restrictTo, LinearMap.comp_apply, Submodule.subtype_apply,
              LinearMap.funLeft_apply] at this
            rw [this]
            exact Pi.single_eq_of_ne (fun hje => hj (congrArg Subtype.val hje)) _
          rw [hvj, mul_zero]
        · have hwj : (w : α → K) j = 0 := by
            simpa [restrictTo] using congrFun hw ⟨j, hjB⟩
          rw [hwj, zero_mul]
      · intro hne
        exact absurd (Finset.mem_univ e) hne
    · simpa [restrictTo] using congrFun hw ⟨e, he⟩
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

theorem bijective_restrictTo_orthogonal_iff (V : Submodule K (α → K)) (B : Set α) :
    Function.Bijective (restrictTo (orthogonal V) Bᶜ) ↔ Function.Bijective (restrictTo V B) := by
  refine ⟨fun h => ?_, bijective_restrictTo_orthogonal⟩
  have := bijective_restrictTo_orthogonal h
  rwa [orthogonal_orthogonal, compl_compl] at this

end B0178
