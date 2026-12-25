module

public import B0120.GaussCirculant.OrbitAverage
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0120

open Module Matrix

variable {K V Λ Γ : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype Γ]

def blockMap (A : Matrix Λ Γ K) : (Γ → V) →ₗ[K] Λ → V :=
  LinearMap.pi fun x => ∑ γ, A x γ • LinearMap.proj γ

theorem blockMap_apply (A : Matrix Λ Γ K) (φ : Γ → V) (x : Λ) :
    blockMap A φ x = ∑ γ, A x γ • φ γ := by
  simp [blockMap]

theorem blockMap_injective (A : Matrix Λ Γ K) (hA : Function.Injective A.mulVec) :
    Function.Injective (blockMap (V := V) A) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ => funext fun γ => ?_
  refine (Module.forall_dual_apply_eq_zero_iff K (φ γ)).1 fun f => ?_
  have h : A *ᵥ (fun γ => f (φ γ)) = A *ᵥ 0 := by
    rw [mulVec_zero]
    funext x
    have := congrArg f (congrFun hφ x)
    simp only [blockMap_apply, map_sum, map_smul, smul_eq_mul, Pi.zero_apply, map_zero] at this
    exact this
  exact congrFun (hA h) γ

theorem blockMap_pi_le (A : Matrix Λ Γ K) (U : Submodule K V) :
    (Submodule.pi Set.univ (fun _ : Γ => U)).map (blockMap A) ≤
      Submodule.pi Set.univ (fun _ : Λ => U) := by
  rintro _ ⟨φ, hφ, rfl⟩
  rw [Submodule.mem_pi]
  intro x _
  rw [blockMap_apply]
  exact Submodule.sum_mem _ fun γ _ =>
    Submodule.smul_mem _ _ ((Submodule.mem_pi.1 hφ) γ (Set.mem_univ γ))

variable [Fintype Λ] [FiniteDimensional K V]

theorem blockMap_pi_eq (A : Matrix Λ Γ K) (hA : Function.Injective A.mulVec)
    (hc : Fintype.card Λ = Fintype.card Γ) (U : Submodule K V) :
    (Submodule.pi Set.univ (fun _ : Γ => U)).map (blockMap A) =
      Submodule.pi Set.univ (fun _ : Λ => U) := by
  refine Submodule.eq_of_le_of_finrank_le (blockMap_pi_le A U) ?_
  have h1 := (Submodule.equivMapOfInjective _ (blockMap_injective (V := V) A hA)
    (Submodule.pi Set.univ (fun _ : Γ => U))).finrank_eq
  have h2 := finrank_pi_const (K := K) (Λ := Λ) U
  have h3 := finrank_pi_const (K := K) (Λ := Γ) U
  rw [hc] at h2
  omega

theorem blockMap_surjective (A : Matrix Λ Γ K) (hA : Function.Injective A.mulVec)
    (hc : Fintype.card Λ = Fintype.card Γ) : Function.Surjective (blockMap (V := V) A) := by
  have h := blockMap_pi_eq (V := V) A hA hc ⊤
  rw [Submodule.pi_top, Submodule.pi_top, Submodule.map_top] at h
  exact LinearMap.range_eq_top.1 h

theorem finrank_map_blockMap_inf (A : Matrix Λ Γ K) (hA : Function.Injective A.mulVec)
    (hc : Fintype.card Λ = Fintype.card Γ) (W : Γ → Submodule K V) (U : Submodule K V) :
    finrank K ↥((Submodule.pi Set.univ W).map (blockMap A) ⊓
      Submodule.pi Set.univ (fun _ : Λ => U)) = ∑ γ, finrank K ↥(W γ ⊓ U) := by
  rw [← blockMap_pi_eq A hA hc U, ← Submodule.map_inf _ (blockMap_injective A hA), pi_inf_pi,
    ← (Submodule.equivMapOfInjective _ (blockMap_injective A hA) _).finrank_eq, finrank_pi_univ]

theorem finrank_comap_blockMap_inf (B : Matrix Γ Λ K) (hB : Function.Injective B.mulVec)
    (hc : Fintype.card Γ = Fintype.card Λ) (R : Γ → Submodule K V) (U : Submodule K V) :
    finrank K ↥((Submodule.pi Set.univ R).comap (blockMap B) ⊓
      Submodule.pi Set.univ (fun _ : Λ => U)) = ∑ t, finrank K ↥(R t ⊓ U) := by
  have hi := blockMap_injective (V := V) B hB
  have hs := blockMap_surjective (V := V) B hB hc
  have e1 : Submodule.pi Set.univ (fun _ : Λ => U) =
      (Submodule.pi Set.univ (fun _ : Γ => U)).comap (blockMap B) := by
    rw [← blockMap_pi_eq B hB hc U, Submodule.comap_map_eq_of_injective hi]
  rw [e1, ← Submodule.comap_inf, pi_inf_pi]
  rw [(Submodule.equivMapOfInjective (blockMap (V := V) B) hi ((Submodule.pi Set.univ
    (fun t => R t ⊓ U)).comap (blockMap B))).finrank_eq,
    Submodule.map_comap_eq_of_surjective hs, finrank_pi_univ]

end B0120

namespace B0120

open Module Matrix

theorem transpose_mulVec_injective {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n K) (hA : Function.Injective A.mulVec)
    (hc : Fintype.card m = Fintype.card n) : Function.Injective Aᵀ.mulVec := by
  have hs : Function.Surjective A.mulVecLin := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 (by exact hA)
    simp [Module.finrank_fintype_fun_eq_card, hc]
  intro v w h
  have h0 : ∀ c, (v - w) ⬝ᵥ (A *ᵥ c) = 0 := fun c => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, h, sub_self, zero_dotProduct]
  funext x
  obtain ⟨c, hc'⟩ := hs (Pi.single x 1)
  have := h0 c
  rw [mulVecLin_apply] at hc'
  rw [hc', dotProduct_single, mul_one, Pi.sub_apply, sub_eq_zero] at this
  exact this

end B0120
