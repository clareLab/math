module

public import B0122.States.Branches

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def configurationEquiv (e : κ ≃ ι) : (κ → Fin 2) ≃ (ι → Fin 2) where
  toFun c := c ∘ e.symm
  invFun c := c ∘ e
  left_inv c := by
    funext k
    simp
  right_inv c := by
    funext i
    simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem configurationEquiv_apply (e : κ ≃ ι) (c : κ → Fin 2) (i : ι) :
    configurationEquiv e c i = c (e.symm i) := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem configurationEquiv_symm_apply (e : κ ≃ ι) (c : ι → Fin 2) (k : κ) :
    (configurationEquiv e).symm c k = c (e k) := rfl

def regionPreimage (e : κ ≃ ι) (S : Finset ι) : Finset κ :=
  Finset.univ.filter fun k => e k ∈ S

omit [Fintype ι] [DecidableEq κ] in
theorem mem_regionPreimage {e : κ ≃ ι} {S : Finset ι} {k : κ} :
    k ∈ regionPreimage e S ↔ e k ∈ S := by
  simp [regionPreimage]

theorem operatorExtension_qubitState_comp (e : κ ≃ ι) (ψ v : (ι → Fin 2) → ℂ) (S : Finset ι) :
    operatorExtension (regionPreimage e S)
        (qubitState (ψ ∘ configurationEquiv e) (regionPreimage e S)) *ᵥ
        (v ∘ configurationEquiv e) =
      (operatorExtension S (qubitState ψ S) *ᵥ v) ∘ configurationEquiv e := by
  funext c
  rw [Function.comp_apply, operatorExtension_qubitState_apply, operatorExtension_qubitState_apply,
    ← (configurationEquiv e).symm.sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← (configurationEquiv e).symm.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hpw : configurationEquiv e ((regionPreimage e S).piecewise ((configurationEquiv e).symm d)
      ((configurationEquiv e).symm f)) = S.piecewise d f := by
    funext i
    simp only [configurationEquiv_apply, Finset.piecewise, mem_regionPreimage,
      configurationEquiv_symm_apply, Equiv.apply_symm_apply]
  have hc1 : (∀ k, k ∉ regionPreimage e S → (configurationEquiv e).symm d k = c k) ↔
      (∀ i, i ∉ S → d i = configurationEquiv e c i) := by
    constructor
    · intro h i hi
      have := h (e.symm i) (by rw [mem_regionPreimage, e.apply_symm_apply]; exact hi)
      rw [configurationEquiv_symm_apply, e.apply_symm_apply] at this
      rw [configurationEquiv_apply]
      exact this
    · intro h k hk
      have := h (e k) (by rwa [mem_regionPreimage] at hk)
      rw [configurationEquiv_apply, e.symm_apply_apply] at this
      rw [configurationEquiv_symm_apply]
      exact this
  have hc2 : (∀ k, k ∈ regionPreimage e S → (configurationEquiv e).symm f k = c k) ↔
      (∀ i, i ∈ S → f i = configurationEquiv e c i) := by
    constructor
    · intro h i hi
      have := h (e.symm i) (by rw [mem_regionPreimage, e.apply_symm_apply]; exact hi)
      rw [configurationEquiv_symm_apply, e.apply_symm_apply] at this
      rw [configurationEquiv_apply]
      exact this
    · intro h k hk
      have := h (e k) (by rwa [mem_regionPreimage] at hk)
      rw [configurationEquiv_apply, e.symm_apply_apply] at this
      rw [configurationEquiv_symm_apply]
      exact this
  simp only [Function.comp_apply, Equiv.apply_symm_apply, hpw, hc1, hc2]

theorem operatorExtension_matrixRpow_comp (e : κ ≃ ι) (ψ v : (ι → Fin 2) → ℂ) (S : Finset ι)
    (a : ℝ) :
    operatorExtension (regionPreimage e S)
        (matrixRpow (qubitState (ψ ∘ configurationEquiv e) (regionPreimage e S)) a) *ᵥ
        (v ∘ configurationEquiv e) =
      (operatorExtension S (matrixRpow (qubitState ψ S) a) *ᵥ v) ∘ configurationEquiv e := by
  obtain ⟨μ, w, _, hw, rfl⟩ :=
    exists_eigen_decomposition S (posSemidef_reducedState (D := fun _ => 2) ψ S) v
  have hsum : (∑ k, w k) ∘ configurationEquiv e = ∑ k, (w k ∘ configurationEquiv e) := by
    funext c
    simp [Finset.sum_apply]
  rw [hsum, mulVec_sum, mulVec_sum]
  funext c
  simp only [Finset.sum_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : operatorExtension (regionPreimage e S)
      (qubitState (ψ ∘ configurationEquiv e) (regionPreimage e S)) *ᵥ
        (w k ∘ configurationEquiv e) = (μ k : ℂ) • (w k ∘ configurationEquiv e) := by
    rw [operatorExtension_qubitState_comp, hw k]
    rfl
  rw [operatorExtension_matrixRpow_mulVec _ (isHermitian_qubitState _ _) h1,
    operatorExtension_matrixRpow_mulVec _ (isHermitian_qubitState _ _) (hw k)]
  rfl

theorem replicaOverlap_comp (e : κ ≃ ι) (ψ : (ι → Fin 2) → ℂ) (S T : Finset ι) (a b : ℝ) :
    replicaOverlap (ψ ∘ configurationEquiv e) (regionPreimage e S) (regionPreimage e T) a b =
      replicaOverlap ψ S T a b := by
  rw [replicaOverlap_eq_dotProduct, replicaOverlap_eq_dotProduct,
    operatorExtension_matrixRpow_comp, operatorExtension_matrixRpow_comp]
  obtain ⟨x, hx⟩ : ∃ x, x = operatorExtension S (matrixRpow (qubitState ψ S) a) *ᵥ ψ :=
    ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = operatorExtension T (matrixRpow (qubitState ψ T) b) *ᵥ ψ :=
    ⟨_, rfl⟩
  rw [← hx, ← hy]
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact (configurationEquiv e).sum_comp fun c => star (x c) * y c

end B0122
