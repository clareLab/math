module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

noncomputable section

namespace B0176

universe u v w z

variable {K : Type u} [Field K]

theorem exists_comp_eq_of_ker_le {V : Type v} {W₁ : Type w} {W₂ : Type z} [AddCommGroup V]
    [Module K V] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    (Ψ : V →ₗ[K] W₁) (ψ : V →ₗ[K] W₂) (h : LinearMap.ker Ψ ≤ LinearMap.ker ψ) :
    ∃ g : W₁ →ₗ[K] W₂, g ∘ₗ Ψ = ψ := by
  let g₀ : (V ⧸ LinearMap.ker Ψ) →ₗ[K] W₂ := (LinearMap.ker Ψ).liftQ ψ h
  let g₁ : LinearMap.range Ψ →ₗ[K] W₂ := g₀ ∘ₗ (Ψ.quotKerEquivRange.symm : _ →ₗ[K] _)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend g₁
  refine ⟨g, LinearMap.ext fun x => ?_⟩
  have h1 : g (Ψ x) = g₁ ⟨Ψ x, LinearMap.mem_range_self Ψ x⟩ := by
    rw [← hg]
    rfl
  rw [LinearMap.comp_apply, h1]
  show g₀ (Ψ.quotKerEquivRange.symm ⟨Ψ x, _⟩) = ψ x
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

def evalForm {ι : Type v} (φ : ι →₀ K) : (ι → K) →ₗ[K] K :=
  ∑ a ∈ φ.support, φ a • LinearMap.proj a

theorem evalForm_apply {ι : Type v} (φ : ι →₀ K) (x : ι → K) :
    evalForm φ x = Finsupp.linearCombination K x φ := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, evalForm, LinearMap.sum_apply]
  rfl

theorem exists_solution {ι : Type v} {E : Type w} (φ : E → ι →₀ K) (β : E → K)
    (h : ∀ s : Finset E, ∃ x : ι → K, ∀ e ∈ s, evalForm (φ e) x = β e) :
    ∃ x : ι → K, ∀ e, evalForm (φ e) x = β e := by
  let Ψ : (E →₀ K) →ₗ[K] (ι →₀ K) := Finsupp.linearCombination K φ
  let ψ : (E →₀ K) →ₗ[K] K := Finsupp.linearCombination K β
  have hker : LinearMap.ker Ψ ≤ LinearMap.ker ψ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    obtain ⟨x, hx⟩ := h c.support
    have h1 : evalForm (Ψ c) x = 0 := by rw [evalForm_apply, hc, map_zero]
    rw [← h1]
    have e1 : Finsupp.linearCombination K β c = c.sum fun e a => a • β e := by
      rw [Finsupp.linearCombination_apply]
    have e2 : Finsupp.linearCombination K φ c = c.sum fun e a => a • φ e := by
      rw [Finsupp.linearCombination_apply]
    show Finsupp.linearCombination K β c = evalForm (Finsupp.linearCombination K φ c) x
    rw [evalForm_apply, e1, e2, map_finsuppSum]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun e he => ?_
    show c e • β e = Finsupp.linearCombination K x (c e • φ e)
    rw [map_smul, ← evalForm_apply, hx e he]
  obtain ⟨g, hg⟩ := exists_comp_eq_of_ker_le Ψ ψ hker
  refine ⟨fun i => g (Finsupp.single i 1), fun e => ?_⟩
  have hg' : g = Finsupp.linearCombination K (fun i => g (Finsupp.single i 1)) := by
    refine Finsupp.lhom_ext fun i c => ?_
    rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one, map_smul]
  have h2 : g (φ e) = β e := by
    have := LinearMap.congr_fun hg (Finsupp.single e 1)
    simpa [Ψ, ψ, Finsupp.linearCombination_single] using this
  rw [evalForm_apply, ← hg', h2]

end B0176
