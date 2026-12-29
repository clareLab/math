module

public import B0188.ProP.CocycleAction
public import B0188.ProP.PermutationRank

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module

universe u v w z s

variable {k : Type u} [Field k] {G : Type v} [Group G] {Q : Type w} [Group Q]
  {V : Type z} [AddCommGroup V] [Module k V] (π : G →* Q) (r : Q →* G)
  (hr : Function.RightInverse r π) (ρ : G →* Module.End k V)

def kernelCocycles : Submodule k (π.ker → V) where
  carrier := {z | ∀ x y, z (x * y) = z x + ρ x.val (z y)}
  zero_mem' := by intro x y; simp
  add_mem' := by
    intro z z' hz hz' x y
    simp only [Pi.add_apply, hz x y, hz' x y, map_add, add_add_add_comm]
  smul_mem' := by
    intro a z hz x y
    simp only [Pi.smul_apply, hz x y, map_smul, smul_add]

include hr in
def inducedCocycleMap : kernelCocycles π ρ →ₗ[k] G → Q → V where
  toFun z := inducedCocycle π r hr ρ z.val
  map_add' x y := by funext g j; simp [inducedCocycle]
  map_smul' s x := by funext g j; simp [inducedCocycle]

theorem conjugationRepresentation_mem (j : Q) (z : kernelCocycles π ρ) :
    conjugationRepresentation π r ρ j z.val ∈ kernelCocycles π ρ := by
  intro x y
  have he : kernelConjugate π r j (x * y) = kernelConjugate π r j x * kernelConjugate π r j y := by
    apply Subtype.ext
    simp only [kernelConjugate, Subgroup.coe_mul]
    group
  have h : r j * (kernelConjugate π r j x).val = x.val * r j := by
    simp only [kernelConjugate]
    group
  change ρ (r j) (z.val (kernelConjugate π r j (x * y))) =
    ρ (r j) (z.val (kernelConjugate π r j x)) + ρ x.val (ρ (r j) (z.val (kernelConjugate π r j y)))
  rw [he, z.property _ _, map_add, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul,
    h, map_mul]

include hr in
theorem inducedCocycle_mul_section (z : kernelCocycles π ρ) (g : G) (j : Q) :
    inducedCocycleMap π r hr ρ z (g * r j) 1 = inducedCocycleMap π r hr ρ z g j := by
  have hz : z.val 1 = 0 := by
    have hh := z.property 1 1
    simp only [one_mul, Subgroup.coe_one, map_one, one_apply_eq_self] at hh
    exact add_left_cancel (show z.val 1 + z.val 1 = z.val 1 + 0 by rw [← hh, add_zero])
  change inducedCocycle π r hr ρ z.val (g * r j) 1 = _
  rw [inducedCocycle_mul π r hr ρ z.val z.property, inducedCocycle_section π r hr ρ _ hz,
    map_zero, add_zero, hr _, mul_one]
  rfl

variable [Fintype G] [Fintype Q] [FiniteDimensional k V]
  {D : Type s} [AddCommGroup D] [Module k D] [FiniteDimensional k D] {a b p : ℕ}
  [Fact p.Prime] [CharP k p]

include hr in
theorem exists_kernelCocycle_relation (hg : IsPGroup p G) (A : Mat (MonoidAlgebra k G) a b)
    (P : D →ₗ[k] Fin b → Q → k) (t : ℕ)
    (h : (regularMatrix A).rank * (finrank k V + t * Fintype.card Q) <
      Fintype.card G * (finrank k (range (modelMap ρ A)) + t * finrank k D)) :
    ∃ d ≠ (0 : D), modelMap (translationRepresentation k π) A (P d) = 0 ∧
      finrank k (range ((range (modelMap ρ A)).mkQ ∘ₗ
        (cocycleAction (inducedCocycleMap π r hr ρ) A P).flip d)) ≤
          finrank k D * finrank k D + t * finrank k D :=
  exists_cocycle_relation π ρ (inducedCocycleMap π r hr ρ)
    (fun z => inducedCocycle_mul π r hr ρ z.val z.property) A P hg t h

end B0188
