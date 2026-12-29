module

public import B0188.ProP.CocycleRelation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z

variable {F : Type v} [Group F] {Q : Type w} [Group Q] {S : Type z} [Ring S]
  (π : F →* Q) (r : Q →* F) (hr : Function.RightInverse r π)
  (ρ : F →* S) (d : F → S)
  (hd : ∀ g h : F, d (g * h) = d (g * r (π h)) + ρ g * d h)

include hd hr in
theorem sectionDerivative_zero (j : Q) : d (r j) = 0 := by
  have h := hd 1 (r j)
  rw [hr _, one_mul, map_one, one_mul] at h
  exact add_left_cancel (show d (r j) + d (r j) = d (r j) + 0 by rw [← h, add_zero])

include hd in
theorem sectionDerivative_mul (g : F) (h : π.ker) :
    d (g * h.val) = d g + ρ g * d h.val := by
  rw [hd, MonoidHom.mem_ker.mp h.property, map_one, mul_one]

variable (k : Type u) [Field k] [Algebra k S]

def leftRepresentation : F →* Module.End k S where
  toFun g := LinearMap.mulLeft k (ρ g)
  map_one' := by rw [map_one]; exact LinearMap.ext fun _ => one_mul _
  map_mul' g h := by rw [map_mul]; exact LinearMap.ext fun _ => mul_assoc _ _ _

def sectionCocycle (hd : ∀ g h : F, d (g * h) = d (g * r (π h)) + ρ g * d h) :
    S →ₗ[k] kernelCocycles π (leftRepresentation ρ k) where
  toFun v := ⟨fun n => d n.val * v, by
    intro x y
    change d (x.val * y.val) * v = d x.val * v + ρ x.val * (d y.val * v)
    rw [sectionDerivative_mul π r ρ d hd x.val y, add_mul, mul_assoc]⟩
  map_add' v w := Subtype.ext (funext fun n => mul_add _ _ _)
  map_smul' a v := Subtype.ext (funext fun n => mul_smul_comm _ _ _)

include hr hd in
theorem inducedCocycleMap_sectionCocycle (v : S) (g : F) (j : Q) :
    inducedCocycleMap π r hr (leftRepresentation ρ k) (sectionCocycle π r ρ d k hd v) g j =
      d (g * r j) * v := by
  let n := cosetCorrection π r hr g j
  have he : r (π g * j) * n.val = g * r j := by
    simp only [n, cosetCorrection, mul_assoc, mul_inv_cancel_left]
  change ρ (r (π g * j)) * (d n.val * v) = d (g * r j) * v
  rw [← he, sectionDerivative_mul π r ρ d hd _ n, sectionDerivative_zero π r hr ρ d hd,
    zero_add, mul_assoc]

variable [Fintype F] [Fintype Q] {a b : ℕ} {E : Type*} [AddCommGroup E] [Module k E]

def linearExtension (d : F → S) : MonoidAlgebra k F →ₗ[k] S :=
  (Finsupp.linearCombination k d).comp (coeffLinearEquiv k).toLinearMap

omit [Fintype F] [Fintype Q] [Group F] in
theorem linearExtension_single (g : F) :
    linearExtension k d (single g 1) = d g := by
  change Finsupp.linearCombination k d (Finsupp.single g 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

include hd hr in
theorem cocycleAction_sectionCocycle (M : Mat (MonoidAlgebra k F) a b)
    (P : E →ₗ[k] Fin b → Q → k) (e : E) (i : Fin a) (v : S) :
    cocycleAction (inducedCocycleMap π r hr (leftRepresentation ρ k)) M P
      (sectionCocycle π r ρ d k hd v) e i =
      linearExtension k d (∑ j, M i j * ∑ l, P e j l • single (r l) (1 : k)) * v := by
  rw [cocycleAction_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [eq_sum_univ_smul_single (M i j)]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finset.mul_sum,
    mul_smul_comm, single_mul_single, mul_one, linearExtension_single,
    inducedCocycleMap_sectionCocycle, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end B0188
