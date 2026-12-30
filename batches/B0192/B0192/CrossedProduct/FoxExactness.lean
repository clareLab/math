module

public import B0192.CrossedProduct.FoxDerivative
public import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

namespace B0192

open MonoidAlgebra

variable {ι k G M : Type*} [Field k] [Group G] [AddCommGroup M]
  [Module (MonoidAlgebra k G) M] (p : FreeGroup ι →* G)
  (v : Module.Basis ι (MonoidAlgebra k G) M)
  (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
  (hv : ∀ i, δ (v i) = of k G (p (FreeGroup.of i)) - 1)
  (d : FreeGroup ι → M) (h1 : d 1 = 0) (ho : ∀ i, d (FreeGroup.of i) = v i)
  (hd : ∀ a b, d (a * b) = d a + of k G (p a) • d b)

include hv h1 ho hd

theorem boundary_fox_derivative (x : FreeGroup ι) :
    δ (d x) = of k G (p x) - 1 := by
  induction x with
  | one => rw [h1, map_zero, map_one, map_one, sub_self]
  | of i => rw [ho, hv]
  | inv_of i ih =>
    rw [fox_derivative_inv h1 hd, map_neg, map_smul, ih, smul_eq_mul, mul_sub,
      ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, mul_one, neg_sub]
  | mul x y hx hy =>
    rw [hd, map_add, map_smul, hx, hy, smul_eq_mul, mul_sub, mul_one, map_mul, map_mul]
    abel

variable [Module k M] [IsScalarTower k (MonoidAlgebra k G) M]

theorem ker_boundary_eq_span {r : Set (FreeGroup ι)}
    (hs : Function.Surjective p) (hp : p.ker = Subgroup.normalClosure r) :
    δ.ker = Submodule.span (MonoidAlgebra k G) (d '' r) := by
  let R := MonoidAlgebra k G
  let P := Submodule.span R (d '' r)
  have hr (a) (ha : a ∈ r) : d a ∈ P := Submodule.subset_span ⟨a, ha, rfl⟩
  choose t ht using hs
  let u := of k G
  let f := (MonoidAlgebra.basis G k).constr k (fun g => d (t g))
  have hf (g : G) : f (u g) = d (t g) :=
    (MonoidAlgebra.basis G k).constr_basis k _ g
  have hh (i : ι) (g : G) :
      f (u g * δ (v i)) - u g • v i ∈ P := by
    have hc := fox_derivative_congr h1 hd hp hr (x := t (g * p (FreeGroup.of i)))
      (y := t g * FreeGroup.of i) (by rw [ht, map_mul, ht])
    rw [hd, ho, ht] at hc
    rw [hv, mul_sub, mul_one, ← map_mul u, map_sub, hf, hf, sub_sub]
    exact hc
  have hh' (i : ι) (x : MonoidAlgebra k G) :
      f (x * δ (v i)) - x • v i ∈ P := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [add_mul, map_add, add_smul, add_sub_add_comm]
      exact P.add_mem hx hy
    | single g a =>
      rw [show single g a = a • u g by simp [u, of_apply, smul_single], smul_mul_assoc,
        map_smul, smul_assoc, ← smul_sub]
      exact (P.restrictScalars k).smul_mem _ (hh i g)
  apply le_antisymm
  · intro x hx
    have he : f (δ x) - x ∈ P := by
      rw [← v.linearCombination_repr x, Finsupp.linearCombination_apply]
      simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib]
      exact P.sum_mem fun i _ => hh' i _
    rw [LinearMap.mem_ker.mp hx, map_zero, zero_sub] at he
    exact P.neg_mem_iff.mp he
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    have he : p a = 1 := MonoidHom.mem_ker.mp (hp.symm ▸ Subgroup.subset_normalClosure ha)
    rw [SetLike.mem_coe, LinearMap.mem_ker, boundary_fox_derivative p v δ hv d h1 ho hd,
      he, map_one, sub_self]

end B0192
