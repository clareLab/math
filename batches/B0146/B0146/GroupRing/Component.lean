module

public import B0080.Rank.Regular
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Module

@[expose] public section

namespace B0146

open MonoidAlgebra

noncomputable section

theorem mapDomain_mapDomain {k M N L : Type*} [Semiring k] (f : M → N) (g : N → L)
    (x : MonoidAlgebra k M) : mapDomain g (mapDomain f x) = mapDomain (g ∘ f) x := by
  apply MonoidAlgebra.coeff_injective
  exact Finsupp.mapDomain_comp.symm

variable {k Q R : Type*} [Field k] [Group Q] [Group R]

def component (y : MonoidAlgebra k (Q × R)) (c : R) : MonoidAlgebra k Q :=
  MonoidAlgebra.comapDomain (fun q => (q, c))
    (fun _ _ h => (Prod.mk.inj h).1 : Function.Injective fun q : Q => (q, c)) y

omit [Group Q] [Group R] in
theorem coeff_component (y : MonoidAlgebra k (Q × R)) (c : R) (q : Q) :
    (component y c).coeff q = y.coeff (q, c) :=
  rfl

theorem component_zero (c : R) : component (0 : MonoidAlgebra k (Q × R)) c = 0 := by
  ext q
  rw [coeff_component]
  rfl

theorem component_add (y y' : MonoidAlgebra k (Q × R)) (c : R) :
    component (y + y') c = component y c + component y' c := by
  ext q
  rw [coeff_component, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply,
    coeff_component, coeff_component]

theorem component_smul (a : k) (y : MonoidAlgebra k (Q × R)) (c : R) :
    component (a • y) c = a • component y c := by
  ext q
  rw [coeff_component, coeff_smul_apply, coeff_smul_apply, coeff_component]

theorem component_sum {ι : Type*} (s : Finset ι) (y : ι → MonoidAlgebra k (Q × R)) (c : R) :
    component (∑ i ∈ s, y i) c = ∑ i ∈ s, component (y i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [component_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, component_add, ih]

omit [Group R] in
theorem component_single [DecidableEq R] (q : Q) (π ρ : R) (a : k) :
    component (single (q, π) a) ρ = if π = ρ then single q a else 0 := by
  classical
  ext q'
  rw [coeff_component, coeff_single, Finsupp.single_apply]
  by_cases h : π = ρ
  · subst h
    simp [Finsupp.single_apply]
  · simp [h]

theorem component_mapDomain_pair [DecidableEq R] {G : Type*} (f : G → Q) (π ρ : R)
    (x : MonoidAlgebra k G) :
    component (mapDomain (fun g => (f g, π)) x) ρ = if π = ρ then mapDomain f x else 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [mapDomain_zero, component_zero, ite_self]
  | add x y hx hy =>
    rw [mapDomain_add, component_add, hx, hy, mapDomain_add]
    split_ifs <;> simp
  | single g a => rw [mapDomain_single, mapDomain_single, component_single]

theorem component_mapDomain_inv (y : MonoidAlgebra k (Q × R)) (ρ : R) :
    component (mapDomain (·⁻¹) y) ρ = mapDomain (·⁻¹) (component y ρ⁻¹) := by
  ext q
  rw [coeff_component, B0080.coeff_mapDomain_inv, B0080.coeff_mapDomain_inv, coeff_component,
    Prod.inv_mk]

def productRegularMatrix (y : MonoidAlgebra k (Q × R)) : Matrix R R (MonoidAlgebra k Q) :=
  Matrix.of fun c c' => component y (c * c'⁻¹)

theorem regularMatrix_eq_submatrix (y : MonoidAlgebra k (Q × R)) :
    B0080.regularMatrix (Matrix.of fun (_ : Unit) (_ : Unit) => y) =
      (B0080.regularMatrix (productRegularMatrix y)).submatrix (fun x => (x.2.2, x.2.1))
        (fun x => (x.2.2, x.2.1)) := by
  ext ⟨_, q, c⟩ ⟨_, q', c'⟩
  simp [B0080.regularMatrix, productRegularMatrix, coeff_component]

theorem rank_regularMatrix_eq_productRegularMatrix [Fintype Q] [Fintype R]
    (y : MonoidAlgebra k (Q × R)) :
    (B0080.regularMatrix (Matrix.of fun (_ : Unit) (_ : Unit) => y)).rank =
      (B0080.regularMatrix (productRegularMatrix y)).rank := by
  let e : Unit × (Q × R) ≃ R × Q :=
    { toFun := fun x => (x.2.2, x.2.1)
      invFun := fun x => ((), (x.2, x.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [regularMatrix_eq_submatrix]
  exact Matrix.rank_submatrix _ e e

end

end B0146
