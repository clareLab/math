module

public import B0188.ProP.OrbitProjection

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z t

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {Q : Type w} [Group Q] (π : C →* Q) {V : Type z} [AddCommGroup V] [Module k V]
  (ρ : C →* Module.End k V) {a b c : ℕ}

local notation "B" => MonoidAlgebra k C

namespace RowModule

variable (T : Mat (MonoidAlgebra k C) a b) (p : Q → Module.End k V)
  (hp : ∀ g q x, p (π g * q) (ρ g x) = ρ g (p q x))

local notation "Y" => RowModule π ρ T

include hp in
theorem projection_mem (x : Y) :
    (fun i q => p q (coordinates x i q)) ∈ LinearMap.range (rowAction π ρ T) := by
  obtain ⟨y, hy⟩ := mem x
  refine ⟨fun i q => p q (y i q), ?_⟩
  rw [← hy]
  funext j q
  simp only [rowAction_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
  rw [← hp, map_inv, inv_mul_cancel_left]

def projection (hp : ∀ g q x, p (π g * q) (ρ g x) = ρ g (p q x)) : Module.End k Y where
  toFun x := ofMem _ (projection_mem π ρ T p hp x)
  map_add' x y := by
    refine ext fun i q => ?_
    simp only [map_add, coordinates_ofMem, Pi.add_apply]
  map_smul' r x := by
    refine ext fun i q => ?_
    simp only [RingHom.id_apply, map_smul, coordinates_ofMem, Pi.smul_apply]

theorem coordinates_projection (hp : ∀ g q x, p (π g * q) (ρ g x) = ρ g (p q x))
    (x : Y) (i : Fin b) (q : Q) :
    coordinates (projection π ρ T p hp x) i q = p q (coordinates x i q) := rfl

variable [Fintype Q]

include hp in
theorem sum_projection (hs : ∀ x, ∑ q, p q x = x) (x : Y) :
    ∑ g : Q, single g (1 : k) • projection π ρ T p hp (single g⁻¹ (1 : k) • x) = x := by
  refine ext fun i q => ?_
  rw [map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Eq.trans ?_ (hs (coordinates x i q))
  refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun g => ?_
  rw [coordinates_single, coordinates_projection, coordinates_single, mul_inv_cancel_right,
    one_smul, one_smul]
  rfl

theorem injective {α : Type*} (l : Module.Basis α k V)
    (h : ∀ g i, ∃ j, ρ g (l i) = l j) (hf : ∀ g i, ρ g (l i) = l i → g = 1) :
    Module.Injective (MonoidAlgebra k Q) Y := by
  obtain ⟨p, hs, hp⟩ := exists_orbit_projection π ρ l h hf
  exact injective_of_relativeTrace _ (sum_projection π ρ T p hp hs)

end RowModule

end B0188
