module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Set.Card

public section

namespace B0198.Moment

theorem eq_of_eqOn_spanning_orbits {Γ M ι : Type} [Group Γ] [AddCommGroup M] [MulAction Γ M]
    (m : ι → M) (far : ι → ι → Prop) (R : Set ι)
    (hcover : ∀ j, j ∈ R ∨ ∃ I ⊆ R,
      AddSubgroup.closure {x | ∃ i ∈ I, ∃ σ : Γ, x = σ • m i} = ⊤ ∧ ∀ i ∈ I, far i j)
    (l l' : ι → (M →+ ZMod 2))
    (hl : ∀ i j, far i j → ∀ σ : Γ, l j (σ • m i) = l i (σ⁻¹ • m j))
    (hl' : ∀ i j, far i j → ∀ σ : Γ, l' j (σ • m i) = l' i (σ⁻¹ • m j))
    (heq : ∀ i ∈ R, l i = l' i) : l = l' := by
  funext j
  rcases hcover j with hj | ⟨I, hIR, hspan, hfar⟩
  · exact heq j hj
  · have hon : Set.EqOn (l j) (l' j) {x | ∃ i ∈ I, ∃ σ : Γ, x = σ • m i} := by
      rintro x ⟨i, hi, σ, rfl⟩
      rw [hl i j (hfar i hi) σ, hl' i j (hfar i hi) σ, heq i (hIR hi)]
    have hc := AddMonoidHom.eqOn_closure hon
    rw [hspan] at hc
    exact AddMonoidHom.ext fun x => hc (AddSubgroup.mem_top x)

theorem card_spanning_orbits_le {Γ M ι : Type} [Group Γ] [AddCommGroup M] [MulAction Γ M]
    [Finite M] [Finite ι] (m : ι → M) (far : ι → ι → Prop) (R : Set ι)
    (hcover : ∀ j, j ∈ R ∨ ∃ I ⊆ R,
      AddSubgroup.closure {x | ∃ i ∈ I, ∃ σ : Γ, x = σ • m i} = ⊤ ∧ ∀ i ∈ I, far i j)
    (A : Set (ι → (M →+ ZMod 2)))
    (hA : ∀ l ∈ A, ∀ i j, far i j → ∀ σ : Γ, l j (σ • m i) = l i (σ⁻¹ • m j)) :
    A.ncard ≤ Nat.card (R → (M →+ ZMod 2)) := by
  have : Finite (M →+ ZMod 2) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite (R → (M →+ ZMod 2)) := Pi.finite
  have hinj : Set.InjOn (fun l (i : R) => l i) A := by
    intro l hl l' hl' e
    exact eq_of_eqOn_spanning_orbits m far R hcover l l' (hA l hl) (hA l' hl')
      fun i hi => congrFun e ⟨i, hi⟩
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn _ (fun _ _ => Set.mem_univ _) hinj

end B0198.Moment
