module

public import B0056.Gowers.Cube
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

theorem gowersAvg_comp_addEquiv {G G' : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup G']
    [Fintype G'] (e : G ≃+ G') (s : ℕ) (f : G' → ℂ) :
    gowersAvg s (fun x => f (e x)) = gowersAvg s f := by
  have hx : ∀ (x : G) (h : Fin s → G) (ω : Fin s → Bool),
      f (e (x + cubeSum ω h)) = f (e x + cubeSum ω (fun i => e (h i))) := by
    intro x h ω
    simp [cubeSum, map_sum, apply_ite e]
  simp only [gowersAvg, gowersInner, cubeProduct, hx]
  refine Fintype.expect_equiv e.toEquiv _ _ (fun x => ?_)
  exact Fintype.expect_equiv (Equiv.piCongrRight fun _ => e.toEquiv) _ _ (fun h => rfl)

theorem expect_comp_addEquiv {G G' : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup G']
    [Fintype G'] (e : G ≃+ G') (φ : G' → ℂ) : 𝔼 x, φ (e x) = 𝔼 y, φ y :=
  Fintype.expect_equiv e.toEquiv _ _ (fun _ => rfl)

variable {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]

omit [Fintype A] [Fintype B] in
theorem cubeSum_fst {s : ℕ} (ω : Fin s → Bool) (h : Fin s → A × B) :
    (cubeSum ω h).1 = cubeSum ω (fun i => (h i).1) := by
  simp [cubeSum, Prod.fst_sum, apply_ite Prod.fst]

omit [Fintype A] [Fintype B] in
theorem cubeSum_snd {s : ℕ} (ω : Fin s → Bool) (h : Fin s → A × B) :
    (cubeSum ω h).2 = cubeSum ω (fun i => (h i).2) := by
  simp [cubeSum, Prod.snd_sum, apply_ite Prod.snd]

theorem gowersAvg_tensor (s : ℕ) (u : A → ℂ) (w : B → ℂ) :
    gowersAvg s (fun z : A × B => u z.1 * w z.2) = gowersAvg s u * gowersAvg s w := by
  have hP : ∀ (z : A × B) (h : Fin s → A × B),
      cubeProduct (fun _ => fun z : A × B => u z.1 * w z.2) z h =
        cubeProduct (fun _ => u) z.1 (fun i => (h i).1) *
          cubeProduct (fun _ => w) z.2 (fun i => (h i).2) := by
    intro z h
    simp only [cubeProduct, ← Finset.prod_mul_distrib, ← conjPow_mul, Prod.fst_add,
      Prod.snd_add, cubeSum_fst, cubeSum_snd]
  have hh : ∀ φ : (Fin s → A × B) → ℂ,
      𝔼 h, φ h = 𝔼 h₁ : Fin s → A, 𝔼 h₂ : Fin s → B, φ (fun i => (h₁ i, h₂ i)) := by
    intro φ
    rw [← expect_prod_type (f := fun p : (Fin s → A) × (Fin s → B) =>
      φ (fun i => (p.1 i, p.2 i)))]
    exact Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ (fun h => rfl)
  simp only [gowersAvg, gowersInner, hP]
  rw [expect_prod_type]
  simp only [hh]
  rw [Finset.expect_mul_expect]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
  rw [Finset.expect_mul_expect]

end

end B0056
