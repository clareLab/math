module

public import B0188.ProP.RelativeTrace

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

variable {k C Q V α : Type*} [Field k] [Group C] [Group Q]
  [AddCommGroup V] [Module k V] (π : C →* Q) (ρ : C →* Module.End k V)
  (b : Module.Basis α k V)
  (hp : ∀ g i, ∃ j, ρ g (b i) = b j)
  (hf : ∀ g i, ρ g (b i) = b i → g = 1)

include hf in
theorem exists_equivariant_map :
    ∃ f : α → Q, ∀ (g : C) (i j : α), ρ g (b i) = b j → f j = π g * f i := by
  classical
  let O := fun i => Set.range (fun g : C => ρ g (b i))
  have ho (i : α) : (O i).Nonempty := ⟨_, 1, rfl⟩
  let x (i : α) := (ho i).choose
  choose r hr using fun i => (show ∃ g, ρ g (b i) = x i from (ho i).choose_spec)
  refine ⟨fun i => (π (r i))⁻¹, fun g i j h => ?_⟩
  have he : O j = O i := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a * g, by dsimp only; rw [map_mul, mul_apply_eq_comp, h]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a * g⁻¹, by
        dsimp only
        rw [← h, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]⟩
  have hx : x j = x i := by unfold x; congr
  have hh : r i = r j * g := by
    apply inv_mul_eq_one.mp
    apply hf _ i
    rw [map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp, h, hr, hx, ← hr i,
      ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  dsimp only
  rw [hh, map_mul, mul_inv_rev, mul_inv_cancel_left]

include hp hf in
theorem exists_orbit_projection [Fintype Q] :
    ∃ p : Q → Module.End k V, (∀ x, ∑ q, p q x = x) ∧
      ∀ g q x, p (π g * q) (ρ g x) = ρ g (p q x) := by
  classical
  obtain ⟨f, h⟩ := exists_equivariant_map π ρ b hf
  let p := fun q => b.constr k (fun i => if f i = q then b i else 0)
  have he (q : Q) (i : α) : p q (b i) = if f i = q then b i else 0 := by
    simp [p]
  refine ⟨p, ?_, ?_⟩
  · have hh : ∑ q, p q = LinearMap.id := by
      apply b.ext
      intro i
      rw [LinearMap.sum_apply]
      simp [he]
    intro x
    rw [← LinearMap.sum_apply, hh, LinearMap.id_apply]
  · intro g q
    suffices p (π g * q) ∘ₗ ρ g = ρ g ∘ₗ p q from LinearMap.congr_fun this
    apply b.ext
    intro i
    obtain ⟨j, hj⟩ := hp g i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he, hj, he, h g i j hj,
      mul_right_inj]
    split <;> simp [hj]

end B0188
