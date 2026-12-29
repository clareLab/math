module

public import B0183.ProP.ModelInequality

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module

universe u v w z

variable {k : Type u} [Field k] {G : Type v} [Group G] {Q : Type w} [Group Q]
  {V : Type z} [AddCommGroup V] [Module k V]
  (π : G →* Q) (r : Q → G) (hr : Function.RightInverse r π)

include hr in
def cosetCorrection (g : G) (j : Q) : π.ker :=
  ⟨(r (π g * j))⁻¹ * g * r j, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hr _, hr _, mul_assoc, inv_mul_cancel]⟩

include hr in
theorem cosetCorrection_mul (g h : G) (j : Q) :
    cosetCorrection π r hr (g * h) j =
      cosetCorrection π r hr g (π h * j) * cosetCorrection π r hr h j := by
  apply Subtype.ext
  simp only [cosetCorrection, Subgroup.coe_mul, map_mul, mul_assoc]
  group

variable (ρ : G →* Module.End k V) (z : π.ker → V)
  (hz : ∀ x y, z (x * y) = z x + ρ x.val (z y))

include hr in
def inducedCocycle (g : G) (j : Q) : V :=
  ρ (r (π g * j)) (z (cosetCorrection π r hr g j))

include hr hz in
theorem inducedCocycle_mul (g h : G) (j : Q) :
    inducedCocycle π r hr ρ z (g * h) j =
      inducedCocycle π r hr ρ z g (π h * j) + ρ g (inducedCocycle π r hr ρ z h j) := by
  unfold inducedCocycle
  rw [cosetCorrection_mul, hz, map_add, map_mul π, mul_assoc, ← mul_apply_eq_comp,
    ← map_mul, ← mul_apply_eq_comp, ← map_mul]
  have he : r (π g * (π h * j)) * (cosetCorrection π r hr g (π h * j)).val =
      g * r (π h * j) := by
    simp only [cosetCorrection]
    group
  rw [he]

variable [Fintype Q] {t : ℕ} (c : Fin t → G → Q → V)
  (hc : ∀ i g h j, c i (g * h) j = c i g (π h * j) + ρ g (c i h j))

def permutationExtensionMap (g : G) : Module.End k (V × (Fin t → Q → k)) where
  toFun x := (ρ g x.1 + ∑ i, ∑ j, x.2 i j • c i g j, fun i j => x.2 i ((π g)⁻¹ * j))
  map_add' x y := by
    apply Prod.ext
    · simp [add_smul, Finset.sum_add_distrib, add_add_add_comm]
    · rfl
  map_smul' s x := by
    apply Prod.ext
    · simp [smul_add, Finset.smul_sum, mul_smul]
    · rfl

include hc in
def permutationExtension : G →* Module.End k (V × (Fin t → Q → k)) where
  toFun := permutationExtensionMap π ρ c
  map_one' := by
    have hz (i j) : c i 1 j = 0 := by
      have hh := hc i 1 1 j
      simp only [one_mul, map_one, one_apply_eq_self] at hh
      exact add_left_cancel (show c i 1 j + c i 1 j = c i 1 j + 0 by rw [← hh, add_zero])
    refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;> simp [permutationExtensionMap, hz]
  map_mul' g h := by
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · change ρ (g * h) x.1 + ∑ i, ∑ j, x.2 i j • c i (g * h) j =
        ρ g (ρ h x.1 + ∑ i, ∑ j, x.2 i j • c i h j) +
          ∑ i, ∑ j, x.2 i ((π h)⁻¹ * j) • c i g j
      have he (i) : (∑ j, x.2 i j • c i g (π h * j)) =
          ∑ j, x.2 i ((π h)⁻¹ * j) • c i g j :=
        Fintype.sum_equiv (Equiv.mulLeft (π h)) _ _ fun j => by simp
      simp only [hc, map_mul, mul_apply_eq_comp, map_add, map_sum, map_smul, smul_add,
        Finset.sum_add_distrib, he]
      abel
    · funext i j
      change x.2 i ((π (g * h))⁻¹ * j) = x.2 i ((π h)⁻¹ * ((π g)⁻¹ * j))
      rw [map_mul, mul_inv_rev, mul_assoc]

end B0188
