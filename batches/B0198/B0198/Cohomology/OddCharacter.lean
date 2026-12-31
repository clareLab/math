module

public import B0198.Cohomology.OddIndex
import Mathlib.GroupTheory.OrderOfElement

public section

namespace B0198.Cohomology

variable {G Q A : Type} [Group G] [TopologicalSpace G] [Group Q] [AddCommGroup A]

theorem odd_character_zero (odd : ∀ U : Subgroup G, IsOpen (U : Set G) → Odd U.index)
    {n : ℕ} (ha : ∀ a : A, (2 ^ n : ℕ) • a = 0)
    (f : G → A) (hf : IsLocallyConstant f) (hm : ∀ g h, f (g * h) = f g + f h)
    (g : G) : f g = 0 := by
  let χ : G →* Multiplicative A := MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a)) hm
  have ho : IsOpen (χ.ker : Set G) := hf.isOpen_fiber 0
  have e : χ (g ^ χ.ker.index) = 1 := χ.ker.pow_index_mem g
  rw [map_pow] at e
  have h : χ.ker.index • f g = 0 := congrArg Multiplicative.toAdd e
  rw [← inverse_odd (odd _ ho) ha (f g), h, smul_zero]

variable [DistribMulAction G A] [DistribMulAction Q A] {π : G →* Q}

omit [TopologicalSpace G] in
theorem trivial_ker (act : ∀ (g : G) (a : A), g • a = π g • a)
    (g : π.ker) (a : A) : g.val • a = a := by
  rw [act, MonoidHom.mem_ker.mp g.property, one_smul]

omit [DistribMulAction Q A] in
theorem factors_right {c : G → G → A} (hc : IsTwoCocycle c)
    (hz : ∀ g, ∀ h : π.ker, c g h = 0) (g : G) {h k : G} (e : π h = π k) :
    c g h = c g k := by
  let l : π.ker := ⟨h⁻¹ * k, by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]⟩
  have eq := hc.2 g h l
  rw [hz _ l, hz _ l, smul_zero, zero_add, add_zero] at eq
  simpa only [l, mul_inv_cancel_left] using eq

end B0198.Cohomology
