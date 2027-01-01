module

public import B0198.RamifiedCharacters.Arithmetic.UnitCoboundary
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

theorem kernel_normalization {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (H : Subgroup Gal(L/K)) (u : H → Binary) (hu : ∀ g h, u (g * h) = u g + u h)
    (b : H → Lˣ) (cb : IsLocallyConstant b)
    (hb : ∀ g h, u h = 0 → unitCoboundary b g h = 1) :
    ∃ c : H → Lˣ, (∀ g h, unitCoboundary c g h = unitCoboundary b g h) ∧
      (∀ g, u g = 0 → c g = 1) ∧ ∀ g h, u g = u h → c g = c h := by
  have one : u 1 = 0 := by simpa using (hu 1 1).symm
  have inv (g : H) : u g⁻¹ + u g = 0 := by rw [← hu, inv_mul_cancel, one]
  let J : Subgroup H :=
    { carrier := {g | u g = 0}
      one_mem' := one
      mul_mem' := fun {x y} hx hy => (hu x y).trans
        (by rw [show u x = 0 from hx, show u y = 0 from hy, add_zero])
      inv_mem' := fun {x} hx => by
        have h := inv x
        rw [show u x = 0 from hx, add_zero] at h
        exact h }
  let N := J.map H.subtype
  have le : N ≤ H := by
    rintro _ ⟨g, _, rfl⟩
    exact g.property
  let i := Subgroup.inclusion le
  have ci : Continuous i := continuous_subtype_val.subtype_mk fun a => le a.property
  have kill (g : N) : u (i g) = 0 := by
    obtain ⟨t, ht, eq⟩ := g.property
    rw [show i g = t from Subtype.ext eq.symm]
    exact ht
  have cross (g h : N) : b (i (g * h)) = b (i g) * (g.val • b (i h)) := by
    rw [map_mul]
    exact (div_eq_one.mp (hb (i g) (i h) (kill h))).symm
  obtain ⟨a, ha⟩ := subgroup_hilbert_ninety N (b ∘ i) (cb.comp_continuous ci) cross
  let f (g : H) := (g.val • a) / a
  let c (g : H) := b g * f g
  have eq (g h : H) : unitCoboundary c g h = unitCoboundary b g h := by
    unfold c
    rw [unit_coboundary_mul, mul_eq_left]
    change f g * (g.val • f h) / f (g * h) = 1
    have act : g.val • f h = ((g * h).val • a) / (g.val • a) := by
      simp only [f, AlgEquiv.smul_units_def, map_div]
      rfl
    rw [act]
    unfold f
    rw [div_mul_div_cancel', div_self']
  have triv (g : H) (hg : u g = 0) : c g = 1 := by
    have e : b g = a / (g.val • a) := ha ⟨g.val, g, hg, rfl⟩
    unfold c f
    rw [e, div_mul_div_cancel', div_self']
  refine ⟨c, eq, triv, fun g h e => ?_⟩
  have zero : u (h⁻¹ * g) = 0 := by rw [hu, e, inv]
  have r := div_eq_one.mp ((eq h (h⁻¹ * g)).trans (hb h _ zero))
  simpa [triv _ zero] using r.symm

end B0198.RamifiedCharacters
