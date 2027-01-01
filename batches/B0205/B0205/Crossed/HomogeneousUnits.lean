module

public import B0205.Crossed.CrossedProduct

@[expose] public noncomputable section

namespace B0205

variable {E : Type*} {G : Type*} {R : Type*} [DivisionRing E] [Group G] [Ring R]

namespace CrossedProduct

variable (C : CrossedProduct E G R)

theorem val_u_inv (g : G) :
    ((C.u g)⁻¹ : Rˣ).val = C.ι (C.cocycle g⁻¹ g)⁻¹ * C.u g⁻¹ := by
  have h := C.u_mul_u g⁻¹ g
  rw [inv_mul_cancel, C.u_one, Units.val_one, mul_one] at h
  have hτ := C.cocycle_ne_zero g⁻¹ g
  calc ((C.u g)⁻¹ : Rˣ).val = C.ι ((C.cocycle g⁻¹ g)⁻¹ * C.cocycle g⁻¹ g) * ↑(C.u g)⁻¹ := by
        rw [inv_mul_cancel₀ hτ, map_one, one_mul]
    _ = C.ι (C.cocycle g⁻¹ g)⁻¹ * (C.ι (C.cocycle g⁻¹ g) * ↑(C.u g)⁻¹) := by
        rw [map_mul, mul_assoc]
    _ = C.ι (C.cocycle g⁻¹ g)⁻¹ * (C.u g⁻¹ * C.u g * ↑(C.u g)⁻¹) := by rw [h]
    _ = _ := by rw [mul_assoc (C.u g⁻¹ : R), Units.mul_inv, mul_one]

theorem degree_unique {a b : E} {g h : G} (ha : a ≠ 0)
    (he : C.ι a * C.u g = C.ι b * C.u h) : g = h := by
  have h1 := congrArg C.coeff he
  rw [coeff_homogeneous, coeff_homogeneous, Finsupp.single_eq_single_iff] at h1
  rcases h1 with h2 | h2
  · exact h2.1
  · exact absurd h2.1 ha

def homogeneousUnits : Subgroup Rˣ where
  carrier := {v | ∃ (g : G) (a : E), a ≠ 0 ∧ (v : R) = C.ι a * C.u g}
  mul_mem' := by
    rintro v w ⟨g, a, ha, hv⟩ ⟨h, b, hb, hw⟩
    refine ⟨g * h, a * C.conj g b * C.cocycle g h, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero ha (C.conj_ne_zero g hb)) (C.cocycle_ne_zero g h)
    · rw [Units.val_mul, hv, hw, homogeneous_mul]
  one_mem' := ⟨1, 1, one_ne_zero, by rw [Units.val_one, map_one, one_mul, C.u_one,
    Units.val_one]⟩
  inv_mem' := by
    rintro v ⟨g, a, ha, hv⟩
    refine ⟨g⁻¹, (C.cocycle g⁻¹ g)⁻¹ * C.conj g⁻¹ a⁻¹, ?_, ?_⟩
    · exact mul_ne_zero (inv_ne_zero (C.cocycle_ne_zero _ _)) (C.conj_ne_zero _ (inv_ne_zero ha))
    · have hv' : (v⁻¹ : Rˣ).val = ((C.u g)⁻¹ : Rˣ).val * C.ι a⁻¹ := by
        refine Units.inv_eq_of_mul_eq_one_right ?_
        rw [hv, mul_assoc, ← mul_assoc (C.u g : R), Units.mul_inv, one_mul, ← map_mul,
          mul_inv_cancel₀ ha, map_one]
      rw [hv', val_u_inv, mul_assoc, u_mul_ι, ← mul_assoc, ← map_mul]

theorem mem_homogeneousUnits {v : Rˣ} :
    v ∈ C.homogeneousUnits ↔ ∃ (g : G) (a : E), a ≠ 0 ∧ (v : R) = C.ι a * C.u g :=
  Iff.rfl

def degree : C.homogeneousUnits →* G where
  toFun v := v.2.choose
  map_one' := by
    obtain ⟨a, ha, h1⟩ := (1 : C.homogeneousUnits).2.choose_spec
    refine C.degree_unique (b := 1) ha (h1.symm.trans ?_)
    simp [C.u_one]
  map_mul' v w := by
    obtain ⟨a, ha, hv⟩ := v.2.choose_spec
    obtain ⟨b, hb, hw⟩ := w.2.choose_spec
    obtain ⟨c, hc, hvw⟩ := (v * w).2.choose_spec
    have he : (((v * w : C.homogeneousUnits) : Rˣ) : R) =
        C.ι (a * C.conj v.2.choose b * C.cocycle v.2.choose w.2.choose) *
          C.u (v.2.choose * w.2.choose) := by
      rw [Subgroup.coe_mul, Units.val_mul]
      exact (congrArg₂ (· * ·) hv hw).trans (C.homogeneous_mul a b _ _)
    exact C.degree_unique hc (hvw.symm.trans he)

theorem exists_eq_degree (v : C.homogeneousUnits) :
    ∃ a : E, a ≠ 0 ∧ ((v : Rˣ) : R) = C.ι a * C.u (C.degree v) :=
  v.2.choose_spec

theorem isUnit_homogeneous {a : E} (ha : a ≠ 0) (g : G) : IsUnit (C.ι a * C.u g) :=
  (IsUnit.map C.ι (Ne.isUnit ha)).mul (C.u g).isUnit

def homogeneousUnitOf {a : E} (ha : a ≠ 0) (g : G) : C.homogeneousUnits :=
  ⟨(C.isUnit_homogeneous ha g).unit, g, a, ha, rfl⟩

theorem val_homogeneousUnitOf {a : E} (ha : a ≠ 0) (g : G) :
    (((C.homogeneousUnitOf ha g : C.homogeneousUnits) : Rˣ) : R) = C.ι a * C.u g :=
  rfl

theorem degree_homogeneousUnitOf {a : E} (ha : a ≠ 0) (g : G) :
    C.degree (C.homogeneousUnitOf ha g) = g := by
  obtain ⟨b, hb, h⟩ := C.exists_eq_degree (C.homogeneousUnitOf ha g)
  rw [val_homogeneousUnitOf] at h
  exact (C.degree_unique ha h).symm

end CrossedProduct

end B0205
