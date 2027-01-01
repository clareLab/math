module

public import B0198.RamifiedCharacters.Arithmetic.KummerInjectivity
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
  {H : Subgroup Gal(L/K)}

@[expose] def unitCoboundary (b : H → Lˣ) (g h : H) := b g * (g.val • b h) / b (g * h)

theorem unit_coboundary_continuous (b : H → Lˣ) (cb : IsLocallyConstant b) :
    IsLocallyConstant (Function.uncurry (unitCoboundary b)) := by
  have act : IsLocallyConstant (fun p : H × H => p.1.val • b p.2) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have ch := cb.comp_continuous (continuous_snd (X := H))
    have co := (unit_orbit H (b p.2)).comp_continuous (continuous_fst (Y := H))
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ch p,
      (IsLocallyConstant.iff_eventually_eq _).mp co p] with t ht he
    change b t.2 = b p.2 at ht
    rw [ht]
    exact he
  exact ((cb.comp_continuous continuous_fst).mul act).div
    (cb.comp_continuous (continuous_fst.mul continuous_snd))

omit [IsAlgClosure K L] in
theorem unit_coboundary_cocycle (b : H → Lˣ) (g h k : H) :
    unitCoboundary b g h * unitCoboundary b (g * h) k =
      (g.val • unitCoboundary b h k) * unitCoboundary b g (h * k) := by
  have cancel (a c d e : Lˣ) : a / c * (c * d / e) = a * d / e := by
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel]
  have act : g.val • unitCoboundary b h k =
      (g.val • b h) * ((g * h).val • b k) / (g.val • b (h * k)) := by
    simp only [unitCoboundary, AlgEquiv.smul_units_def, map_div, map_mul]
    rfl
  rw [act]
  unfold unitCoboundary
  rw [cancel, mul_comm (b g) (g.val • b (h * k)), cancel, mul_assoc g, mul_assoc,
    mul_comm (b g)]

omit [IsAlgClosure K L] in
theorem unit_coboundary_mul (b c : H → Lˣ) (g h : H) :
    unitCoboundary (fun t => b t * c t) g h = unitCoboundary b g h * unitCoboundary c g h := by
  simp only [unitCoboundary, AlgEquiv.smul_units_def, map_mul]
  rw [mul_mul_mul_comm (b g), div_mul_div_comm]

end B0198.RamifiedCharacters
